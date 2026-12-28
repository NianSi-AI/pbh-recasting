"""Fixed-response NFW likelihood, full continuum profiles and binned microlensing."""
import json
import numpy as np
from scipy.optimize import brentq,minimize_scalar
from scipy.special import gammainc,factorial,ndtr,ndtri
from instruments import spi,ogle,REPO_ROOT,DELTA_CHI2_95 as dc
out=REPO_ROOT/'results'
def upper(mu,fit,err):
    # Optimize in units of the statistical no-background sensitivity.
    scale=1/np.linalg.norm(mu/err)
    fn=lambda x:fit(mu,x*scale)[0]
    opt=minimize_scalar(fn,bounds=(0.,50.),method='bounded',options={'xatol':2e-6})
    c0=fn(0.)
    c,lo=min((c0,0.),(opt.fun,opt.x))
    assert lo<49.95
    hi=lo+6.
    while fn(hi)<c+dc:
        hi*=2
        assert hi<1e6
    limit=brentq(lambda f:fn(f)-c-dc,lo,hi,xtol=1e-6)
    return limit*scale,lo*scale,c

def analyze_spi():
    d=spi()
    l=d['ln_M']
    xgrid=d['log10_M']
    U=d['U_nfw']
    w=d['w_s']
    y=d['pack']['y_nfw']
    norm=np.linalg.norm(U,axis=0)
    def inv(u):
        h=np.linalg.norm(u,axis=0)
        t=(y@u)/np.maximum(h,1e-100)
        return h/(t+np.sqrt(dc+np.minimum(t,0.)**2))
    mono=inv(U)
    def shape(x,label,mstar=0.):
        a=l-x*np.log(10.)
        if mstar:
            # Number conservation for Mi^3=M^3+Mstar^3. In d ln M the
            # mass fraction carries both M/Mi and d ln Mi/d ln M.
            assert label=='Std' and mstar>0.
            logratio=np.log1p((mstar/d['M_grid'])**3)/3
            a=a+logratio
        if label.startswith('L'):
            v=a/float(label[1:])
            psi=np.exp(-.5*v*v)/(np.sqrt(2*np.pi)*float(label[1:]))
        elif label in ('Std','G0','G1'):
            alpha,beta={'Std':(1/.36,1/.36),'G0':(3.06,2.12),'G1':(5.76,.51)}[label]
            psi=np.exp((1+alpha)*a-alpha/beta*np.exp(beta*a))
            if mstar:psi*=np.exp(-4*logratio)
        elif label in ('S2','S5'):
            s,alpha={'S2':(.97,-.66),'S5':(2.77,1.39)}[label]
            v=a/s
            psi=np.exp(-.5*v*v)*2*ndtr(alpha*v)/(s*np.sqrt(2*np.pi))
        elif label=='PL':
            # Integrate the density over each node's log-mass cell.
            edges=np.r_[a[0],(a[1:]+a[:-1])/2,a[-1]]
            return np.diff(np.exp(.5*np.clip(edges,-1.5*np.log(10),1.5*np.log(10))))
        else:raise ValueError(label)
        return psi*w
    def values(x,label,normalize=True,mstar=0.):
        g=shape(x,label,mstar)
        if normalize:g=g/g.sum()
        u=U@g
        fe=1/inv(u)
        fc=1/(mono@g)
        return np.array([fe,fc,np.sqrt(dc)/np.linalg.norm(u),norm@g/np.linalg.norm(u)])
    def row(label,normalize=True,mstar=0.):
        calc=lambda x:values(x,label,normalize,mstar)
        xe,xc,xa=[brentq(lambda x:np.log(calc(x)[i]),16,19.4) for i in range(3)]
        en=calc(xe)
        assert abs(en[0]-1)<1e-7 and en[1]<=1
        return dict(xe=xe,xc=xc,xa=xa,obs=en[0]/en[1],asi=calc(xa)[3],rho=en[3]**-2,
                    shift=10**(xc-xe),dex=xc-xe,me=10**(xe-17),mc=10**(xc-17))
    tab={key:row(key) for key in ['L0.25','L0.5','L1','L1.5','PL','Std','G0','G1','S2','S5']}
    witness=values(17+np.log10(3.2),'Std')[:2]
    assert witness[0]>1>witness[1] and abs(tab['Std']['obs']-1.464)<.0001
    assert abs(tab['L1']['obs']-1.797418)<1.e-5
    vals={'table':tab,'witness':witness.tolist(),'analytic_tail':row('S5',False),
          'tailprob':[shape(tab['S5'][q],'S5').sum() for q in ('xe','xc')]}
    # Refit the *initial* peak for each trial evaporation scale at f_dir=1.
    vals['evaporation']=[dict(mstar_g=m,**row('Std',mstar=m)) for m in (5.1e14,7.e14)]
    assert all(abs(t['obs']-tab['Std']['obs'])<1.e-6 for t in vals['evaporation'])
    # Two separate comparisons at fixed total-spectrum data with matched denominators.
    e=d['s22_tot']
    K=d['K22']
    for name in ('prior','bounded','uncon'):
        fit=d['bg_fit_'+name]
        def prof(mu):return upper(mu,fit,e)
        idx=np.arange(100,901,5)
        fmono=np.array([prof(K[:,j])[0] for j in idx])
        def mono_interp(st):
            z=idx[::st]
            return np.exp(np.interp(xgrid,xgrid[z],-np.log(fmono[::st]),left=-np.inf,right=-np.inf))
        rows=[]
        for x in (17.5,17.95):
            g=shape(x,'L1')
            g/=g.sum()
            mu=K@g
            fe,fh,c=prof(mu)
            fc=1/(mono_interp(1)@g)
            fc_lo=1/(mono_interp(2)@g)
            fc_short=1/((mono_interp(1)*((xgrid>=15.5)&(xgrid<=18.5)))@g)
            fn=lambda f:fit(mu,f)[0]
            phys=min(fn(0.),fn(1.),minimize_scalar(fn,bounds=(0.,1.),method='bounded').fun)
            assert abs(fn(fe)-c-dc)<.001 and abs(fc_lo/fc-1)<.03
            rows.append(dict(x=x,fe=fe,fc=fc,fc_short=fc_short,fc_coarse=fc_lo,b=fe/fc,fh=fh,dchi=fn(1.)-phys))
        assert rows[0]['dchi']>100 and rows[1]['dchi']<.01 and rows[1]['fc']<1
        vals[name]=rows
        vals[name+'_mono']=[xgrid[idx].tolist(),fmono.tolist()]
        print(name,rows,flush=True)
    # Repeat the tangent-space calculation and evaluate the curvature prediction.
    dcv=d['R22']@(np.exp(-d['e_mid']/5.8)*d['de']*d['e_mid']/5.8**2)
    B=np.column_stack([d[z] if type(z)==str else z for z in ['tv_58',dcv,'t_ic','dt_ic','line_511','ops_cont','line_26_60']])/e[:,None]
    Q,_=np.linalg.qr(B)
    T=d['U_tot']
    R=T-Q@(Q.T@T)
    assert np.linalg.norm(Q.T@R)<1.e-10*np.linalg.norm(T)
    def ab(A,g):return (np.linalg.norm(A,axis=0)@g)/np.linalg.norm(A@g)
    sig=np.linspace(.01,1.5,150)
    curves=[]
    for s in sig:
        g=shape(17.,'L'+str(s))
        curves.append([s,ab(U,g),ab(T,g),ab(R,g)])
    vals['curves']=curves
    vals['peak']=max(curves,key=lambda z:z[-1])
    assert abs(vals['peak'][-1]-5.77)<.02
    for key in ['L0.5','Std','L1']:
        def projlim(x):
            v=shape(x,key)
            return np.sqrt(dc)/np.linalg.norm(R@(v/v.sum()))
        xp=brentq(lambda x:projlim(x)-1,16,19.2)
        tab[key]['projection']=ab(R,shape(xp,key))
    print('NFW',tab,'witness',witness,'peak',vals['peak'],flush=True)
    (out/'spi.json').write_text(json.dumps(vals,allow_nan=False,indent=2))

def analyze_ogle():
    d=ogle()
    K=d['K_ogle']
    bins=np.r_[d['bins_lo'],d['bins_hi'][-1]]
    obs=np.repeat(np.arange(len(K)),d['n_obs_bins'].astype(int))
    assert len(obs)==13 and K.shape==(25,501)
    x,strict,f2,f3=d['lim_arr'].T
    l,m=d['ln_M_grid'],d['log10_M_grid']
    def solve(k,bkg):
        a=k.sum()
        c=np.array([1.])
        for t in k[obs]/(a*bkg[obs]):c=np.convolve(c,[1.,t])
        j=np.arange(len(c))+1
        c*=factorial(j-1)
        c/=c.sum()
        return brentq(lambda w:c@gammainc(j,w)-.95,0.,100.,xtol=1e-11)/a
    def fg(low,high,b):
        width=np.log10(high/low)/(2*ndtri(.9))
        mu=np.log10(low*high)/2
        raw=np.diff(ndtr((bins-mu)/width))
        return raw*b/raw.sum()
    test=np.zeros(len(K))
    test[-1]=1.
    assert abs(solve(test,d['lam_bg'])+np.log(.05))<1e-9
    result={}
    for key,bkg in [('empirical',d['lam_bg']),('diskA',fg(26,417,12.7)),('diskB',fg(25,316,20.4))]:
        fm=np.array([solve(k,bkg) for k in K.T])
        ok=(x>=-3)&(x<=2)
        err=abs(np.interp(x[ok],m,fm)/f3[ok]-1)
        rows=[]
        for s in [.5,1.,2.5]:
            scan=[]
            for mc in np.round(np.linspace(-4.5,2.5,71),2):
                w=d['w_simp_m']*np.exp(-.5*((l-mc*np.log(10))/s)**2)/(s*np.sqrt(2*np.pi))
                w/=w.sum()
                fc=1/(w@(1/fm))
                fe=solve(K@w,bkg)
                scan.append([mc,fe/fc,fc,fe])
            rows.append(max(scan,key=lambda q:q[1]))
        result[key]=dict(rows=rows,med=np.median(err)*100,worst=100*max(err),at=x[ok][np.argmax(err)])
    assert abs(result['empirical']['rows'][1][1]-1.121)<1.e-3
    assert abs(result['diskA']['rows'][2][1]-1.67004)<1e-4
    print('OGLE',result,flush=True)
    (out/'ogle.json').write_text(json.dumps(result,indent=1,allow_nan=False))

if __name__=='__main__':
    analyze_ogle()
    analyze_spi()
