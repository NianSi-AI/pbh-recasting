"""Direct rate calculations with separate point and continuous mass rules."""
import json
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from networks import build, base
from response import hutsi_S1_matrix as S1, trapezoid_weights as trap
out=base/'results'
p=53/37
targets={'o3':(1.,1.),'o4':(1/24,61/180)}
def smooth(f,k=0):
    s=.0096*f**(-.65)*np.exp(.03*np.log(f)**2)
    return (1+s**(-k))**(-1/k) if k else np.minimum(1.,s)
kink=brentq(lambda f:.0096*f**(-.65)*np.exp(.03*np.log(f)**2)-1,1.e-5,.1)
def phi(l,x,s):
    return np.exp(-.5*((l-x*np.log(10))/s)**2)/(np.sqrt(2*np.pi)*s)

def crossings(fn,n,steps=72):
    # Refine turning points in addition to sign-changing brackets.
    grid=np.unique(np.r_[1e-8,np.geomspace(1e-6,1,steps),np.geomspace(.0024,.024,steps//2),kink])
    y=np.array([fn(float(f))-n for f in grid])
    extra=[]
    for i in np.flatnonzero(np.diff(y)[:-1]*np.diff(y)[1:]<0)+1:
        sign=1. if y[i]<y[i-1] else -1.
        opt=minimize_scalar(lambda f:sign*fn(f),bounds=(grid[i-1],grid[i+1]),method='bounded',options={'xatol':2.e-12})
        extra.append((opt.x,sign*opt.fun-n))
    xy=sorted(list(zip(grid,y))+extra)
    roots=[x for x,u in xy if u==0]
    for ((a,u),(b,v)) in zip(xy[:-1],xy[1:]):
        if u*v<0:
            roots.append(brentq(lambda f:fn(f)-n,a,b,xtol=2e-13))
    roots=sorted(set(float(x) for x in roots))
    assert all(abs(fn(f)-n)<2e-6*n for f in roots)
    cuts=[0.]+roots+[1.]
    regions=[[a,b] for a,b in zip(cuts,cuts[1:]) if fn((a+b)/2)<=n]
    return roots,regions

class Search:
    def __init__(self,net,k=1,nz=128,nfreq=1200):
        self.net=net
        self.k=k
        self.n=60. if net=='o3' else np.log(10.)
        with np.load(build(net,k,nz,nfreq)) as a:
            self.m=m=a['m']
            self.l=np.log(m)
            self.vt,self.vc=a['vt'],a['vc']
            self.z,self.t=a['z'],a['t']
            self.wz=a['w']
        self.i,self.j=i,j=np.triu_indices(len(m))
        self.total=m[i]+m[j]
        self.rate=1.6e6*(m[i]*m[j])**(-34/37)*self.total**(36/37)
        self.diag=i==j
        self.cache={}
        if net=='o4':
            assert np.isclose(m[70*k],1.) and (j-i==100*k).sum()==70*k+1
            assert np.allclose(m[i[j-i==100*k]]/m[j[j-i==100*k]],.1)
        assert abs(np.sum(self.rules('native')[0])-(np.log(5)*np.log(10)*2 if net=='o4' else np.ptp(self.l)**2))<1e-10

    def rules(self,bank):
        # For the L-shaped domain use ordered masses. Inner slice [x,x+ln10]
        # has its own trapezoidal endpoints at both q=1 and q=0.1.
        if bank in self.cache:return self.cache[bank]
        m,l,i,j=self.m,self.l,self.i,self.j
        d=trap(l)
        a=(2.-self.diag)*d[i]*d[j]
        mono=d.copy()
        if self.net=='o4' and bank!='square':
            n=70*self.k
            h=100*self.k
            a[:]=0.
            mono[n+1:]=0.
            mono[:n+1]=trap(l[:n+1])
            for r in range(n+1):
                start=r*len(m)-r*(r-1)//2
                a[start:start+h+1]=2*mono[r]*trap(l[r:r+h+1])
            assert np.all(a[(i>n)|(j-i>h)]==0)
            assert np.all(a[(i==n)&(j<=n+h)]>0) and np.all(a[j-i==h]>0)
            if bank=='no_cross':
                # Replace the L by the subsolar square, keeping the same diagonal.
                a=(2.-self.diag)*mono[i]*mono[j]
                assert abs(a.sum()-np.log(5.)**2)<1e-11
        if bank=='calibrated':a*=self.m[i]/self.m[j]>=.25-1e-13
        self.cache[bank]=(a,mono)
        return a,mono

    def kernel(self,stage,bank,scale):
        key=(stage,bank,scale)
        if key in self.cache:return self.cache[key]
        # mono uses true point response, never a quadrature endpoint weight.
        m=self.m
        mask=self.rules(bank)[1]>0
        k=4 if stage=='smooth' else 0
        zmode=stage in ('evolved','detector')
        diag=self.diag
        dw=self.wz[diag]*self.rate[diag,None]*scale
        if stage=='detector':
            dm=m[:,None]*(1+self.z)
            dw*=((dm>=.2)&(dm<=1.))
        def unit(f,row):
            v=f**p
            if stage!='bare':v*=S1(2.,f,1.,1.)
            if zmode:return v*(row@smooth(f*self.t))
            if stage!='sone' and stage!='bare':v*=smooth(f,k)
            return v*row.sum()
        inv=np.zeros(len(m))
        for a in np.flatnonzero(mask):
            w=dw[a]
            if unit(1.,w)>=self.n:
                inv[a]=1/brentq(lambda f:unit(f,w)-self.n,1.e-8,1.,xtol=1e-14)
        if self.net=='o4' and bank=='native':
            assert np.all(inv[70*self.k+1:]==0)
            assert (inv[70*self.k]==0) if stage=="detector" else (inv[70*self.k]>0)
        self.cache[key]=inv
        return inv

    def evaluate(self,x,s,stage='local',bank='native',scale=1.,steps=72,curve=False):
        a,mono=self.rules(bank)
        inv=self.kernel(stage,bank,scale)
        m=self.m
        g=phi(self.l,x,s)
        cov=g@trap(self.l)
        fc=1/((mono*inv)@g)
        finite=(mono*(inv>0))@g/cov
        pair=a*g[self.i]*g[self.j]*self.rate*scale
        ok=(pair>0)&(self.vt[self.i,self.j]>0)
        r=self.total[ok]
        w=pair[ok]
        v=w*self.vt[self.i[ok],self.j[ok]]
        if stage in ('evolved','detector'):
            zweight=self.wz[ok]*w[:,None]
            if stage=='detector':
                low=m[self.i[ok],None]*(1.+self.z)
                high=m[self.j[ok],None]*(1.+self.z)
                zweight*=(low>=.2)&(low<=1.)&(high<=10.)
        mm=10**x*np.exp(-s*s/2)
        spread=np.exp(s*s)
        if stage in ('evolved','detector'):
            active=(zweight.sum(axis=0)>0)
            zweight=np.ascontiguousarray(zweight[:,active])
            t_active=self.t[active]
        if stage=='bare':
            raw=v.sum()
            def fn(f):return raw*f**p
        elif stage in ('evolved','detector'):
            def fn(f):
                u=S1(r,f,mm,spread)
                if f<=kink and stage=='evolved':return f**p*np.sum(u*v)
                return f**p*np.sum(u*np.einsum('ij,j->i',zweight,smooth(f*t_active)))
        else:
            def fn(f):
                sf=1. if stage=='sone' else smooth(f,4 if stage=='smooth' else 0)
                return f**p*sf*np.sum(v*S1(r,f,mm,spread))
        roots,regions=crossings(fn,self.n,steps)
        result=dict(x=float(x),sigma=float(s),stage=stage,bank=bank,scale=scale,fc=fc,
                    roots=roots,allowed=regions,b=roots[0]/fc if roots else None,
                    coverage=cov,finite=finite,n_at_carr=fn(fc),n_at_tenth=fn(.1))
        if curve:
            f=np.unique(np.r_[np.geomspace(.0005,.26,470),kink,roots,fc])
            result.update(f=f.tolist(),counts=[float(fn(v)) for v in f])
        return result

def sieve(g):
    m=g.m
    w=1.6e6*np.outer(m,m)**(-34/37)*np.add.outer(m,m)**(36/37)*g.vt
    b=36/37
    h=2**(1-b)*np.sqrt(np.outer(w.diagonal(),w.diagonal()))*np.cosh(.5*b*np.log(m[:,None]/m[None,:]))
    q=np.minimum.outer(m,m)/np.maximum.outer(m,m)
    err=h/w-1
    def case(i,j):
        u=np.zeros(len(m))
        u[[i,j]]=1/np.sqrt(w.diagonal()[[i,j]])
        return [m[i],m[j],q[i,j],100*err[i,j],100*(u@h@u/(u@w@u)-1)]
    sel=np.argmin(np.where(q>=.25,err,1.))
    j=np.argmin(abs(m-100.))
    assert np.all(1.125*h>=w) and abs(m[j]-100)<1e-9
    return dict(maxratio=np.max(w/h),minerr=100*err.min(),restricted=case(*np.unravel_index(sel,w.shape)),
                example=case(np.argmin(abs(m-10.)),j),q=(m[:j+1]/100).tolist(),slice=(err[:j+1,j]*100).tolist())

def sweep(g,stage):
    # Catalogue the finite grid for each suppression prescription.
    o3=g.net=='o3'
    rows=[]
    for sig in (np.linspace(.2,1,9) if o3 else np.linspace(.15,1.,10)):
        for x in (np.linspace(-.6,2.2,29) if o3 else np.linspace(-.6,.8,25)):
            ph=phi(g.l,x,sig)
            wt=g.rules('native')[1]
            norm=ph@trap(g.l)
            inv=g.kernel(stage,'native',1.)
            if norm<(.50 if o3 else .95) or ph@(wt*inv)<1/(.95 if o3 else 1.):continue
            if o3 and (ph@(wt*(inv>0)))/norm<.8:continue
            d=g.evaluate(x,sig,stage,steps=84)
            rows.append(d)
    sub=[d for d in rows if d['roots'] and len(d['roots'])==1 and d['roots'][0]<=.1]
    return dict(grid=rows,retained=len(rows),low_single=len(sub),higher=int(sum(r['b']>1 for r in sub)),
                no_root=sum(len(r['roots'])==0 for r in rows),multiple=sum(len(r['roots'])>1 for r in rows))

def exposure_test(g):
    """Scale T at fixed noise, selection, threshold and parent mass function."""
    assert g.net=='o3'
    x,s=targets['o3']
    ph=phi(g.l,x,s)
    W=g.rate*g.vt[g.i,g.j]
    out_test={}
    for bank in ('native','calibrated'):
        a,w=g.rules(bank)
        # For f/sigma_M -> 0, S1 ~ const*(f/sigma_M)^(21/37).
        # The common prefactor cancels and N is quadratic in abundance.
        asym=(ph*w@np.sqrt(W[g.diag]))/np.sqrt((ph[g.i]*ph[g.j]*a)@W)
        seq=[g.evaluate(x,s,'evolved',bank,scale=k,steps=128) for k in (1,10,100,1000)]
        assert all(len(v['roots'])==1 for v in seq)
        assert abs(seq[-1]['b']-asym)<.04
        out_test[bank]=dict(asymptote=asym,sequence=seq)
    return out_test

def run():
    assert abs(kink-.003462)<1e-6
    assert crossings(lambda x:x,2)[0]==[] and len(crossings(lambda f:1+(f-.01)*(f-.02)*(f-.1),1)[0])==3
    result={}
    for net in ('o3','o4'):
        x,s=targets[net]
        z=result[net]={}
        g=Search(net)
        # Compact, redshift-resolved release. The bank mask is applied by rules().
        np.savez_compressed(out/(net+'_response.npz'),m=g.m,z=g.z,t=g.t,w=g.wz)
        # Verify the monotonic monochromatic relation on a dense log grid.
        ff=np.unique(np.r_[np.geomspace(1e-8,1.,1000),kink])
        for ktest in (0,4):
            mono=ff**p*smooth(ff,ktest)*np.array([S1(2.,f,1.,1.) for f in ff])
            assert np.all(np.diff(mono)>0)
        if net=='o3':z['sieve']=sieve(g)
        z['scan']=sweep(g,'local')
        z['zscan']=sweep(g,'evolved')
        print(net,{i:j for i,j in z['scan'].items() if i!='grid'},flush=True)
        for stage in ('bare','sone','local','smooth','evolved'):
            z[stage]=g.evaluate(x,s,stage,steps=128,curve=(stage=='evolved' and net=='o4'))
        if net=='o3':
            z['exposure']=exposure_test(g)
            for xx in (1.1,1.108):
                for st in ('local','smooth','evolved'):
                    z[str(xx)+st]=g.evaluate(xx,1.,st,steps=236,curve=st!='evolved')
            assert len(z['1.108smooth']['roots'])==3 and len(z['1.1smooth']['roots'])==1
            assert abs(z['local']['b']-36.175)<.001
        if net=='o4':
            z['detector']=g.evaluate(x,s,'detector')
            z['no_cross']=g.evaluate(x,s,'evolved','no_cross',curve=True)
            z['square']=g.evaluate(x,s,'evolved','square')
            assert abs(z['no_cross']['fc']-z['evolved']['fc'])<1e-12
        z['calibrated']=g.evaluate(x,s,'evolved','calibrated')
        for xx,ss in ([(.92,1.),(1.01,1.),(.5,1.)] if net=='o3' else [(.08,.4)]):
            for st in ('local','evolved'):z[str(xx)+st]=g.evaluate(xx,ss,st,steps=144)
        for st in ('bare','sone','local','smooth','evolved','calibrated'):
            r=z[st]
            assert len(r['roots'])==1
            print(net,st,r['fc'],r['roots'][0],r['b'],flush=True)
        del g
        for k,nz,nf in ([(2,128,1200),(1,255,2400)]+([(4,128,1200)] if net=='o4' else [])):
            g=Search(net,k,nz,nf)
            name='spectral' if nz==255 else 'fine'+str(k)
            z[name]=g.evaluate(x,s,'evolved',steps=90)
            if net=='o4' and k==2:z['detectorFine']=g.evaluate(x,s,'detector')
            if k==2 and net=='o3':
                z['deepFine']={bank:g.evaluate(x,s,'evolved',bank,scale=1000) for bank in ('native','calibrated')}
                z['smoothFine']=g.evaluate(1.108,1.,'smooth',steps=236)
                assert len(z['smoothFine']['roots'])==3
            if k==2 and net=='o4':
                z['noCrossFine']=g.evaluate(x,s,'evolved','no_cross')
                assert z['noCrossFine']['n_at_tenth']<g.n<z['fine2']['n_at_tenth']
            if k==2:z['calibratedFine']=g.evaluate(x,s,'evolved','calibrated')
            if k==2:z['fineLocal']=g.evaluate(x,s,'local')
            print(net,name,z[name]['fc'],z[name]['roots'],z[name]['b'],flush=True)
            del g
        (out/(net+'.json')).write_text(json.dumps(z,indent=1,allow_nan=False))
    return result
if __name__=='__main__':run()
