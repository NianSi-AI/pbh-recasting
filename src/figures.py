"""Make the six publication figures. All plotted points come from the analysis."""
import json
from pathlib import Path
import numpy as np
from scipy.special import roots_hermitenorm
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter,NullFormatter
from instruments import spi,REPO_ROOT as base,DELTA_CHI2_95 as delta

plt.rcParams.update({'font.family':'serif','font.serif':['STIXGeneral'],'mathtext.fontset':'stix',
 'font.size':9.4,'axes.titlesize':9.85,'axes.labelsize':9.85,'xtick.labelsize':8.9,'ytick.labelsize':8.9,
 'legend.fontsize':8.75,'legend.frameon':False,'legend.handlelength':2,'legend.handletextpad':.55,
 'legend.borderaxespad':.45,'axes.linewidth':.65,'xtick.direction':'in','ytick.direction':'in',
 'lines.linewidth':1.65,'axes.titlepad':6,'pdf.fonttype':42,'axes.unicode_minus':True,
 'xtick.major.size':3.5,'ytick.major.size':3.5,'axes.labelpad':4.6})
bl,rd,gr,bk,gy='#00689E','#C5430C','#008273','#162235','#596477'
out=base/'figs'
def pair(h=2.95,ws=.31,rat=(1,1),left=.076,bot=.173):
    fig,aa=plt.subplots(1,2,figsize=(7.25,h),gridspec_kw={'width_ratios':rat})
    fig.subplots_adjust(left=left,right=.977,bottom=bot,top=.895,wspace=ws)
    return fig,*aa
def save(fig,name):
    fig.savefig(out/(name+'.pdf'),dpi=450,bbox_inches='tight',pad_inches=.022,
                metadata={'CreationDate':None})
    plt.close(fig)
def ref(ax,y=1):
    ax.axhline(y,c=gy,ls=(0,(3,2)),lw=.95,zorder=0)
def read(k):
    return json.loads((base/'results'/(k+'.json')).read_text())
def points(ax,xy,color):
    ax.plot(*xy,'o',mec='white',mew=.7,ms=5.2,color=color,zorder=6)
def spi_plots(s,d):
    l,U,w,y=d['ln_M'],d['U_nfw'],d['w_s'],d['pack']['y_nfw']
    def inv(v):
        n=np.linalg.norm(v,axis=0)
        t=y@v/np.maximum(n,1e-100)
        return n/(t+np.sqrt(delta+np.minimum(t,0.)**2))
    m=np.linspace(2.55,3.9,271)
    a=l[:,None]-np.log(m[None,:]*1.e17)
    g=np.exp((1+1/.36)*a-np.exp(a/.36))*w[:,None]
    g/=g.sum(axis=0)
    fe,fc=1/inv(U@g),1/(inv(U)@g)
    row=s['table']['Std']
    assert abs(np.interp(3.2,m,fe)-s['witness'][0])<1.e-6
    fig,ax,bx=pair(ws=.33,rat=[1.18,1.],left=.082)
    ax.axvspan(row['me'],row['mc'],color='#E3ECF1',zorder=-5)
    ax.text((row['me']+row['mc'])/2,2.19,'Only the recast\nexcludes $f=1$',
            color=bk,ha='center',va='top',fontsize=8.8)
    ref(ax)
    ax.plot(m,fe,c=bl,label='Direct fit')
    ax.plot(m,fc,c=rd,ls='--',label='Recast')
    ax.vlines(3.2,*s['witness'][::-1],lw=.9,color=bk)
    for y0,col in zip(s['witness'],[bl,rd]):points(ax,(3.2,y0),col)
    ax.set(xlim=(2.55,3.9),ylim=(.4,2.3),xticks=np.arange(2.6,4.,.2),yticks=[.5,1.,1.5,2.],
       title='(a)  Standard critical collapse',xlabel=r'Peak mass $M_p\ (10^{17}\,\mathrm{g})$',ylabel=r'Upper limit on $f_{\rm PBH}$')
    ax.legend(loc='upper left')
    labels=['LN 0.5','LN 1','Std. CC','GCC 0','GCC 1','SLN 2','SLN 5']
    y1=np.arange(len(labels))
    for pos,k in enumerate(['L0.5','L1','Std','G0','G1','S2','S5']):
        t=s['table'][k]
        offset=.195
        bx.hlines(pos+offset,1,t['obs'],color='#B8CED9',lw=1.1)
        bx.plot(t['obs'],pos+offset,'o',c=bl,ms=4.8,label='Observed' if not pos else None)
        bx.plot(t['asi'],pos-offset,'D',ms=4.35,mfc='white',mec=bk,mew=.9,label='Asimov' if not pos else None)
    bx.axvline(1,c=gy,ls='--',lw=.9)
    bx.set(xlim=(.95,1.92),ylim=(6.55,-1.63),yticks=y1,yticklabels=labels,xticks=[1,1.2,1.4,1.6,1.8],
       title=r'(b)  At $f_{\rm dir}=1$',xlabel=r'Limit ratio $B_f=f_{\rm dir}/f_{\rm Carr}$')
    bx.legend(ncol=2,loc='upper center',columnspacing=1,handlelength=1.2)
    bx.tick_params(axis='y',length=0)
    save(fig,'spi_limits')

    fig,ax,bx=pair(ws=.38,rat=[.92,1.18],left=.077)
    x=np.linspace(16.2,17.85,331)
    ix=np.rint((x-np.log10(d['M_grid'][0]))/.005).astype(int)
    assert np.max(abs(d['log10_M'][ix]-x))<1e-9
    h=U[:,ix]/np.linalg.norm(U[:,ix],axis=0)
    im=ax.pcolormesh(x,x,h.T@h,cmap='cividis',vmin=0,vmax=1,shading='auto',rasterized=True)
    contours=ax.contour(x,x,h.T@h,levels=[.2,.5,.9],colors=['white','white',bk],
                        linestyles=['--','-',':'],linewidths=.85)
    cb=fig.colorbar(im,ax=ax,pad=.044,fraction=.048,ticks=np.linspace(0,1,6))
    cb.ax.tick_params(labelsize=8.8,direction='out')
    a=l-np.log(1e17*row['me'])
    u=np.exp((1+1/.36)*a-np.exp(a/.36))*w*np.linalg.norm(U,axis=0)
    q=np.interp([.1,.9],(u.cumsum()-.5*u)/u.sum(),d['log10_M'])
    # This is a marginal interval on M, not a slice at a particular M'.
    # Its upper quantile is just 1.4 points from the peak in the printed panel.
    ax.plot(q,[.865]*2,'|-',transform=ax.get_xaxis_transform(),
            c='#FF681A',ms=7,mew=1.65,lw=2.2)
    points(ax,(row['xe'],row['xe']),rd)
    ticks=[16.4,16.8,17.2,17.6]
    ax.set(aspect='equal',xticks=ticks,yticks=ticks,xlabel=r'$\log_{10}(M/\mathrm{g})$',ylabel=r"$\log_{10}(M'/\mathrm{g})$",title=r'(a)  Spectral overlap $\rho(M,M^\prime)$')
    ax.tick_params(direction='out')
    labels=ax.clabel(contours,fmt='%.1f',fontsize=8.9,inline_spacing=2,
                     manual=[(16.88,16.77),(17.08,16.83),(17.31,16.90)])
    assert {s.get_text() for s in labels}=={'0.2','0.5','0.9'}
    ax.text(.08,.916,r'10%–90% of $\pi$',transform=ax.transAxes,color='white',fontsize=8.9)
    sig,nfw,tot,pr=np.array(s['curves']).T
    kap=np.linalg.norm((h[:,161]-h[:,159])/(.01*np.log(10)))
    assert abs(kap-2.09)<.01
    bx.plot(sig,pr,c=rd,label='Total, projected')
    bx.plot(sig,nfw,c=bl,lw=2.1,label='NFW component')
    bx.plot(sig,tot,c=gr,ls='--',label='Total, fixed continuum')
    t=sig[sig<=.5]
    bx.plot(t,1+.5*(kap*t)**2,c=bk,ls=':',lw=1.65,label='NFW, small $\\sigma$')
    bx.set(xlim=(0,1.5),ylim=(.82,7.7),xticks=np.arange(0,1.6,.3),yticks=[1,2,3,4,5,6,7],
       xlabel=r'Lognormal width $\sigma$',ylabel=r'Asimov limit ratio $B_f$',title=r'(b)  Spectra centered at $10^{17}\,\mathrm{g}$')
    bx.legend(loc='upper left',labelspacing=.27,ncol=1)
    save(fig,'spi_overlap')


def gw_plots(o,r):
    fig,ax,bx=pair(ws=.27,left=.073,rat=[.97,1.03])
    s=np.linspace(.001,3,200)
    z,w=roots_hermitenorm(90)
    p=53/37
    for b,c,txt in [(36/37,bl,'Intrinsic rate'),(35/74,rd,'Inspiral weighting')]:
        e=np.cosh(s[:,None]*z/np.sqrt(2))**b@(w/np.sqrt(2*np.pi))
        dc=np.sqrt(4*p/((2-p)*s*s)*np.log(e))
        assert abs(dc[0]-np.sqrt(p*b/(2-p)))<1e-6
        ax.plot(s,dc,c=c,label=txt)
    for d,c in [(32/37,bl),(121/74,rd)]:ax.axhline(d,c=c,ls='--',lw=1.25)
    ax.text(.12,1.661,'Inspiral slope',color=rd,va='bottom')
    ax.text(.12,.838,'Intrinsic slope',color=bl,va='top')
    ax.text(.15,1.506,'Intrinsic boundary',color=bl,va='top')
    ax.text(.15,1.142,'Inspiral boundary',color=rd,va='bottom')
    ax.set(xlim=(0,3),ylim=(.64,1.88),yticks=[.8,1,1.2,1.4,1.6,1.8],xlabel=r'Lognormal width $\sigma$',
           ylabel=r'Diagonal slope $|2a+b|$',title=r'(a)  Power laws with $p=53/37$')
    cat=['bare','sone','evolved']
    xx=np.arange(3)
    bx.set_yscale('log')
    ref(bx)
    for k,c,m,txt in [(o,bl,'o','O3 model'),(r,rd,'s','O4a model')]:
        vals=np.array([k[u]['b'] for u in cat])
        bx.plot(xx,vals,m+'-',color=c,ms=5.6,markeredgecolor='white',markeredgewidth=.6,label=txt)
        for j,v in enumerate(vals):
            bx.annotate(f'{v:.2f}' if v<10 else f'{v:.1f}',(j,v),xytext=(0,5 if c==bl else -6),
                  textcoords='offset points',color=c,ha='center',va='bottom' if c==bl else 'top',fontsize=8.5)
    bx.set(xticks=xx,xticklabels=['Neither',r'$S_1$ only',r'$S_1\,S_2(z)$'],xlim=(-.26,2.26),
       ylim=(.19,80),yticks=[.3,1,3,10,30],ylabel=r'Limit ratio $B_f$',xlabel='Suppression factors included',
       title='(b)  Two early-binary populations')
    bx.yaxis.set_major_formatter(FuncFormatter(lambda v,_:f'{v:g}'))
    bx.legend(loc='upper left')
    bx.text(1.28,1.42,'Recast too stringent',color=bk,ha='center',va='center',fontsize=8.8)
    bx.text(1.28,.73,'Recast too weak',color=bk,ha='center',va='center',fontsize=8.8)
    save(fig,'gw_sign')

    fig,ax,bx=pair(ws=.29,left=.07)
    y=np.log(10.)
    ref(ax,y)
    t=r['evolved']
    for key,c,ls,txt in [('evolved',bl,'-','Full selection'),('no_cross',rd,'--','Both masses $\\leq 1\\,M_\\odot$')]:
        z=r[key]
        ax.plot(z['f'],z['counts'],ls,c=c,label=txt)
        points(ax,(.1,z['n_at_tenth']),c)
    fc=t['fc']
    ax.plot([fc,fc],[0,t['n_at_carr']],c=bk,lw=1,ls=':')
    ax.plot(fc,t['n_at_carr'],'D',c=bk,ms=4)
    ax.text(fc-.004,.30,r'$f_{\rm Carr}$',color=bk,ha='right')
    ax.text(.013,y+.10,r'$\ln 10$',color=bk)
    ax.set(xlim=(.008,.202),xticks=[.05,.10,.15,.20],ylim=(0,4.77),
         ylabel='Expected detections',xlabel=r'PBH fraction $f$',title='(a)  O4a model, identical diagonal')
    ax.legend(loc='upper left')
    d=o['sieve']
    q=np.array(d['q'])
    bx.axvspan(.01,.25,color='#F1F1F1',zorder=-5)
    bx.axvline(.25,c=gy,ls=':',lw=1)
    ref(bx,0)
    bx.semilogx(q,d['slice'],color=bl,label=r'$m_{\rm high}=100\,M_\odot$')
    bx.semilogx(q,100*(2**(1-36/37)*np.cosh(18/37*np.log(q))/np.cosh(.5*np.log(q))**(36/37)-1),
            color=gr,ls='--',label='Power law alone')
    ex=d['example']
    bx.plot(ex[2],ex[4],'s',ms=5,c=bk,label=r'$10+100$ mixture')
    other=d['restricted']
    bx.plot(other[2],other[4],'D',ms=5,mfc='white',mec=rd,mew=1.35,
            label='$%.1f+%.1f$ mixture'%tuple(other[:2]))
    points(bx,(ex[2],ex[3]),bl)
    bx.set(ylim=(-12.1,15.1),xlim=(.01,1.),yticks=[-12,-8,-4,0,4,8,12],
          xlabel=r'Mass ratio $q$',ylabel='Rate error  (%)',title='(b)  O3 model, fixed pair kernel')
    bx.legend(loc='upper left',fontsize=8.7,labelspacing=.18,handlelength=1.45)
    bx.text(.058,4.4,'Waveform extrapolation',color=gy,ha='center',fontsize=8.8)
    bx.text(.058,-2.1,'Rate underestimated',color=bk,ha='center',fontsize=8.8)
    save(fig,'gw_pairs')

    fig,ax,bx=pair(h=2.78,ws=.30,left=.078,bot=.18)
    for a,keys,xx,yy in [(ax,['1.1local','1.1smooth'],(2.5,19),(50.,67.3)),
                           (bx,['1.108smooth'],(4.55,13.1),(59.4,60.31))]:
        ref(a,60.)
        for key in keys:
            d=o[key]
            islocal=key.endswith('local')
            c=bl if islocal else rd
            ls='-' if islocal else '--'
            a.plot(np.array(d['f'])*1e3,d['counts'],c=c,ls=ls)
            # Keep both roots at their fitted abscissae even at the near coincidence.
            style=dict(marker='o',ms=7.3 if islocal else 4.6,mew=1.15 if islocal else .55,
                       mec=c if islocal else 'white',mfc='white' if islocal else c)
            a.plot(np.array(d['roots'])*1.e3,60*np.ones(len(d['roots'])),ls='none',
                   zorder=6 if islocal else 7,**style)
            if a is ax:
                ax.plot([],[],c=c,ls=ls,label='Piecewise' if islocal else 'Smooth',**style)
        a.set(xlim=xx,ylim=yy,xlabel=r'PBH fraction $10^3 f$',ylabel='Expected detections')
    for i,j in zip([o['1.108smooth']['roots'][0],o['1.108smooth']['roots'][2]],[o['1.108smooth']['roots'][1],.014]):
        bx.axvspan(1e3*i,1e3*j,color='#FBE6DC',zorder=-5)
    ax.set(title=r'(a)  $x=1.100$',xticks=[3,6,9,12,15,18])
    bx.set(title=r'(b)  $x=1.108$, smooth prescription',xticks=[5,7,9,11,13],yticks=np.arange(59.4,60.3,.2))
    ax.legend(loc='lower right')
    bx.text(9.25,60.18,'Allowed',ha='center',color=bk,fontsize=9.2)
    save(fig,'gw_crossings')

def calibration(s,d):
    z=json.loads((base/'data'/'calibration_inputs.json').read_text())
    x,y=np.array(z['b22_M'])/1e17,np.array(z['b22_f'])
    i=np.argsort(x)
    x,y=x[i],y[i]
    u,v=np.array(s['bounded_mono'])
    pred=np.interp(np.log10(x)+17,u,np.log10(v))
    diff=pred-np.log10(y)
    assert np.all(np.diff(u)>0)
    m=d['M_grid']/1.e17
    n=d['U_nfw']
    r=np.linalg.norm(n,axis=0)
    t=d['pack']['y_nfw']@n/np.maximum(r,1e-100)
    fe=(t+np.sqrt(delta+np.minimum(t,0.)**2))/np.maximum(r,1.e-100)
    fig,ax,bx=pair(h=2.7,ws=.28,left=.083,bot=.188)
    ax.loglog(10**(u-17),v,c=bl,label='Total, profiled')
    ax.loglog(x,y,'o',ms=3.3,mew=.85,mfc='white',mec=bk,zorder=4,label='Berteaud et al., total')
    ax.loglog(m,fe,'--',c=rd,label='NFW component')
    ref(ax)
    ax.set(ylim=(.001,6.),ylabel=r'Upper limit on $f_{\rm PBH}$',title='(a)  Monochromatic limits')
    ax.legend(loc='lower right',labelspacing=.25)
    ref(bx,0)
    bx.semilogx(x,diff,'o-',c=bl,lw=1,ms=3.5)
    bx.set(ylabel=r'$\log_{10}(f_{\rm prof}/f_{\rm published})$',title='(b)  Total-spectrum residual')
    for a in (ax,bx):
        a.set(xlim=(.18,5.4),xticks=[.2,.5,1,2,5],xlabel=r'Mass $M\ (10^{17}\,\mathrm{g})$')
        a.xaxis.set_major_formatter(FuncFormatter(lambda v,_:f'{v:g}'))
        a.xaxis.set_minor_formatter(NullFormatter())
    save(fig,'spi_check')
    return max(abs(diff))
def run():
    out.mkdir(exist_ok=True)
    s,d=read('spi'),spi()
    spi_plots(s,d)
    gw_plots(read('o3'),read('o4'))
    diff=calibration(s,d)
    print('Largest digitization residual (dex)',diff)
    (base/'results'/'plot_checks.json').write_text(json.dumps({'maxdiff':diff}))
if __name__=='__main__':run()

