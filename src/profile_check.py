"""Independent minimization across the two continuum parameters, plus Gaussian diagnostics."""
from instruments import spi, DELTA_CHI2_95
import numpy as np
from scipy import optimize
from linear import out
from scipy.optimize import differential_evolution
import json
def run():
    d=spi()
    s=json.loads((out/'spi.json').read_text())
    rng=np.random.default_rng(11237)
    pack=d['pack']
    U,y=pack['U_nfw'],pack['y_nfw']
    dc=DELTA_CHI2_95
    def inv(R):
        t=np.linalg.norm(R,axis=0)
        a=np.tensordot(y,R,axes=(0,0))/np.maximum(t,1.e-300)
        return t/(a+np.sqrt(dc+np.minimum(a,0)**2))
    ratio=[]
    for _ in range(25):
        ix=rng.integers(300,850,size=(200,6))
        W=rng.dirichlet(np.ones(6),size=len(ix))
        R=U[:,ix]
        ratio.extend((inv(R)*W).sum(axis=1)/inv(np.einsum('ijk,jk->ij',R,W)))
    assert min(ratio)>1-1e-10
    outp={'order':'uncon 17.5,17.95 then bounded 17.5,17.95','n':len(ratio),'min':min(ratio),'curves':[]}
    err=d['s22_tot']
    e=d['e_mid']
    b0=np.column_stack([d[k] for k in ['line_511','ops_cont','line_26_60','line_7','line_22']])
    P=np.zeros((2,7))
    P[-2,-2]=1/2.e-4
    P[-1,-1]=1/1.3e-4
    for label in ['uncon','bounded']:
      b0[:,1]=d['ops_cont'] if label=='uncon' else d['line_511']+4.5*d['ops_cont']
      for row in s[label]:
        g=d['w_s']*np.exp(-.5*(d['ln_M']-row['x']*np.log(10))**2)
        v=d['K22']@(g/g.sum())
        fit=d['bg_fit_'+label]
        grid=np.unique(np.r_[0.,.5,1.,row['fh'],row['fe'],
                        np.linspace(0,1.12*row['fe'],16)])
        curve=[]
        for f in grid:
            vec=np.r_[(d['d22_tot']-v*f)/err,0,0]
            def obj(x):
                X=np.column_stack([d['R22']@(np.exp(-e/x[0])*d['de']),d['R22']@((e/1000.)**x[1]*d['de']),b0])
                return optimize.nnls(np.vstack([X/err[:,None],P]),vec)[1]**2
            glob=differential_evolution(obj,[(2,30),(-2.5,-.5)],tol=1.e-10,seed=736,popsize=14,polish=True)
            loc=fit(v,f)
            curve.append([f,loc[0],glob.fun,loc[1],loc[2],fit(v,f,robust=False)[0]])
        print(row['x'],max(t[1]-t[2] for t in curve),[t for t in curve if t[0]==row['fe']],flush=True)
        outp['curves'].append(curve)
    (out/'profile_check.json').write_text(json.dumps(outp,indent=2))
    assert max(k[1]-k[2] for c in outp['curves'] for k in c)<1e-3
if __name__=='__main__':run()
