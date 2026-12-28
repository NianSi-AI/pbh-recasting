"""Build nested detector grids from the local spectra. Cache files are disposable."""
from pathlib import Path
import numpy as np
from response import (LVK_DIR,build_pdet_interpolator,compute_vt_matrices_vectorized)
base=Path(__file__).resolve().parents[1]
cache=base/'build'/'response'
def mass_grid(net,k):
    if net=='o3':
        return 10.**np.linspace(-1.,2.5,280*k+1)
    # In log mass the segments [.2,1] and [2,10] are translates by one decade.
    a=np.geomspace(.2,1.,70*k+1)
    m=np.r_[a,np.geomspace(1.,2.,30*k+1)[1:-1],10.*a]
    assert m[70*k]==1 and m[-1]==10 and np.max(abs(m[:70*k+1]/m[100*k:]-.1))<2e-15
    return m

def build(net,k=1,nz=128,nfreq=1200):
    cache.mkdir(exist_ok=True,parents=True)
    path=cache/f'{net}_{k}_{nz}_{nfreq}.npz'
    if path.exists():return path
    m=mass_grid(net,k)
    f=np.geomspace(15,4500,nfreq)
    def psd(name):
        v=np.loadtxt(LVK_DIR/(name+'.txt'))
        return np.interp(f,v[:,0],v[:,1],left=1e-18,right=1e-18)**2
    if net=='o3':
        noise=1/sum(1/psd(s) for s in ['aligo_O3actual_H1','aligo_O3actual_L1','avirgo_O3actual'])
        opts=(.90,8.,20.)
    else:
        noise=psd('aligo_O4low')/2.
        opts=(.76*.55,11.,45.)
    grid,prob=build_pdet_interpolator()
    assert prob[0]==1 and prob[-1]==0 and np.all(np.diff(prob)<=0)
    vt,vc,w,t,z=compute_vt_matrices_vectorized(m,f,noise,*opts,grid,prob,nz)
    assert np.allclose(vt,vt.T) and np.all(vt>=0)
    if net=='o3' and k==1 and nz==128 and nfreq==1200:
        old=np.load(LVK_DIR/'vt_matrices_stage2.npz')
        assert np.allclose(vt,old['VT_o3'],rtol=1e-9,atol=1e-15)
    tmp=path.with_suffix('.tmp.npz')
    np.savez(tmp,m=m,vt=vt,vc=vc,w=w,t=t,z=z)
    tmp.replace(path)
    print('Generated',path.name,'size',vt.shape,flush=True)
    return path

if __name__=='__main__':
    for spec in [('o3',1),('o4',1),('o4',2),('o3',2),('o4',4),('o4',1,255,2400),('o3',1,255,2400)]:
        build(*spec)
