"""Direct and recast SPI component limits for a mass fraction per d ln M.

Only NumPy and data/spi_22bin_whitened_recast_pack.npz are needed.
The input is normalized over the tabulated interval using Simpson weights.
Use absolute masses in grams. The normalization uses the subtracted NFW
column specified in the accompanying paper. Rescaling this column assumes
the same spatial template and data extraction.
"""
from pathlib import Path
import numpy as np

path=Path(__file__).resolve().parents[1]/'data'/'spi_22bin_whitened_recast_pack.npz'
with np.load(path) as z:
    M,U,y=z['M_g'],z['U_nfw'],z['y_nfw']
    D_sub=float(z['D_iso_sub_g_cm2_sr'])
    d=float(z['delta_chi2_95'])
assert U.shape==(22,1201) and np.allclose(np.diff(np.log10(M)),.005)
weights=np.ones(len(M))
weights[1:-1:2]=4.
weights[2:-2:2]=2.
def inverse_limit(u):
    h=np.linalg.norm(u,axis=0)
    a=y@u/np.maximum(h,1.e-100)
    return h/(a+np.sqrt(d+np.minimum(a,0.)**2))

def recast_emf(psi_lnM,D_sub_override=None):
    a=np.asarray(psi_lnM,dtype=float)
    assert a.shape==M.shape and np.all(np.isfinite(a)) and np.min(a)>=0 and a.max()>0
    w=a*weights
    w/=w.sum()
    scale=1. if D_sub_override is None else float(D_sub_override)/D_sub
    assert scale>0
    u=scale*U
    fe=1/inverse_limit(u@w)
    fc=1/(inverse_limit(u)@w)
    rho=(np.linalg.norm(u@w)/(np.linalg.norm(u,axis=0)@w))**2
    return dict(f_direct=float(fe),f_Carr=float(fc),B_f=float(fe/fc),rho_bar=float(rho))

if __name__=='__main__':
    x=np.log(M/3.2e17)
    values=recast_emf(np.exp((1+1/.36)*x-np.exp(x/.36)))
    print(values)
    assert abs(values['f_direct']-1.22056)<2.e-5
    assert abs(values['f_Carr']-.82273)<2.e-5
