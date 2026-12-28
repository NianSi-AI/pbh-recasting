"""Independent identities and numerical consistency checks for the paper."""
from pathlib import Path
import json,re
import numpy as np
from scipy.special import roots_hermitenorm
from response import exact_p_formula,hutsi_S1_matrix
from example_spi_whitened_recast import M,recast_emf,D_sub

root=Path(__file__).resolve().parents[1]
def read(key):
    return json.loads((root/'results'/(key+'.json')).read_text())
def run():
    t,s,x,y=map(read,['spi','ogle','o3','o4'])
    # The two-bin illustration and a critical-collapse fit using only NumPy.
    assert .80<1<.80*np.sqrt(2)
    a=np.log(M/3.2e17)
    d=recast_emf(np.exp((1+1/.36)*a-np.exp(a/.36)))
    assert np.allclose([d['f_direct'],d['f_Carr']],t['witness'],rtol=1.e-11)
    # Independently evolve the density per unit mass, then convert to d ln M.
    std=t['table']['Std']
    assert [v['mstar_g'] for v in t['evaporation']]==[5.1e14,7.e14]
    for v in [std]+t['evaporation']:
        mi=np.cbrt(M**3+v.get('mstar_g',0.)**3)
        u=(mi/10.**v['xe'])**(1/.36)
        psi=M*(M/mi)**3*u*np.exp(-u)
        ev=recast_emf(psi)
        assert abs(ev['f_direct']-1)<1.e-9 and abs(ev['B_f']-v['obs'])<1.e-10
        assert f"{ev['B_f']:.4g}"==f"{std['obs']:.4g}"
        for k in (.7,1.3):
            res=recast_emf(psi,k*D_sub)
            assert abs(k*res['f_direct']-1)<1.e-9 and abs(res['B_f']-ev['B_f'])<1.e-12
    # A fitted common background can make two positive signals cancel.
    Q=np.eye(2)-np.ones((2,2))/2
    assert np.all(np.linalg.norm(Q,axis=0)>0) and np.all(Q@np.array([.5,.5])==0)
    assert all(v['obs']>=1 and v['asi']>=1 and v['shift']>=1 for v in t['table'].values())
    assert max(abs(k[1]-k[2]) for c in read('profile_check')['curves'] for k in c)<1.e-6
    for k in ['uncon','prior','bounded']:
        l,h=t[k]
        assert l['fc']<l['fe']<1 and h['fc']<1<h['fe']
        assert l['dchi']>2.705543 and h['dchi']<2.705543
    assert abs(s['empirical']['med']-18.1024)<.01
    # Compare the analytic Gaussian integral with independent 2D quadrature.
    z,w=roots_hermitenorm(72)
    w=w/np.sqrt(2*np.pi)
    for a,b,p in [(2/7,23/21,2),(-5/7,10/7,2),(-34/37,36/37,53/37),(43/74,35/74,53/37)]:
        for sig in [0,.3,1.,2.]:
            m=np.exp(sig*z)
            k=np.outer(m,m)**a*np.add.outer(m,m)**b
            inv=k.diagonal()**(1/p)
            assert abs((w@k@w)/(inv@w)**p/exact_p_formula(sig,a,b,p)-1)<5.e-12
            if p==2:
                j=(w@(inv*m**(-b/2)))*(w@(inv*m**(b/2)))
                assert min(1,2**(1-b))-1e-11<(w@k@w)/j<max(1,2**(1-b))+1.e-11
    # Counts, excluded sets, grid samples and model comparisons.
    assert x['evolved']['b']>30 and y['evolved']['b']<.6
    # At fixed masses the smooth-matter term gives the missing 21/37.
    rate=lambda f:f**(53/37)*hutsi_S1_matrix(30.,f,10/np.sqrt(np.e),np.e)
    assert abs(rate(2e-9)/rate(1e-9)-4)<1.e-5
    native,cut=[x['exposure'][bank]['sequence'] for bank in ('native','calibrated')]
    for seq,bank in [(native,'native'),(cut,'calibrated')]:
        assert [v['scale'] for v in seq]==[1,10,100,1000]
        assert all(v['stage']=='evolved' and v['bank']==bank and v['x']==v['sigma']==1
                   and len(v['roots'])==1 and v['allowed']==[[0,v['roots'][0]]] for v in seq)
        assert abs(seq[0]['b']-x['evolved' if bank=='native' else 'calibrated']['b'])<1.e-9
        assert abs(x['deepFine'][bank]['b']/seq[-1]['b']-1)<.005
        assert seq[-1]['roots'][0]<.02*.004
    assert all(a['fc']==b['fc'] for a,b in zip(native,cut,strict=True))
    assert native[-2]['b']>1>native[-1]['b'] and cut[-1]['b']>1
    assert native[-1]['n_at_carr']>60>cut[-1]['n_at_carr']
    assert x['exposure']['native']['asymptote']<1<x['exposure']['calibrated']['asymptote']
    print('Mass loss, projected cancellation and exposure tests passed:',[v['b'] for v in native],cut[-1]['b'])
    assert abs(y['no_cross']['fc']-y['evolved']['fc'])<1e-13
    assert y['no_cross']['n_at_tenth']<np.log(10.)<y['evolved']['n_at_tenth']
    assert y['noCrossFine']['n_at_tenth']<np.log(10.)<y['fine2']['n_at_tenth']
    assert x['sieve']['maxratio']<1.125 and x['sieve']['restricted'][2]>=.25
    for v in [x,y]:
        for name in ['fine2','spectral']:
            assert abs(v[name]['b']/v['evolved']['b']-1)<.002
        assert (v['calibrated']['b']-1)*(v['evolved']['b']-1)>0
        for k in ['scan','zscan']:
            g=v[k]
            assert len(g['grid'])==g['retained']
            sub=[a for a in g['grid'] if len(a['roots'])==1 and a['roots'][0]<=.1]
            assert len(sub)==g['low_single'] and sum(a['b']>1 for a in sub)==g['higher']
            assert all(a['b'] is None for a in g['grid'] if not a['roots'])
    for q in [x['1.1local'],x['1.108smooth'],x['smoothFine'],read('refinement')['o3']]:
        a,b,c=q['roots']
        assert q['allowed']==[[0,a],[b,c]]
    assert len(x['1.1smooth']['roots'])==len(x['1.108evolved']['roots'])==1
    paper=root/'paper'
    tex=(paper/'main.tex').read_text()
    figures=re.findall(r'\\includegraphics(?:\[[^]]*\])?\{([^}]+)\}',tex)
    assert len(figures)==6 and set(figures)=={p.name for p in (root/'figs').glob('*.pdf')}
    macros=re.findall(r'\\newcommand\{\\([A-Za-z]+)\}',(paper/'numbers.tex').read_text())
    assert macros and len(macros)==len(set(macros)) and not set(macros)-set(re.findall(r'\\([A-Za-z]+)',tex))
    assert set(re.findall(r'\\input\{([^}]+)\}',tex))=={'numbers.tex','spirows.tex','profrows.tex','gwrows.tex','convrows.tex'}
    assert not any(re.search(r'(?<!\\)%',p.read_text()) for p in paper.glob('*.tex'))
    for name,places in [('gw',(7,7,4,6,6,4)),('conv',(7,6,5))]:
        for line in (paper/(name+'rows.tex')).read_text().splitlines():
            if line.startswith(r'\addlinespace'):continue
            cells=line.rstrip('\\ ').split(' & ')[-len(places):]
            assert all(re.fullmatch(r'\d+\.\d{%d}'%d,cell) for cell,d in zip(cells,places,strict=True))
    print('PASS:',len(macros),'unique numerical macros, all used; clean TeX and fixed decimal places.')
    print('PASS: SPI, foreground, analytic rate identities, selections, crossings, scans, convergence and figures.')
if __name__=='__main__':run()
