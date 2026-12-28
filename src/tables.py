"""Generate publication numbers and all numerical table rows from the results."""
import json,re
import numpy as np
from instruments import REPO_ROOT as base,spi,DELTA_CHI2_95
from response import exact_p_formula

def read(k):
    return json.loads((base/'results'/(k+'.json')).read_text())
paper=base/'paper'
def run():
    s,t,o,r=map(read,['spi','ogle','o3','o4'])
    tab=s['table']
    cc=tab['Std']
    values={}
    def f(name,v,n=3):values[name]=f'{v:.{n}f}'
    def lines(k,rows,group=None):
        body=[' & '.join(row) for row in rows]
        if group is not None:body[group]=r'\addlinespace[2.5pt]'+'\n'+body[group]
        (paper/(k+'rows.tex')).write_text((' '+r'\\'+'\n').join(body)+'\n')
    labels=['LN 0.25','LN 0.5','LN 1','LN 1.5','PL',r'Std.\ CC','GCC 0','GCC 1','SLN 2','SLN 5']
    lines('spi',[[label]+[f'{v[key]:.3f}' for key in ('me','mc','obs','asi','shift')] for label,v in zip(labels,tab.values())],5)
    f('ToyLimit',.8*np.sqrt(2),2)
    # Berteaud et al. Sec. V. Compare fractional shifts in the two limits.
    scale=16
    f('CuspShift',scale,0)
    f('CoreShift',10,0)
    f('LocalDensity',30,0)
    excess=[100*(tab[k]['obs']-1) for k in ('Std','G0','G1','S2','S5')]
    f('StdExcess',excess[0],1)
    for label,val in [('Low',min(excess)),('High',max(excess))]:
        f('Bias'+label,val,1)
        f('Shape'+label,val/scale,1)
    evap=s['evaporation']
    values['EvapScales']=r',\,'.join(f"{v['mstar_g']/1e14:.1f}" for v in evap)
    assert all(f"{v['obs']:.3f}"==f"{cc['obs']:.3f}" for v in evap)
    audit=json.loads((base/'data/stage3_lean4_results.json').read_text())
    assert audit['status']=='PASS' and audit['theorems_checked']==len(audit['axioms'])==14
    f('LeanCount',audit['theorems_checked'],0)
    f('WitnessDirect',s['witness'][0])
    f('WitnessCarr',s['witness'][1])
    for k,h in [('StdDirect','me'),('StdCarr','mc'),('StdB','obs'),('StdRho','rho')]:f(k,cc[h])
    f('StdShift',100*(cc['shift']-1),1)
    f('PeakSigma',s['peak'][0],2)
    f('PeakFixed',s['peak'][2],2)
    f('PeakProjected',s['peak'][3],2)
    for n,key in enumerate(['TailDir','TailCarr']):f(key,s['tailprob'][n]*100,2)
    for v,name in [(tab['S5'],'Base'),(s['analytic_tail'],'Beyond')]:
        f('Tail'+name,v['obs'],4)
        f('Shift'+name,v['shift'])
    pr=s['bounded']+s['prior']+s['uncon']
    lines('prof',[[['Default','Restricted','Independent'][i//2],f"{v['x']:.2f}",f"{v['fc']:.4f}",f"{v['fe']:.3f}",f"{v['b']:.2f}",f"{v['dchi']:.1f}"] for i,v in enumerate(pr)])
    for name,key,n in [('ProfileStep','fc_coarse',2),('ProfileTail','fc_short',3)]:
        f(name,max(abs(v[key]/v['fc']-1) for v in pr)*100,n)
    prof=read('profile_check')['curves']
    assert max(abs(p[1]-p[2]) for a in prof for p in a)<1.e-6
    f('ProfileTests',sum(map(len,prof)),0)
    data=base/'data'
    cal=json.loads((data/'calibration_inputs.json').read_text())
    nfw=cal['D_factors']
    f('DSub',nfw['D_iso_sub_g_cm2_sr'],4)
    f('DTotal',nfw['D_total_g_cm2_sr'],4)
    f('PageCheck',cal['s1_rel_err_pct'],3)
    f('FsrCheck',max(abs(row[1]) for row in cal['fsr_percentages']),3)
    d=spi()
    x=cal
    R=d['U_nfw']
    norm=np.linalg.norm(R,axis=0)
    a=d['pack']['y_nfw']@R/np.maximum(norm,1.e-98)
    lim=(a+np.sqrt(DELTA_CHI2_95+np.minimum(a,0.)**2))/np.maximum(norm,1.e-99)
    for key,m,y in [('TotalHere',s['bounded_mono'][0],s['bounded_mono'][1]),
           ('TotalPublished',np.log10(x['b22_M']),x['b22_f']),('ComponentCross',d['log10_M'],lim)]:
        m=np.array(m)
        y=np.array(y)
        i=np.flatnonzero((y[:-1]<1)&(y[1:]>=1)&(m[:-1]>16))
        assert len(i)==1
        h=i[0]
        f(key,10**(np.interp(0,np.log(y[h:h+2]),m[h:h+2])-17),2)
    f('TotalResidual',read('plot_checks')['maxdiff'],2)
    for name,key in [('OgleEmp','empirical'),('OgleLow','diskA'),('OgleHigh','diskB')]:
        values[name]=r',\,'.join(f'{v[1]:.3f}' for v in t[key]['rows'])
    f('OgleMedian',t['empirical']['med'],2)
    f('OgleWorst',t['empirical']['worst'],1)
    for name,a,b in [('Halo',-5/7,10/7),('Back',2/7,23/21)]:
        h=exact_p_formula(2.,a,b,2.)
        f(name+'Rate',h,2)
        f(name+'Abun',np.sqrt(h),2)
    f('BackWidth',100*(2**(2/21)-1),2)
    def row(v,places):
        assert len(v['roots'])==1
        return [f'{n:.{d}f}' for n,d in zip((v['fc'],v['roots'][0],v['b']),places,strict=True)]
    gw=[('bare','No suppression'),('sone',r'$S_1$ only'),('evolved',r'$S_1 S_2(f\tau^{0.44})$'),
           ('local',r'$S_1 S_2(f)$'),('calibrated',r'$S_1 S_2(f\tau^{0.44})$, $q\ge0.25$')]
    lines('gw',[[label]+row(o[k],(7,7,4))+row(r[k],(6,6,4)) for k,label in gw])
    fine=[]
    dif=[]
    for v,net,nums in [(o,'O3',[281,561,281]),(r,'O4a',[171,341,681,171])]:
        for name,n in zip(['evolved','fine2']+(['fine4'] if net=='O4a' else [])+['spectral'],nums):
            star=r'$^{\ast}$' if name=='spectral' else r'$^{\phantom{\ast}}$'
            fine.append([net,str(n)+star]+row(v[name],(7,6,5)))
            if name.startswith('fine'):dif.append(abs(v[name]['b']/v['evolved']['b']-1))
    f('GridDiff',np.ceil(max(dif)*1.e4+1.e-5)/100.,2)
    lines('conv',fine,3)
    deep=o['exposure']['native']['sequence']
    values['ExposureSteps']=r',\,'.join(f"{v['scale']:.0f}" for v in deep)
    values['ExposureRatios']=r',\,'.join(f"{v['b']:.3f}" for v in deep)
    f('DeepDirect',deep[-1]['roots'][0]*1e5,2)
    f('DeepCut',o['exposure']['calibrated']['sequence'][-1]['b'])
    for net,v in [('Three',o),('Four',r)]:
        for nm,key in [('Higher','higher'),('Single','low_single'),('Keep','retained'),('Empty','no_root')]:
            f(net+nm,v['zscan'][key],0)
        assert v['zscan']['multiple']==0
    f('ThreeRatio',o['evolved']['b'],1)
    f('MeanSlope',np.log(60./o['evolved']['n_at_carr'])/np.log(o['evolved']['b']),2)
    f('ThreeAtCarr',o['evolved']['n_at_carr'],1)
    f('BareFactor',(60./o['evolved']['n_at_carr'])**(37/53),2)
    f('FourInverse',1/r['evolved']['b'],2)
    f('FourDirect',r['evolved']['roots'][0],4)
    f('FourCarr',r['evolved']['fc'],4)
    f('LowDirect',r['no_cross']['roots'][0],4)
    f('FourCount',r['evolved']['n_at_tenth'])
    f('LowCount',r['no_cross']['n_at_tenth'])
    f('ThreeNearby',o['0.92evolved']['b'],1)
    f('FourNearby',r['0.08evolved']['b'])
    f('FrameCoarse',r['detector']['b'],4)
    f('FrameFine',r['detectorFine']['b'],4)
    refined=read('refinement')
    f('LowFine',refined['o4']['n_at_tenth'])
    assert np.allclose(np.round(o['smoothFine']['roots'],6),np.round(o['1.108smooth']['roots'],6))
    values['FineRoots']=r',\,'.join(f'{v*1.e3:.3f}' for v in refined['o3']['roots'])
    values['SmoothRoots']=r',\,'.join(f'{v*1.e3:.3f}' for v in o['1.108smooth']['roots'])
    e=o['sieve']
    f('MaxWH',e['maxratio'],5)
    f('SafeWH',np.ceil(e['maxratio']*1000)/1000.)
    for name,kind,i in [('PairErr','example',3),('PopErr','example',4),('CalPopErr','restricted',4),('PairLo','restricted',0),('PairHi','restricted',1)]:
        f(name,e[kind][i],2)
    tex=(paper/'main.tex').read_text()
    unused=set(values)-set(re.findall(r'\\([A-Za-z]+)',tex))
    assert not unused,unused
    (paper/'numbers.tex').write_text(''.join(r'\newcommand{\%s}{%s}'%(k,v)+'\n' for k,v in sorted(values.items())))
    print('Generated',len(values),'numbers and four tables.')
if __name__=='__main__':run()
