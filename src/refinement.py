"""Recheck the second allowed interval and the fixed-diagonal experiment."""
from mergers import Search,targets,out
import json
def run():
    checks={}
    for net in ('o3','o4'):
        g=Search(net,nz=255,nfreq=2400)
        if net=='o3':
            d=g.evaluate(1.108,1.,'smooth',steps=256)
            assert len(d['roots'])==3
        else:
            d=g.evaluate(*targets[net],'evolved','no_cross')
            assert d['n_at_tenth']<g.n
        print(d['roots'],d['n_at_tenth'])
        checks[net]=d
    (out/'refinement.json').write_text(json.dumps(checks,indent=1))
if __name__=='__main__':run()
