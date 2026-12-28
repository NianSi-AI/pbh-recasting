"""Build a new copy without modifying any of the archived materials."""
import sys, os, shutil, subprocess, tempfile, argparse, hashlib, json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--full',action='store_true',help='Also recalculate limits from fixed SPI columns, OGLE inputs, noise curves.')
    a.add_argument('--pdf',action='store_true',help='Compile PRD manuscript in the new output folder.')
    a.add_argument('--out',type=Path,help='New output directory. Defaults to a unique temporary folder.')
    raw=a.add_mutually_exclusive_group()
    raw.add_argument('--inputs',type=Path,help='Path to an existing data mirror for full offline replay.')
    raw.add_argument('--fetch',action='store_true',help='Retrieve and verify the eight external inputs in the new directory.')
    opt=a.parse_args()
    if (opt.inputs is not None or opt.fetch) and not opt.full:
        a.error('--inputs and --fetch require --full')
    if opt.out:
        dest=opt.out.resolve()
        dest.mkdir(exist_ok=False,parents=True)
    else:
        dest=Path(tempfile.mkdtemp(prefix='PBH_replay_'))
    print('Replay directory:',dest,flush=True)
    for row in (ROOT/'data'/'stage3_lean4_sha256.txt').read_text().splitlines():
        sha,name=row.split(maxsplit=1)
        assert digest(ROOT/name)==sha,name
    for sub in ['src','data','lean']:
        shutil.copytree(ROOT/sub,dest/sub,ignore=shutil.ignore_patterns('__pycache__','*.pyc','.DS_Store'))
    if opt.full:
        from upstream import stage
        stage(dest/'data',opt.inputs,opt.fetch)
    for sub in ['paper','results','figs','build']:
        (dest/sub).mkdir()
    for name in ['main.tex','refs.bib']:shutil.copy2(ROOT/'paper'/name,dest/'paper'/name)
    env=dict(os.environ,MPLCONFIGDIR=str(dest/'build'/'mpl'),PYTHONDONTWRITEBYTECODE='1',
             VECLIB_MAXIMUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
    def call(*args,cwd=dest):
        print('Running',*args,flush=True)
        subprocess.run(list(args),cwd=cwd,env=env,check=True)
    def script(name):call(sys.executable,'-u','src/'+name+'.py')
    script('example_spi_whitened_recast')
    if opt.full:
        for sub in ['linear','profile_check','mergers','refinement']:script(sub)
    else:
        for path in (ROOT/'results').glob('*.json'):
            shutil.copy2(path,dest/'results'/path.name)
    for sub in ['figures','tables','verify']:script(sub)
    compare={}
    for name in ['numbers.tex','spirows.tex','profrows.tex','gwrows.tex','convrows.tex']:
        compare[name]=(dest/'paper'/name).read_bytes()==(ROOT/'paper'/name).read_bytes()
    print('Published rounding reproduced:',compare,flush=True)
    if opt.pdf:
        def tex():
            call('pdflatex','-interaction=nonstopmode','-halt-on-error','main.tex',cwd=dest/'paper')
        tex()
        call('bibtex','main',cwd=dest/'paper')
        tex()
        tex()
        log=(dest/'paper'/'main.log').read_text(errors='replace')
        blg=(dest/'paper'/'main.blg').read_text(errors='replace')
        for term in ('Warning:', 'Warning--', 'undefined references', 'Overfull', 'Underfull', 'Missing character:'):
            assert term not in log+blg,term
        print('Final LaTeX and BibTeX logs clean.',flush=True)
    print('Output:',dest)
    if not all(compare.values()):raise SystemExit('At least one numerical file differs. Inspect the printed output path.')
if __name__=='__main__':main()
