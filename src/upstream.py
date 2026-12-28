"""Supply the eight upstream files used only for full numerical replay."""
from pathlib import Path
import hashlib
import json
from urllib.request import urlopen

def stage(data, source=None, fetch=False):
    ogle = 'multibin_responses/ogle_20yr'
    lvk = 'lvk_o3_o4a'
    specs = json.loads((data / 'multibin_responses/manifest.json').read_text())['ogle_20yr']['files']
    asds = json.loads((data / lvk / 'manifest.json').read_text())['asd_files']
    inputs = [(Path(ogle) / name, specs[name]) for name in
              ['table1.txt', 'table8.txt', 'eff_o3_o4.tar.gz', 'limits.txt']]
    inputs += [(Path(lvk) / name, asds[name]) for name in
               ['aligo_O3actual_H1.txt', 'aligo_O3actual_L1.txt', 'avirgo_O3actual.txt', 'aligo_O4low.txt']]
    assert len(inputs) == 8 and len(set(path for path, _ in inputs)) == 8
    for rel, info in inputs:
        dst = data / rel
        if dst.exists():
            raw = dst.read_bytes()
        elif source is not None:
            raw = (source / rel).read_bytes()
        elif fetch:
            url = info['url']
            if not url.startswith(('https://www.astrouw.edu.pl/', 'https://dcc.ligo.org/')):
                raise ValueError(url)
            print('Retrieving', url, flush=True)
            with urlopen(url, timeout=60) as r:
                raw = r.read(info['bytes'] + 1)
        else:
            raise SystemExit(f'Missing {rel}. Use --full --inputs DIR with a local data mirror or --full --fetch for upstream downloads.')
        if len(raw) != info['bytes'] or hashlib.sha256(raw).hexdigest() != info['sha256']:
            raise ValueError(f'Input does not match the recorded bytes and SHA-256 for {rel}')
        if not dst.exists():
            dst.parent.mkdir(parents=True, exist_ok=True)
            with dst.open('xb') as f:
                f.write(raw)
    print('Verified eight OGLE and detector files against the original input manifests.', flush=True)
