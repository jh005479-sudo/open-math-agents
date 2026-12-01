"""Replay the A362809 range theorem from sources in this checkout."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

def main():
    here=Path(__file__).resolve().parent
    repo=here.parents[2]
    lean=shutil.which('lean')
    if not lean or 'version 4.33.1,' not in subprocess.check_output([lean,'--version'],text=True):
        raise SystemExit('Use the pinned Lean 4.33.1 toolchain.')
    paths=[str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    if not paths:
        raise SystemExit('Run inside the pinned Mathlib environment with lake env.')
    sources=[
        (repo/'statements/oeis-a362809.lean','OMAStatements/S_oeis_a362809'),
        (repo/'reductions/oeis-a362809.R1.lean','OMAReductions/R_oeis_a362809_R1'),
        (repo/'proofs/oeis-a362809.R1.H1.lean','A362809ComponentProof'),
        (here.parent/'a362809-published-range/PublishedRange.lean','A362809RangeTransfer'),
    ]
    core=['A362809LastPrime','A362809SearchBounds','A362809FactorSearch','A362809Candidate',
          'A362809Tree','A362809CutCertificate','A362809Trial','A362809FastTree','A362809FastCertificate']
    generated=['A362809QCert24M'+str(i) for i in range(13)]
    sources.extend((here/(name+'.lean'),name) for name in core+generated+['A362809KernelRange24'])
    with tempfile.TemporaryDirectory(prefix='a362809-') as tmp:
        build=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp]+paths))
        for source, name in sources:
            local=build/(name+'.lean')
            local.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,local)
            print('Checking',name,flush=True)
            subprocess.run([lean,'-j1','-DElab.async=false','-DautoImplicit=false','-o',str(local.with_suffix('.olean')),str(local)],cwd=build,env=env,check=True)

if __name__=='__main__':
    main()
