"""Freeze current source bytes and one finite hosted gate; no native invocation."""
from pathlib import Path
import argparse, hashlib, json, re, shutil

HERE=Path(__file__).resolve().parent
NAMES=['ClearBit','PairSum','PairSumWord64']
PACKET='research/checkpoints/serotine75-k1-pairsum-20261224/gate'
BRANCH='research/serotine75-k1-pairsum-verify-20261224'

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

p=argparse.ArgumentParser();p.add_argument('--source-root',type=Path,required=True)
a=p.parse_args()
targets=[];endpoints=[]
for n in NAMES:
    module='P196.K1MaskNormalization.'+n
    source=a.source_root/('P196/K1MaskNormalization/'+n+'.lean')
    raw=source.read_text();ns=re.findall(r'(?m)^namespace\s+([\w.]+)\s*$',raw)
    if len(ns)!=1:raise SystemExit('Expected one namespace: '+n)
    names=re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',raw)
    names=[x if x.startswith(ns[0]+'.') else ns[0]+'.'+x for x in names]
    dest=HERE/'sources/P196/K1MaskNormalization'/(n+'.lean.txt')
    dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,dest)
    targets.append({'module':module,'source_path':str(dest.relative_to(HERE)),
                    'sha256':sha(dest),'bytes':dest.stat().st_size,
                    'imports':re.findall(r'(?m)^import\s+([\w.]+)\s*$',raw),'endpoints':names})
    endpoints+=names
if len(endpoints)!=22 or len(set(endpoints))!=22:raise SystemExit('Initial gate must preserve its22 named endpoints')
c={'schema':'p196-r75-core-only-gate-v1','repository':'taco-jpg/p196-algorithm',
   'original_cpp_blob':'e84723cbd3d0d0c4321701227a2d623895af86e6',
   'controls':{n:sha(HERE/n) for n in ['gate.py','runtime_inputs.py','prior_reuse.py']},
   'targets':targets,'endpoints':endpoints,'dependencies':[],
   'policy':{'memory_bytes':2*1024**3,'stage_wall_seconds':30,'threads':1,
             'allowed_axioms':['propext','Classical.choice','Quot.sound']},
   'archives':{'runtime':{'artifact_id':17786433755,'download_limit_bytes':734003200,
       'format':'zip','kind':'artifact','run_id':51633588102,
       'sha256':'5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8',
       'source_commit':'f4f212529c90473e67ab365a992af37a9d9d5df9'}},
   'runtime':{'archive':'runtime','checker_commit':'e11f65c651edd58d68ba260015d2bfde5102cd7f',
       'checker_path':'runtime/checker/.lake/build/bin/lean4checker',
       'lean_path':'runtime/toolchain/bin/lean','manifest_member':'runtime_manifest.json',
       'manifest_sha256':'7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9',
       'tar_member':'runtime.tar.gz','tar_sha256':'0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80',
       'lean_sha256':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
       'checker_sha256':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'}}
c['reuse']={'archive': 'prior_acceptance', 'artifact_id': 17798471161, 'artifact_bytes': 1068556, 'artifact_sha256': 'ede9c0c328552af941dce9964ce2968ba4a9552f1a38fc8629272bba1c43d3e3', 'carrier_commit': 'c1fa0e8ea1a91b11023bdda804597d8193f3e6cd', 'run_id': 51659757464, 'manifest_sha256': '785ec60ae6c95a7a5345355b6d48b70a764ae08e3ccd518ee44b71f9f8514d73', 'modules': ['P196.K1MaskNormalization.ClearBit', 'P196.K1MaskNormalization.PairSum'], 'object_hashes': {'P196.K1MaskNormalization.ClearBit': 'beab9ea32d25ba0cda27c91d06a76f7cf01bb9b53d673e5396516e0dc906ebed', 'P196.K1MaskNormalization.PairSum': 'd6a96c9725beb552413f0124cd746c497ac1af2f3937e32e7899b20947a3cea9'}}
c['archives']['prior_acceptance']={'artifact_id': 17798471161, 'download_limit_bytes': 2097152, 'format': 'zip', 'kind': 'artifact', 'run_id': 51659757464, 'sha256': 'ede9c0c328552af941dce9964ce2968ba4a9552f1a38fc8629272bba1c43d3e3', 'source_commit': 'c1fa0e8ea1a91b11023bdda804597d8193f3e6cd'}
(HERE/'manifest.json').write_text(json.dumps(c,indent=2,sort_keys=True)+'\n')
msha=sha(HERE/'manifest.json')
yml='''name: P196 Serotine75 original pairSum gate
'on':
  push:
    branches: [research/serotine75-k1-pairsum-verify-20261224]
    paths:
      - .github/workflows/serotine75-k1-pairsum.yml
      - research/checkpoints/serotine75-k1-pairsum-20261224/gate/**
permissions:
  contents: read
  actions: read
concurrency:
  group: p196-r75-pairsum-isolated
  cancel-in-progress: false
jobs:
  exact-three-targets:
    if: github.run_attempt == 1
    runs-on: ubuntu-24.04
    timeout-minutes: 25
    env:
      P196_R75_PACKET: research/checkpoints/serotine75-k1-pairsum-20261224/gate
    steps:
      - name: Read only the immutable proof packet
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          ref: ${{ github.sha }}
          fetch-depth: 1
          persist-credentials: false
          sparse-checkout: research/checkpoints/serotine75-k1-pairsum-20261224/gate
          sparse-checkout-cone-mode: true
      - name: Verify frozen source and controller identities
        id: controls
        shell: bash
        run: |
          set -euo pipefail
          python3 - <<'PYCONTROLS'
          from pathlib import Path
          import hashlib, json, os
          p=Path(os.environ['P196_R75_PACKET'])
          h=hashlib.sha256((p/'manifest.json').read_bytes()).hexdigest()
          if h != 'MANIFEST_SHA': raise SystemExit('Manifest hash mismatch')
          c=json.loads((p/'manifest.json').read_text())
          for name,want in c['controls'].items():
              if hashlib.sha256((p/name).read_bytes()).hexdigest()!=want:
                  raise SystemExit('Controller hash mismatch: '+name)
          print('PINNED_CONTROLS_EXACT;NO_NATIVE_PROCESS_STARTED')
          PYCONTROLS
      - name: Actual strict compile, same-object replay and imported axiom audit
        id: gate
        shell: bash
        env:
          GITHUB_TOKEN: ${{ github.token }}
        run: |
          set -euo pipefail
          python3 "$P196_R75_PACKET/gate.py" --execute \\
            --manifest-sha256 MANIFEST_SHA \\
            --allocation "github-actions:${GITHUB_RUN_ID}:${GITHUB_RUN_ATTEMPT}"
      - name: Preserve actual workflow outcomes
        if: always()
        shell: bash
        env:
          CONTROLS_OUTCOME: ${{ steps.controls.outcome }}
          GATE_OUTCOME: ${{ steps.gate.outcome }}
        run: |
          python3 - <<'PYOUTCOMES'
          from pathlib import Path
          import json, os, shutil
          out=Path(os.environ['RUNNER_TEMP'])/('p196-r75-'+os.environ['GITHUB_RUN_ID'])/'evidence'
          out.mkdir(parents=True,exist_ok=True)
          (out/'workflow-outcomes.json').write_text(json.dumps({
              'carrier_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],
              'controls':os.environ['CONTROLS_OUTCOME'],'gate':os.environ['GATE_OUTCOME'],
              'acceptance_requires':'PASSED_ALL_TARGETS_AND_IMPORTED_AXIOMS plus actual stage receipts',
              'canonical_integration':False},indent=2)+'\\n')
          workflow=Path('.github/workflows/serotine75-k1-pairsum.yml')
          if workflow.is_file():shutil.copyfile(workflow,out/'workflow.yml.txt')
          PYOUTCOMES
      - name: Retain exact sources, produced objects and original raw diagnostics
        if: always()
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02
        with:
          name: p196-r75-pairsum-${{ github.run_id }}-${{ github.run_attempt }}
          path: ${{ runner.temp }}/p196-r75-${{ github.run_id }}/evidence
          if-no-files-found: error
          compression-level: 6
          retention-days: 90
'''.replace('MANIFEST_SHA',msha)
(HERE/'workflow.yml.txt').write_text(yml)
print(json.dumps({'status':'FROZEN_NOT_EXECUTED','target_count':3,'endpoint_count':22,
 'manifest_sha256':msha,'workflow_sha256':sha(HERE/'workflow.yml.txt'),
 'sources':[{k:t[k] for k in ['module','sha256','bytes']} for t in targets]},indent=2))
