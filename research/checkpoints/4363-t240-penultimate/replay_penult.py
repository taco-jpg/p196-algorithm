#!/usr/bin/env python3
"""Replay exact compiled research modules, with source/object identity checks.

Compilation logs and exit receipts are separate inputs. This script never
changes the verifier, the source modules, their dependencies, or a solver.
"""
from pathlib import Path
import hashlib, json, os, resource, subprocess, time

ROOT = Path(__file__).resolve().parent
BASE = Path('/workspace/scratch/4363bdac4ce9/t240-tail')
BIN = Path('/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin')
CHECKER = Path('/workspace/scratch/3bf3583add39/p196_runtime/installed/bin/lean4checker')
EXPECTED = {
    'T240Spec.lean': '8887fc97c019bd6fcbe68ca5e8c27487746b3aff6dab4bb31246bacf83e040dd',
    'T240Spec.olean': '0fb0181954c39ded783517cf785e74d420fbd91b07959d37b7bb17b2d8a8a2e0',
    'Tail.lean': '756eb1c400aff8474caf747589bfe04a1db02c2eff790145932692afebf59499',
    'Tail.olean': 'dbdcf83b7ffd30ee004db68b862229f56657e41f058416682a9b99a36257b79c',
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))

for name, digest in EXPECTED.items():
    assert sha(BASE/name) == digest, name
assert sha(CHECKER) == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=str(BASE)+':'+str(ROOT))
env['PATH'] = str(BIN)+':'+env.get('PATH','')
receipts = []
for module, build_log in [('Penult','penult-build.log'),('PenultGraph','penult-graph-build.log')]:
    source, obj = ROOT/(module+'.lean'), ROOT/(module+'.olean')
    before = {source.name:sha(source), obj.name:sha(obj)}
    log = (ROOT/build_log).read_text()
    assert 'error:' not in log and 'sorryAx' not in log
    assert 'depends on axioms' in log
    out = ROOT/(module.lower()+'-replay.log')
    started = time.monotonic()
    with out.open('w') as f:
        result = subprocess.run([str(CHECKER),module],cwd=ROOT,env=env,
                                stdout=f,stderr=subprocess.STDOUT,
                                preexec_fn=limits,timeout=1500)
    elapsed = time.monotonic()-started
    after = {source.name:sha(source), obj.name:sha(obj)}
    assert before == after
    row = {'module':module,'replay_exit_code':result.returncode,'replay_seconds':elapsed,
           'files':before,'build_log_sha256':sha(ROOT/build_log),
           'replay_log_sha256':sha(out),'axiom_audit':log.splitlines()}
    receipts.append(row)
    (ROOT/'replay-progress.json').write_text(json.dumps(receipts,indent=2)+'\n')
    print(json.dumps(row),flush=True)
    assert result.returncode == 0
for name, digest in EXPECTED.items():
    assert sha(BASE/name) == digest, name
report = {'status':'COMPILED_AND_OFFICIAL_KERNEL_REPLAYED',
          'toolchain':'leanprover/lean4:v4.19.0','modules':receipts,
          'verified_dependencies':EXPECTED,'checker_sha256':sha(CHECKER),
          'script_sha256':sha(Path(__file__)),
          'scope':'Targeted pinned research modules; no full-repository gate, solver result, or P196 decision.'}
(ROOT/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
print('ALL TARGETED REPLAYS PASSED',flush=True)
