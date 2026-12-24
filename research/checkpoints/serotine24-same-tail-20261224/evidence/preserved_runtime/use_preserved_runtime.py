import hashlib,importlib.util,json
from pathlib import Path
ROOT=Path('/workspace/scratch/ee28969dc423');HERE=Path(__file__).resolve().parent
LEAN=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean')
CHECKER=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(LEAN)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
p=ROOT/'evidence/final_gate/prepared.json';old=json.loads(p.read_text())
assert old['toolchain']['lean_sha256']==sha(LEAN) and old['toolchain']['checker_sha256']==sha(CHECKER)
if not (HERE/'original_prepared.json').exists():(HERE/'original_prepared.json').write_bytes(p.read_bytes())
spec=importlib.util.spec_from_file_location('r24_gate',ROOT/'evidence/final_gate/gate.py')
gate=importlib.util.module_from_spec(spec);spec.loader.exec_module(gate)
gate.LEAN=LEAN;gate.CHECKER=CHECKER;gate.OUT=HERE/'final_gate'
gate.main()
