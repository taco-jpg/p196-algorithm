#!/usr/bin/env python3
"""Stage existing accepted source bytes without Lean or checker execution."""
from pathlib import Path
import hashlib, importlib.util, json, shutil
ROOT = Path('/workspace/scratch/76779bbf1a69/prior11-research')
OUT = ROOT/'padded-cache-export'
PACKET = OUT/'packet/research/ci/serotine5_rank_certificate/padded_cache_export'
REPORT = ROOT/'runs/51672522868/intake/original/proof/evidence/8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d.json'
REPORT_SHA = '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
POLICY = ROOT/'next-gate/lean_source.py'
POLICY_SHA = '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
def sha(b): return hashlib.sha256(b).hexdigest()
raw = REPORT.read_bytes()
assert sha(raw) == REPORT_SHA
report = json.loads(raw)
assert report['status'] == 'passed'
assert report['source_commit'] == '92af573a93dc23479019fd189ca711318fb086a1'
assert sha(POLICY.read_bytes()) == POLICY_SHA
spec = importlib.util.spec_from_file_location('frozen_lean_source', POLICY)
policy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(policy)
available = {}
for folder in (ROOT/'variable-gap/inspected-sources/lean', ROOT/'canonical-copy-row/inspected-sources/lean', PACKET/'sources'):
    if folder.exists():
        for p in folder.rglob('*.lean.txt'):
            name = p.relative_to(folder).as_posix()[:-9].replace('/', '.')
            available[name] = p
available['P196.Foundations.LychrelDigitSums'] = ROOT/'new/dependencies/LychrelDigitSums.lean.txt'
modules, order, missing, visiting = {}, [], set(), set()
def visit(name):
    if name in modules or name in missing: return
    assert name not in visiting, ('Import cycle', name)
    assert name in report['source_modules_sha256'], ('Unrecorded source', name)
    assert name in report['phases']['kernel_replay']['accepted_module_keys'], ('No accepted key', name)
    if name not in available:
        missing.add(name)
        return
    visiting.add(name)
    p = available[name]
    data = p.read_bytes()
    assert sha(data) == report['source_modules_sha256'][name], ('Source mismatch', name)
    imports = policy.imports(data.decode('utf-8'))
    for dep in imports:
        if dep.startswith('P196.'): visit(dep)
    dest = PACKET/'sources'/Path(*name.split('.')).with_suffix('.lean.txt')
    dest.parent.mkdir(parents=True, exist_ok=True)
    if p.resolve() != dest.resolve(): shutil.copyfile(p, dest)
    modules[name] = {'source_path':dest.relative_to(PACKET).as_posix(), 'source_bytes':len(data), 'source_sha256':sha(data), 'imports':imports, 'accepted_key':report['phases']['kernel_replay']['accepted_module_keys'][name]}
    order.append(name)
    visiting.remove(name)
visit('P196.PaperX07Rigidity.Padded')
PACKET.mkdir(parents=True, exist_ok=True)
shutil.copyfile(POLICY, PACKET/'lean_source.py')
evidence = PACKET/'evidence'
evidence.mkdir(exist_ok=True)
shutil.copyfile(REPORT, evidence/'original_92af_verification.json')
record = {'schema':'p196-copy-only-source-closure-v1','status':'SOURCE_CLOSURE_COMPLETE' if not missing else 'SOURCE_CLOSURE_INCOMPLETE','source_commit':report['source_commit'],'report_sha256':REPORT_SHA,'modules':modules,'import_order':order,'missing_modules':sorted(missing),'proof_calls':0,'object_transports_received':0}
(OUT/'source_closure_progress.json').write_text(json.dumps(record, indent=2, sort_keys=True)+'\n')
print(json.dumps({'status':record['status'],'module_count':len(modules),'missing_modules':sorted(missing)}))
