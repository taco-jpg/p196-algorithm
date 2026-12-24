from pathlib import Path
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


attempts = sys.argv[1:]
if len(attempts) != 3:
    raise SystemExit('Pass the successful compile, replay, and audit attempt numbers.')
paths = [
    Path(f'verification/incomingfour-{stage}-{attempt}.json')
    for stage, attempt in zip(['compile', 'replay', 'endpoint-audit'], attempts)
]
source = Path('P196/Direct196Nongrowth/IncomingFourControl.lean')
obj = source.with_suffix('.olean')
source_hash, object_hash = digest(source), digest(obj)
evidence = []
for path in paths:
    receipt = json.loads((ROOT / path).read_text())
    assert receipt['exit_code'] == 0
    assert receipt['source_sha256'] == source_hash
    assert receipt['source_after_sha256'] == source_hash
    assert receipt['object_sha256'] == object_hash
    assert digest(Path(receipt['log'])) == receipt['log_sha256']
    if path != paths[0]:
        assert receipt['object_before_sha256'] == object_hash
    evidence.append({'path': str(path), 'sha256': digest(path), 'exit_code': 0})
audit = json.loads((ROOT / paths[2]).read_text())
audit_log = (ROOT / audit['log']).read_text()
observed = {}
for name, content in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit_log):
    observed[name] = [item.strip() for item in content.split(',') if item.strip()]
for name in re.findall(r"'([^']+)' does not depend on any axioms", audit_log):
    observed[name] = []
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert set(observed) == set(audit['endpoints'])
assert all(set(axioms) <= allowed for axioms in observed.values())
foundation_manifest = Path('verification/checked-five-module-manifest.json')
foundation = json.loads((ROOT / foundation_manifest).read_text())['foundation_acceptance']
foundation_source = Path('../../../lean/P196/Foundations/LychrelDigitSums.lean')
foundation_object = Path('P196/Foundations/LychrelDigitSums.olean')
assert digest(foundation_source) == foundation['source_sha256']
assert digest(foundation_object) == foundation['object_sha256']
failed = []
for path in sorted((ROOT / 'verification').glob('incomingfour-*.json')):
    receipt = json.loads(path.read_text())
    if 'exit_code' in receipt and receipt['exit_code'] != 0:
        rel = path.relative_to(ROOT)
        failed.append({'path': str(rel), 'sha256': digest(rel), 'exit_code': receipt['exit_code']})
manifest = {
    'module': 'P196.Direct196Nongrowth.IncomingFourControl',
    'source': str(source),
    'source_sha256': source_hash,
    'object_sha256': object_hash,
    'object_bytes': (ROOT / obj).stat().st_size,
    'status': 'COMPILED_OFFICIAL_SAME_OBJECT_KERNEL_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_PASSED',
    'scope': 'Concrete different-seed first-hit5 reverse-and-add controls. The wide trace has actual carry clock10000, canonical widths34,35,35,35,35,35, matches actual196 modulo99 at112..117, and satisfies both coarse196 width bounds there. No actual196 membership or P196 verdict.',
    'evidence': evidence,
    'endpoint_axioms': observed,
    'direct_dependency': {
        'module': 'P196.Foundations.LychrelDigitSums',
        'source_sha256': foundation['source_sha256'],
        'object_sha256': foundation['object_sha256'],
        'accepted_key': foundation['original_full92af_accepted_key'],
        'acceptance_manifest': str(foundation_manifest),
        'acceptance_manifest_sha256': digest(foundation_manifest),
        'historical_source_commit': foundation['original_full92af_source_commit'],
        'scope': 'Reuse of exact accepted dependency; no fresh dependency replay claimed.',
    },
    'toolchain': json.loads((ROOT / 'verification/overflowentry-verification.json').read_text())['toolchain'],
    'retained_failed_attempts': failed,
}
path = Path('verification/incomingfour-verification.json')
(ROOT / path).write_text(json.dumps(manifest, indent=2) + '\n')
for p in [source, Path('verification/incomingfour-endpoint-audit.lean')]:
    (ROOT / p.with_suffix('.lean.txt')).write_bytes((ROOT / p).read_bytes())
print(json.dumps({'manifest': str(path), 'sha256': digest(path), 'source_sha256': source_hash, 'object_sha256': object_hash, 'endpoints': observed}, indent=2))
