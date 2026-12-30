from pathlib import Path
import hashlib, json

BASE = Path(__file__).resolve().parent
def pin(b):
    return {'blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}
def text(x): return json.dumps(x, ensure_ascii=False, indent=2) + '\n'
def save(name, x):
    data = text(x).encode(); (BASE / name).write_bytes(data); return pin(data)
configuration = json.loads((BASE / 'configuration.json').read_text())
outputs = {n: pin((BASE / 'attempt001' / n).read_bytes()) for n in ['audit.json', 'bindings.json', 'review.json']}
helper = {'schema': 'p196.orbit.forward-diagnostics.standalone-review-helper.v1',
          'language': 'python3', 'source': (BASE / 'verify.py').read_text(),
          'entrypoint': 'review(complete_raw_text_dictionary, configuration)',
          'configuration': configuration, 'expected_whole_outputs': outputs,
          'returned_objects': ['complete audit', 'complete bindings with original source/plan/gate/closure/parents and proof/history/scope objects', 'complete review'],
          'no_native_codec_or_lookup_execution': True}
save('helpers.json', helper)
namespace = {}
exec(helper['source'], namespace)
paths = json.loads((BASE / 'input-map.json').read_text())
raw = {role: Path(path).read_text() for role, path in paths.items()}
checks = []
for role, expected in configuration['inputs'].items():
    checks.append({'role': role, 'kind': 'complete_input', 'pass': pin(raw[role].encode()) == expected})
regenerated = namespace['review'](raw, helper['configuration'])
for role, body in regenerated.items():
    checks.append({'role': role, 'kind': 'whole_output_bytes', 'pass': body.encode() == (BASE / 'attempt001' / role).read_bytes() and pin(body.encode()) == outputs[role]})
assert all(c['pass'] for c in checks), [c for c in checks if not c['pass']]
receipt = {'schema': 'p196.orbit.forward-diagnostics.standalone-reproduction.v1',
           'status': 'PASS', 'helper': pin((BASE / 'helpers.json').read_bytes()),
           'complete_inputs': len(raw), 'whole_outputs': len(regenerated), 'returned_full_objects': 3,
           'checks': checks, 'passed': len(checks), 'failed': 0,
           'output_pins': outputs, 'native_invocations': 0, 'codec_invocations': 0, 'lookup_evaluations': 0}
save('reproduction.json', receipt)
roles = {n: str(BASE / n) for n in ['verify.py', 'configuration.json', 'input-map.json', 'helpers.json', 'reproduction.json', 'direct-execution.json', 'physical-read.json', 'reviewer-history.json', 'proof-dispositions.json', 'seal.py']}
roles.update({n: str(BASE / 'attempt001' / n) for n in outputs})
roles['executed-closure.json'] = paths['executed-closure']
plan = {'schema': 'p196.orbit.forward-diagnostics.peer-publication-plan.v1',
        'roles': {k: {'path': v, 'pin': pin(Path(v).read_bytes())} for k, v in roles.items()},
        'status': 'COMPLETE_LOCAL_PEER320_REPRODUCTION31_PUBLICATION_PENDING'}
save('publication-plan.json', plan)
print(text({'status': receipt['status'], 'inputs': len(raw), 'whole_outputs': len(regenerated), 'checks': len(checks), 'artifacts': len(roles), 'review': outputs['review.json']}))
