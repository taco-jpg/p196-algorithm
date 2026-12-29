from pathlib import Path
import hashlib
import json

ROOT = Path('/workspace/scratch/p196-direct386-N1122-recorded-stop-R1-peer-v116')
AUTHOR = Path('/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115')
PRIOR = Path('/workspace/scratch/p196-direct386-N1122-control-independent-v115')

def identity(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

items = {
    'parent_controller': (AUTHOR / 'CONTROLLER.py', 'a6cff19565e72500464930662f66ba4e60979528'),
    'controller': (AUTHOR / 'CONTROLLER.R1.py', '0f10c36ce5dc19682f7197d4b94a76bcd667f9de'),
    'parent_plan': (AUTHOR / 'PLAN.json', 'aea1cead239189b4a72edcd69cb10c744faaaa99'),
    'plan': (AUTHOR / 'PLAN.R1.json', 'fcd3231c73b69d5deec6f42276483b7aa9e8e164'),
    'delta': (AUTHOR / 'recorded-stop-r1/EXACT_DELTA.json', 'b344643ec341111b5924b689a5848392af76ed35'),
    'prior_report': (PRIOR / 'REPORT.json', '852ef0ce2ccb62f198142af8ea8427dbbf20eddc'),
    'prior_finding': (PRIOR / 'FINDINGS.json', '1fb3e47f71b5e678f90ca9915e269d3564381162'),
    'prior_binding': (PRIOR / 'BINDING.json', '2068af79aa71aa8676aa3dd0d28703067df4d76e'),
    'disposition': (AUTHOR / 'history/MANAGER365_DISPOSITION.json', '7350bb6246bfd20229de056b1c0cddb36e97859c'),
}
bodies = {}
for name, (path, expected) in items.items():
    data = path.read_bytes()
    pin = identity(data)
    assert pin['git_blob'] == expected, (name, pin)
    bodies[name] = {'path': str(path), **pin, 'text': data.decode('utf-8')}

payload = {
    'schema': 'direct386-N1122-R1-focused-control-input-v1',
    'scope': 'Independent review of the exact recorded-stop correction only. No controller/preflight/native execution.',
    'reviewer': 386,
    'author': 388,
    'adjacent_authorship': 'Reviewer authored the historical MLow donor and original N1122 HOLD review, not this N supervisor or R1 repair.',
    'claim_notice': {'taskId': 'p196-root370-386-N1122-isolated-control-review', 'holder': 370,
                     'fence': 1, 'updatedAt': 1798512481624, 'expiresAt': 1798513381624,
                     'authority': 'Parent-supplied review notice; not an execution allocation.'},
    'prior_scope': {'HOLD46_complete': '81bcf7314b9553296179c670b2fb18a65bd6ef7b',
                    'author105_complete': '3ad465ad994ca84cab9bb974873cdaae75f66d0f',
                    'prior_comparisons_reexecuted': 0},
    'author_R1_receipt_at_freeze': 'Pending; may be bound externally without altering this input.',
    'bodies': bodies,
    'prohibited_actions': ['whole-controller import or run', 'preflight execution', 'real signals or subprocesses',
                           'native/compiler/checker invocation', 'old 46/105 comparison replay'],
}
ROOT.mkdir(parents=True, exist_ok=True)
target = ROOT / 'INPUT.json'
data = (json.dumps(payload, ensure_ascii=False, indent=2) + '\n').encode()
with target.open('xb') as f:
    f.write(data)
(ROOT / 'INPUT_PIN.json').write_text(json.dumps(identity(data), indent=2) + '\n')
print(json.dumps({'path': str(target), **identity(data)}))
