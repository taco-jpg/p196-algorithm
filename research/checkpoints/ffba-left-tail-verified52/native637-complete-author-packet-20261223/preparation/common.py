"""Author-side text/data helpers. Never imports or runs a subject executable."""
from pathlib import Path
import ast, copy, difflib, hashlib, json, re

R = Path('/workspace/scratch/ffba608bf883/ffba_recovery91')
O = R / 'native637'
B = R / 'native636'
I = R / 'native636_original_intake'
P = R / 'ten_exclusion_next_native_plan'
Q = R / 'ten_exclusion_next_native_plan_cap_peer'
BASE = 'ddb56ad63905c00da5e9a1c4b7a6c75606862b99'
TREE = 'dc0f3473ef11c9959baa169432045bcf242effb9'
PREFIX = 'research/checkpoints/ffba-left-tail-verified52/'
CP = 'native637-whole-ten-exclusion-runtime-controls-20261223'
PP = 'original636-selected318-byte-provider-20261223'
AP = 'original614-one-pair-byte-provider-20261223'
BRANCH = 'ci/ffba-whole-ten-exclusion637-20261223'
WORKFLOW = '.github/workflows/ffba-whole-ten-exclusion-native637.yml'
CORE_SHA = '4a344ff9f4a2de1f499fda053e43ba25cade051131d3bab3492ecee72c7685f0'
ARTIFACT_ID = 17948323791
ARTIFACT_BYTES = 1030339069
ARTIFACT_SHA = 'aeef9f66eaeb85811b267fd88660df6a9f0896fd676953807ed10c7dbe7eb864'
ORIGINAL_HEAD = '9442ed9b121e1ca874be0883c2f0a35d6359d7fc'
ORIGINAL_RUN = 52043100876
ORIGINAL_JOB = 160916229485
MAIN_ROOT = 'p196_native636_five_exclusion_remaining/lean'
RUNTIME_SUFFIX = 'p196_native636_original635_copy317/runtime/P196_Completion36_Runtime_51818078399.zip'
RUNTIME_BYTES = 560416578
PAIR_BYTES = 231647079
UNION_BYTES = 232051416
TOTAL_BYTES = PAIR_BYTES + RUNTIME_BYTES
checks = []

def pin(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def read(p):
    return Path(p).read_bytes()

def load(p):
    return json.loads(read(p))

def emit(rel, raw):
    if isinstance(raw, str): raw = raw.encode()
    p = O / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    if p.exists():
        assert p.read_bytes() == raw, 'Different existing current author file: ' + rel
    else:
        p.write_bytes(raw)
    assert p.read_bytes() == raw
    return pin(raw)

def put(rel, obj):
    return emit(rel, json.dumps(obj, indent=2, ensure_ascii=False) + '\n')

def cp(src, dst):
    return emit(dst, read(src))

def ck(name, value):
    checks.append({'id': name, 'pass': bool(value)})
    assert value, name

def edits(before, after):
    a, b = before.splitlines(keepends=True), after.splitlines(keepends=True)
    ops = []
    for tag, i, j, k, l in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
        if tag != 'equal':
            ops.append({'old_start': i, 'new_start': k, 'before': ''.join(a[i:j]), 'after': ''.join(b[k:l])})
    f, v = a[:], b[:]
    for x in reversed(ops):
        f[x['old_start']:x['old_start'] + len(x['before'].splitlines(keepends=True))] = x['after'].splitlines(keepends=True)
        v[x['new_start']:x['new_start'] + len(x['after'].splitlines(keepends=True))] = x['before'].splitlines(keepends=True)
    assert ''.join(f) == after and ''.join(v) == before
    return {'baseline': pin(before.encode()), 'current': pin(after.encode()), 'changes': ops,
            'whole_forward_exact': True, 'whole_inverse_exact': True, 'subject_execution': False}

def replace_exact(text, old, new, count=1):
    assert text.count(old) == count, ('Replacement count', old, text.count(old), count)
    return text.replace(old, new)

def simultaneous(text, replacements):
    pattern = '|'.join(re.escape(k) for k in sorted(replacements, key=len, reverse=True))
    return re.sub(pattern, lambda m: replacements[m.group()], text)
