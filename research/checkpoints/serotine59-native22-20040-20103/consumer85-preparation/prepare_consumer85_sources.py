#!/usr/bin/env python3
"""Preserve three exact consumer sources and a pending Remaining27 prerequisite."""
from pathlib import Path
import ast
import hashlib
import json
import re
BASE = Path(__file__).resolve().parents[1]
OUT = BASE / 'consumer85_ci'
PREFIX = 'P196.FoldedDFAMonitor.Native22Refutation.'
NS = 'Agent104.DFASafety.Native22Refutation.'
TARGETS = [
 ('SavedRup20040_20103OriginalBindingsRemaining27','drafts/SavedRup20040_20103OriginalBindingsRemaining27.lean.txt','abd8007c0580b4a768d9af0999f6f2ab96d113d8516149567a78214bc6e93873',47986,81),
 ('SavedRup20040_20103OriginalBlock64','drafts/SavedRup20040_20103OriginalBlock64.lean.txt','a74c9551cf1c6fcfe45a9b2030a59f3ba5f35d39bcde4ce6150364fef4607cc9',9247,2),
 ('SavedRup20040_20103OriginalCore64','drafts/core64_v2/SavedRup20040_20103OriginalCore64.lean.txt','3eb9b34bf785d876796213e83536a230c00293de654488e9ddabaf86cb101b1f',23865,2)]

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, 'Frozen output differs: ' + str(path)
    else:
        path.write_bytes(raw)

def declarations_and_prints(text):
    stack, declared, printed = [], [], []
    for line in text.splitlines():
        opening = re.fullmatch(r'namespace ([A-Za-z0-9_.]+)', line)
        closing = re.fullmatch(r'end ([A-Za-z0-9_.]+)', line)
        theorem = re.match(r'theorem ([A-Za-z0-9_]+)\b', line)
        command = re.fullmatch(r'#print axioms ([A-Za-z0-9_.]+)', line)
        if opening:
            stack.append(opening.group(1))
        elif closing:
            assert stack and stack.pop() == closing.group(1)
        elif theorem:
            assert stack
            declared.append('.'.join(stack + [theorem.group(1)]))
        elif command:
            name = command.group(1)
            if '.' not in name:
                assert stack
                name = '.'.join(stack + [name])
            printed.append(name)
    assert not stack
    return declared, printed

def main():
    profiles = []
    for number, (name, path, pin, size, count) in enumerate(TARGETS):
        raw = (BASE / path).read_bytes()
        assert len(raw) == size and sha(raw) == pin
        declared, printed = declarations_and_prints(raw.decode())
        assert declared == printed and len(declared) == len(set(declared)) == count
        assert all(n.startswith(NS + name + '.') for n in declared)
        rel = 'sources/' + (PREFIX + name).replace('.', '/') + '.lean.txt'
        write(OUT / rel, raw)
        profiles.append({'order': number, 'module': PREFIX + name, 'namespace': NS + name,
            'source': {'path': rel, 'bytes': size, 'sha256': pin}, 'endpoint_count': count,
            'endpoints': declared, 'endpoint_sequence_sha256': sha(json.dumps(declared,separators=(',',':')).encode()),
            'required_prior_consumer_modules': [p['module'] for p in profiles],
            'expected_import_file_count': 114 + 2 * number,
            'source_declarations_equal_prints': True})
    assert sum(p['endpoint_count'] for p in profiles) == 85
    manifest = {'schema': 'p196-r59-consumer85-source-profiles-v1',
        'status': 'SOURCE_ONLY_REQUIRES_ACTUAL_REMAINING27_ACCEPTANCE',
        'targets': profiles, 'new_modules': 3, 'public_endpoints': 85,
        'required_accepted_foundation_modules': 45, 'required_accepted_foundation_files': 114,
        'native_runs': 0, 'ref_mutations': 0, 'publications': 0}
    write(OUT / 'profiles.json', (json.dumps(manifest,indent=2)+'\n').encode())
    prior = json.loads((BASE / 'remaining27_accepted_ci/intake.json').read_bytes())
    gate = BASE / 'remaining27_accepted_ci/programs/run_remaining27_ci.py'
    protocol = next(ast.literal_eval(n.value) for n in ast.parse(gate.read_text()).body
        if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='PROTOCOL' for t in n.targets))
    required = {'schema': 'p196-r59-remaining27-accepted-prerequisite-v1',
        'status': 'UNRESOLVED_REQUIRED_ACTUAL_ACCEPTED_ARTIFACT',
        'repository': 'taco-jpg/p196-algorithm', 'module': prior['module'],
        'source_sha256': prior['source']['sha256'], 'source_bytes': prior['source']['bytes'],
        'protocol': protocol, 'endpoint_count': 81, 'endpoint_sequence_sha256': prior['endpoint_sequence_sha256'],
        'gate_script_sha256': sha(gate.read_bytes()),
        'input_controller_sha256': sha((gate.parent/'remaining27_inputs.py').read_bytes()),
        'intake_sha256': sha((BASE/'remaining27_accepted_ci/intake.json').read_bytes()),
        'workflow_run_id': None, 'workflow_head_sha': None, 'artifact_id': None,
        'artifact_name': None, 'artifact_zip_bytes': None, 'artifact_zip_sha256': None,
        'receipt_member': 'gate/receipt.json', 'receipt_sha256': None,
        'source_member': 'gate/lean_env/'+prior['module'].replace('.','/')+'.lean',
        'object_member': 'gate/lean_env/'+prior['module'].replace('.','/')+'.olean',
        'object_sha256': None, 'object_bytes': None,
        'constraint': 'All three consumer gates remain blocked until an actual accepted Remaining27 artifact and same-object receipt are bound. A candidate packet or successful donor gate is insufficient.'}
    write(OUT/'Remaining27_REQUIRED.json',(json.dumps(required,indent=2)+'\n').encode())
    print(json.dumps({'profiles_sha256':sha((OUT/'profiles.json').read_bytes()),
        'pending_binding_sha256':sha((OUT/'Remaining27_REQUIRED.json').read_bytes()),
        'source_hashes':[p['source']['sha256'] for p in profiles],'public_endpoints':85,'native_runs':0},indent=2))

if __name__=='__main__':
    main()
