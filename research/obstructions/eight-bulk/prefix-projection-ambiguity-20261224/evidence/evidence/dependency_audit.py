#!/usr/bin/env python3
"""Read-only identity audit of the accepted import closure used by Serotine24.

This audits original source/object identities and stored acceptance evidence.
It does not compile or replay any mathematical module.
"""
import hashlib
import json
import re
from pathlib import Path

BASE = Path('/workspace/scratch/e8e69f9d0f3e/recovery/native154_exact_intake_control')
OUT = Path('/workspace/scratch/ee28969dc423/evidence/dependencies.json')
TARGETS = ['P196.NeutralNineCap.EightBulkPrefixLift',
           'P196.NeutralNineCap.EightBulkFiniteCertificate']

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text())

modules = load(BASE / 'modules.json')
intake = load(BASE / 'intake_receipt.json')
plan = load(BASE / 'source_pins.json')
master_path = BASE / 'proof_basis/execution.json'
master = load(master_path)
errors = []

def check(condition, message):
    if not condition:
        errors.append(message)

check(digest(BASE / 'modules.json') == intake['modules_sha256'], 'input registry hash')
check(digest(BASE / 'source_pins.json') == intake['source_plan_sha256'], 'input source plan hash')
check(digest(master_path) == intake['artifact']['execution_sha256'], 'original master hash')
check(digest(BASE / 'parent_intake/intake_receipt.json') == intake['parent_intake_receipt_sha256'],
      'parent intake hash')

pending = TARGETS[:]
seen = set()
external = set()
pairs = []
while pending:
    name = pending.pop()
    if name in seen:
        continue
    if name not in modules:
        external.add(name)
        continue
    seen.add(name)
    entry = modules[name]
    source = BASE / 'payload' / entry['source']
    obj = BASE / 'payload' / entry['object']
    source_hash, object_hash = digest(source), digest(obj)
    imports = re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)', source.read_text(), re.M)
    check(source_hash == entry['source_sha256'], name + ': source hash')
    check(object_hash == entry['object_sha256'], name + ': object hash')
    check(imports == entry['imports'], name + ': source imports')
    pending.extend(imports)
    prov = entry['provenance']
    acceptance = {'kind': prov['kind']}
    if name in master['verified_import_bindings']:
        binding = master['verified_import_bindings'][name]
        check(binding['source_sha256'] == source_hash, name + ': accepted input source')
        check(binding['object_sha256'] == object_hash, name + ': accepted input object')
        acceptance.update({'record': str(master_path), 'record_sha256': digest(master_path),
                           'field': 'verified_import_bindings.' + name,
                           'historical_execution_sha256': prov.get('execution_sha256'),
                           'historical_receipt_sha256': prov.get('receipt_sha256')})
    else:
        record = master['targets'].get(name)
        check(record is not None, name + ': individual target evidence')
        if record is not None:
            check(record['status'] == 'passed', name + ': target status')
            check(record['source_sha256'] == source_hash, name + ': passed target source')
            check(record['object_sha256'] == object_hash, name + ': passed target object')
            for stage in ['build', 'replay', 'endpoint_audit']:
                check(record[stage]['exit_code'] == 0 and not record[stage]['wall_timeout'],
                      name + ': ' + stage)
            check(record['strict_object_and_replayed_object_identical'], name + ': same-object replay')
            receipt_hash = prov['target_receipt_sha256']
            matching = [f for f in (BASE / 'proof_basis').glob('target-*.json') if digest(f) == receipt_hash]
            check(len(matching) == 1, name + ': exact raw target receipt')
            acceptance.update({'record': str(matching[0]) if matching else None,
                               'record_sha256': receipt_hash,
                               'source_commit': prov['source_commit'],
                               'build_exit': record['build']['exit_code'],
                               'replay_exit': record['replay']['exit_code'],
                               'audit_exit': record['endpoint_audit']['exit_code'],
                               'axioms': record['axioms']})
            for stage in ['build', 'replay', 'endpoint_audit']:
                logfile = BASE / 'proof_basis' / Path(record[stage]['log']).name
                check(digest(logfile) == record[stage]['log_sha256'], name + ': raw ' + stage + ' log')
    pairs.append({'module': name, 'source': str(source), 'object': str(obj),
                  'source_sha256': source_hash, 'object_sha256': object_hash,
                  'imports': imports, 'acceptance': acceptance})

check(external == {'Std', 'Lean.PrivateName'}, 'unexpected external imports')
result = {
    'schema': 'p196-serotine24-accepted-dependency-identity-audit-v1',
    'status': 'PASS' if not errors else 'FAIL',
    'scope': 'Fresh source/object/import identity check against exact restored registry and historical accepted-input/target evidence; no new compilation or replay.',
    'targets': TARGETS,
    'repository_pair_count': len(pairs),
    'external_toolchain_modules': sorted(external),
    'errors': errors,
    'compiler_invocations': 0,
    'checker_invocations': 0,
    'registry': {'path': str(BASE/'modules.json'), 'sha256': digest(BASE/'modules.json')},
    'intake_receipt': {'path': str(BASE/'intake_receipt.json'), 'sha256': digest(BASE/'intake_receipt.json')},
    'source_plan': {'path': str(BASE/'source_pins.json'), 'sha256': digest(BASE/'source_pins.json')},
    'acceptance_artifacts': {
        'prefix_lift': plan['accepted_artifact'],
        'finite_certificate': intake['artifact'],
    },
    'qualification': 'The whole d788998e batch later failed on another target. Only individually passed targets and exact accepted input pairs are reused. The original PrefixLift raw target receipt is referenced by its pinned historical artifact/hash; this audit does not claim to have re-extracted that older artifact.',
    'official_new_target_invocation_pattern': {
        'compile': ['/tmp/lean419-r11/bin/lean','-j1','-DwarningAsError=true','-o','<new-object-path>','<new-source-path>'],
        'replay': ['/tmp/lean419-r11/lean4checker/.lake/build/bin/lean4checker','<new-module-name>'],
        'audit': ['/tmp/lean419-r11/bin/lean','-j1','-DwarningAsError=true','<import-and-print-axioms-file>'],
        'environment': {'LEAN_PATH': '<new-object-root>:'+str(BASE/'payload/lib'), 'LEAN_NUM_THREADS':'1'},
        'cwd': '<new-source-root>',
        'cpu_limit_seconds':1200,'address_space_limit_bytes':8589934592,
        'object_identity': 'Hash object before and after the official replay; both must agree.'
    },
    'pairs': sorted(pairs, key=lambda x:x['module'])
}
OUT.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'pairs':len(pairs),'errors':errors,
                  'manifest':str(OUT),'manifest_sha256':digest(OUT),'bytes':OUT.stat().st_size}))
raise SystemExit(bool(errors))
