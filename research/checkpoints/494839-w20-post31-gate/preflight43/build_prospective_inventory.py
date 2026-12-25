from pathlib import Path
import hashlib, importlib.util, json

P = Path(__file__).resolve().parent
SOURCE = P / 'source'
CFG = Path('/tmp/p196_fixed31_retry26/INPUTS.json')
PARSER = Path('/tmp/p196_fixed31_retry24/fixture-source/tools/lean_source.py')
packet = json.loads((P / 'POST31_CONTINUATION43.json').read_bytes())
cfg = json.loads(CFG.read_bytes())

def source_bytes(path):
    if path == 'lean/P196/W20ScalarT240/Terminal48B14HeadProfile.lean':
        return (Path('/tmp/p196_fixed31_retry26/fixture-source') / path).read_bytes()
    return (SOURCE / path).read_bytes()

def identity(raw):
    return dict(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(),
                git_blob=hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest())

def module(path):
    assert path.startswith('lean/') and path.endswith('.lean')
    return path[5:-5].replace('/', '.')

def write(name, value):
    (P / name).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

assert identity(PARSER.read_bytes())['sha256'] == '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
spec = importlib.util.spec_from_file_location('fixed43_official_lean_source', PARSER)
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
new_pins, registry_pins = {}, {}
for row in packet['canonical_files']:
    path = row['canonical_path']
    if not path.endswith('.lean') and not path.startswith('lean/registry.d/'):
        continue
    raw = source_bytes(path)
    actual = identity(raw)
    assert actual == {k: row[k] for k in actual}, (path, actual)
    target = new_pins if path.endswith('.lean') else registry_pins
    target[module(path) if path.endswith('.lean') else path] = {**actual, 'path': path,
        'historical_source_path': row['path']}
assert len(new_pins) == 43 and len(registry_pins) == 41
existing = set(cfg['preservation_import_closure_sha256'])
current31 = {module(p) for p in cfg['source_files']}
accepted112 = set(cfg['expected_existing112_sha256'])
assert len(current31) == 31 and len(accepted112) == 112
assert existing == current31 | accepted112 and not current31 & accepted112
assert not set(new_pins) & existing
all_pins = dict(new_pins)
for name, sha in cfg['preservation_import_closure_sha256'].items():
    path = 'lean/' + name.replace('.', '/') + '.lean'
    actual = identity(source_bytes(path))
    assert actual['sha256'] == sha, path
    all_pins[name] = {**actual, 'path': path,
        'current31_acceptance_pending': name in current31}
assert len(all_pins) == 186
imports = {name: parser.imports(source_bytes(pin['path']).decode()) for name, pin in all_pins.items()}
missing = sorted({dependency for values in imports.values() for dependency in values
                  if dependency.startswith('P196.') and dependency not in all_pins})
assert not missing, missing
local = {name: [dependency for dependency in values if dependency in all_pins]
         for name, values in imports.items()}

def closure(roots):
    result, pending = set(), list(roots)
    while pending:
        name = pending.pop()
        if name in result:
            continue
        result.add(name)
        pending.extend(local[name])
    return result

required = closure(new_pins)
need31, need112 = sorted(required & current31), sorted(required & accepted112)
layers, remaining = [], set(new_pins)
while remaining:
    layer = sorted(name for name in remaining if not set(local[name]) & remaining)
    assert layer, 'Cycle in new selected-source imports'
    layers.append(layer)
    remaining -= set(layer)
projects = {}
endpoints = []
for path, pin in registry_pins.items():
    raw = json.loads(source_bytes(path))
    assert len(raw) == 1
    name, project = next(iter(raw.items()))
    assert name not in projects
    roots = project['roots']
    assert roots and set(roots) <= set(new_pins), (name, roots)
    mapped = project.get('endpoint_modules')
    if mapped:
        assert set(mapped) == set(project['endpoints'])
        assert all(value in closure(roots) for value in mapped.values())
    projects[name] = project
    endpoints.extend(project['endpoints'])
assert len(projects) == 41 and len(endpoints) == len(set(endpoints)) == 69
registered = set().union(*(closure(project['roots']) & set(new_pins) for project in projects.values()))
assert registered == set(new_pins), sorted(set(new_pins) - registered)
peer_absences = {'P196.W20ScalarT240.' + suffix for suffix in (
    'OuterJoint53To61', 'OuterJoint53To61Finite', 'OuterSecond53', 'OuterSecond53Finite',
    'OuterSecond57', 'OuterThird49', 'OuterThird49Finite')}
record = {
    'schema': 'p196-post31-continuation43-source-import-inventory-v1',
    'status': 'SOURCE_ONLY_PENDING_ACTUAL_FIXED31_ACCEPTANCE', 'ready': False,
    'source_packet': {'commit': 'e38a7f9da0616a41897a90be6fd2393e0e77722e',
        'path': 'research/checkpoints/494839-w20-temporal-cuts/POST31_CONTINUATION43.json',
        **identity((P / 'POST31_CONTINUATION43.json').read_bytes())},
    'packet_counts': packet['counts'],
    'official_parser': {'git_blob': 'e5be91155c1263d12742047dee17bfc1a831b411',
        'sha256': identity(PARSER.read_bytes())['sha256']},
    'prepared_fixed31_source_stage': {'commit': cfg['source_stage_commit'], 'tree': cfg['source_stage_tree'],
        'repair_map': cfg['repair_map'], 'acceptance_claimed': False},
    'actual_fixed31_acceptance': {'source_commit': None, 'receipt_commit': None,
        'run_id': None, 'job_id': None, 'retention_commit': None, 'verification_blob': None,
        'resource_blob': None, 'actual_ledger_blob': None, 'full_closure_artifact': None},
    'source_hashes_verified': len(all_pins), 'registry_hashes_verified': len(registry_pins),
    'selected_sources': sorted(new_pins), 'selected_source_pins': new_pins,
    'registry_files': registry_pins, 'projects': projects,
    'source_identity_by_module': all_pins, 'imports': imports, 'missing_local_imports': missing,
    'required_import_closure': sorted(required), 'required_current31_modules': need31,
    'required_accepted112_modules': need112, 'topological_layers': layers,
    'preservation_source_union': sorted(all_pins),
    'counts': {'new_modules': 43, 'groups': 41, 'endpoint_audits': 69,
        'required_import_closure': len(required), 'required_pending31': len(need31),
        'required_accepted112': len(need112), 'full_preservation_source_union': 186,
        'new_source_dependency_layers': len(layers)},
    'documented_seven_unselected_peer_ledger_absences': sorted(peer_absences),
    'required_peer_absences': sorted(peer_absences & required),
    'next_intake_requirements': [
        'Authenticate actual successful fixed31 raw verification, resource, input/cache binding and publication provenance before filling any acceptance slot.',
        'Use the actual same-run full143 local-object closure and serialized ledger after success. Current138 preserved objects do not substitute for a future completed143 archive.',
        'Restore immutable full external dependency material before the authenticated actual143 overlay; preserve every existing actual ledger entry and every object-bound resource record.',
        'Do not rerun accepted31 or Fourth2 proofs. Keep the seven documented unselected peer absences and their receipt-authenticated object provenance explicit without synthesizing keys.',
        'Select only the frozen43 new modules after actual fixed31 foundation adoption; run first official replay and exact69 endpoint audits only for that cohort.',
        'Retain full per-target compiler output and partial objects, exact source bytes, actual ledger and cumulative same-object costs immediately on every real execution outcome.'
    ],
    'future_archive_count_or_hash_claimed': False,
    'future_gate_config_or_workflow_activated': False,
    'report_body_preconditions_checked': False,
    'source_or_registry_modified': False, 'compiler_or_checker_invoked': False,
    'native_census_or_search_performed': False, 'p196_decision': 'UNRESOLVED'
}
write('PROSPECTIVE_IMPORT_INVENTORY.json', record)
print(json.dumps({'counts': record['counts'], 'required_peer_absences': record['required_peer_absences'],
    'inventory': identity((P / 'PROSPECTIVE_IMPORT_INVENTORY.json').read_bytes()), 'ready': False}, indent=2))
