"""Static bindings only. Does not import or launch the native controller."""
import ast
import hashlib
import json
from pathlib import Path
import shutil

WORK = Path('/workspace/scratch/a43c7950c7f3/lean-work')
HERE = WORK / 'evidence/PositiveTargetNative'
PACKET = WORK / 'positive-checkpoint-stage/research/checkpoints/serotine12-positive-target'
CANON = Path('/workspace/scratch/c6668223745c/p196-algorithm')
RUNTIME = Path('/workspace/scratch/ffba608bf883/native_runtime')
PARSER_SHA = '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
CLOSURE_SHA = '686e2d177a5add539bd82ffaf5472f90b7c9b45f55a03df248f14aec391ea41e'
PREFIX = 'P196.NeutralNineBoundaryClock.PredecessorTrace.'
TARGETS = [PREFIX + x for x in ['PositiveTarget', 'PositiveTargetPorts',
           'PositiveTargetExtreme', 'PositiveTargetTwoGain', 'PositiveTargetRetained']]


def sha(path):
    result = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            result.update(block)
    return result.hexdigest()


def binding(path):
    path = Path(path).resolve()
    return {'path': str(path), 'sha256': sha(path), 'bytes': path.stat().st_size}


def put_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')


controller = HERE / 'direct_controller.py'
tree = ast.parse(controller.read_text(), filename=str(controller))
assignments = {n.targets[0].id: n.value for n in tree.body
               if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
limits = ast.literal_eval(assignments['LIMITS'])
assert limits == {'address_space_bytes': 2147483648, 'cpu_affinity_count': 1,
                  'lean_threads': 1, 'stage_cpu_seconds': 1200,
                  'stage_wall_seconds': 1200, 'whole_gate_wall_seconds': 3600}
canonical_tree = ast.parse((CANON / 'tools/verify.py').read_text())
canonical_ax = next(n.value for n in canonical_tree.body if isinstance(n, ast.Assign)
                    and isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'AX')
assert ast.dump(assignments['AX']) == ast.dump(canonical_ax)
source_parser = CANON / 'tools/lean_source.py'
assert sha(source_parser) == PARSER_SHA
shutil.copyfile(source_parser, HERE / 'lean_source.py')
assert sha(HERE / 'lean_source.py') == PARSER_SHA
closure_path = PACKET / 'source-closure.json'
closure = json.loads(closure_path.read_text())
manifest = json.loads((PACKET / 'MANIFEST.json').read_text())
endpoints = json.loads((PACKET / 'endpoints.json').read_text())['endpoints']
ready_path = WORK / 'closure_ready.json'
assert sha(ready_path) == CLOSURE_SHA
ready = json.loads(ready_path.read_text())
assert manifest['pending_modules'] == TARGETS
assert len(endpoints) == 11
assert closure['pending_module_count'] == 5 and closure['accepted_dependency_count'] == 120
accepted_names = {n for n, r in closure['modules'].items()
                  if r['status'] == 'UNCHANGED_ACCEPTED_DEPENDENCY_SOURCE'}
assert accepted_names == set(ready['modules'])
assert set(closure['modules']) == accepted_names | set(TARGETS)
accepted = []
for name in sorted(accepted_names):
    item, prior = closure['modules'][name], ready['modules'][name]
    assert prior['source_sha256'] == item['sha256']
    source, obj = WORK / prior['source_path'], WORK / prior['object_path']
    assert source.is_file() and not source.is_symlink() and sha(source) == item['sha256']
    assert obj.is_file() and not obj.is_symlink() and sha(obj) == prior['object_sha256']
    accepted.append({'module': name, 'source_path': str(source), 'object_path': str(obj),
                     'source_sha256': item['sha256'], 'object_sha256': prior['object_sha256'],
                     'imports': item['imports'], 'source_relative': name.replace('.', '/') + '.lean',
                     'object_relative': name.replace('.', '/') + '.olean'})
targets = []
for name in TARGETS:
    item = closure['modules'][name]
    source = WORK / item['path']
    snapshot = PACKET / 'sources/PredecessorTrace' / (name.split('.')[-1] + '.lean.txt')
    assert sha(source) == sha(snapshot) == item['sha256']
    declared = [r['theorem'] for r in endpoints if r['module'] == name]
    assert declared and all(r['source_sha256'] == item['sha256'] for r in endpoints if r['module'] == name)
    targets.append({'module': name, 'source_path': str(source), 'snapshot_path': str(snapshot),
                    'source_sha256': item['sha256'], 'imports': item['imports'], 'endpoints': declared,
                    'source_relative': name.replace('.', '/') + '.lean',
                    'object_relative': name.replace('.', '/') + '.olean'})
assert PREFIX + 'PositiveTargetLocalControl' not in {r['module'] for r in accepted + targets}

runtime_ready_path = RUNTIME / 'NATIVE_RUNTIME_READY.json'
runtime_manifest_path = RUNTIME / 'export_evidence/runtime_manifest.json'
runtime_ready = json.loads(runtime_ready_path.read_text())
runtime_manifest = json.loads(runtime_manifest_path.read_text())
assert sha(runtime_manifest_path) == runtime_ready['manifest_sha256']
assert runtime_ready['status'] == 'READY_PINNED_TOOLS_ONLY'
tools = [binding(runtime_ready['lean']), binding(runtime_ready['checker'])]
assert tools[0]['sha256'] == ready['compiler_sha256'] == runtime_ready['lean_sha256']
assert tools[1]['sha256'] == ready['checker_sha256'] == runtime_ready['checker_sha256']
shared_names = {'runtime/toolchain/lib/lean/libInit_shared.so',
                'runtime/toolchain/lib/lean/libleanshared_1.so',
                'runtime/toolchain/lib/lean/libleanshared.so'}
for row in runtime_manifest['files']:
    if row['path'] in shared_names:
        item = binding(RUNTIME / row['path'])
        assert item['sha256'] == row['sha256']
        tools.append(item)
assert len(tools) == 5
tools.append(binding(RUNTIME / 'runtime/checker/Main.lean'))
registry = json.loads((CANON / 'lean/registry.json').read_text())
assert set(registry['allowed_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
controls = [binding(path) for path in [
    CANON / 'tools/verify.py', source_parser, HERE / 'lean_source.py', CANON / 'lean/registry.json',
    closure_path, PACKET / 'endpoints.json', PACKET / 'MANIFEST.json', PACKET / 'FILE_HASHES.json',
    ready_path, WORK / 'evidence/positive_predecessor_intake/intake.json',
    runtime_ready_path, runtime_manifest_path,
]]
plan = {
    'schema': 'p196-positive-target-direct-plan-v1', 'status': 'PREPARED_NO_NATIVE_EXECUTION',
    'scope': 'Authoritative slot030: exactly five frozen positive-target modules and eleven endpoints.',
    'published_checkpoint_commit_prefix': 'd0fe1b8a',
    'queue_allocation': {'slot': '030', 'allocation_event': 1692,
                         'service_fence_claimed_by_this_preparation': False,
                         'launch_authority': 'Root must confirm service fence after predecessor releases'},
    'controller_sha256': sha(controller), 'limits': limits,
    'allowed_axioms': sorted(registry['allowed_axioms']),
    'output_parent': str(HERE / 'runs'), 'source_parser': binding(HERE / 'lean_source.py'),
    'controls': controls,
    'runtime': {'sysroot': str(RUNTIME / 'runtime/toolchain'),
                'lean': runtime_ready['lean'], 'checker': runtime_ready['checker'],
                'checker_commit': runtime_manifest['checker_commit'],
                'toolchain': runtime_manifest['toolchain'], 'hashed_files': tools},
    'accepted': accepted, 'targets': targets,
    'accepted_pair_staging': 'Hardlinks into fresh isolated root; no original permissions changed; original and linked bytes rechecked before each module and stage.',
    'accepted_dependency_compilations': 0, 'accepted_dependency_replays': 0,
    'native_commands_run_during_preparation': [],
    'local_control_excluded': {'module': PREFIX + 'PositiveTargetLocalControl',
                              'source_sha256': 'e176f4b9e404d059828a5299eb8931c8607415e1c016cde06a4b061e1a3d79da'},
    'controller_reference_sources': [
        binding('/workspace/scratch/ffba608bf883/cloud_checkpoint235/unpacked/trusted_build.py'),
        binding('/workspace/scratch/ffba608bf883/cloud_checkpoint235/unpacked/published_controls/reuse_runner.py'),
        binding('/workspace/scratch/a43c7950c7f3/boundary-converse/run_gate.py')],
}
put_json(HERE / 'plan.json', plan)
receipt = {'status': 'PREPARED_STATIC_BINDINGS_ONLY_NO_NATIVE_EXECUTION',
           'controller_sha256': sha(controller), 'plan_sha256': sha(HERE / 'plan.json'),
           'preparation_script_sha256': sha(__file__), 'python_ast_parse': 'PASS',
           'canonical_axiom_parser_ast_equal': True, 'accepted_pairs_hash_checked': 120,
           'new_sources_and_snapshots_hash_checked': 5, 'endpoint_count': 11,
           'tool_binaries_and_shared_libraries_hash_checked': 5,
           'compiler_invocations': 0, 'checker_invocations': 0, 'imported_axiom_audits': 0,
           'native_launch_authorized_by_preparation': False}
put_json(HERE / 'preparation_receipt.json', receipt)
print(json.dumps(receipt, indent=2))
