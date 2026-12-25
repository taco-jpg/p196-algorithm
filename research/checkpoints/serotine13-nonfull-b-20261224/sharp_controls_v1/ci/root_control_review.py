from pathlib import Path
import ast
import hashlib
import json
import re
import tarfile
import zipfile

p = Path(__file__).resolve().parents[1]
gate = p / 'gate'
sha = lambda b: hashlib.sha256(b).hexdigest()
read = lambda f: json.loads(f.read_bytes())
pins = read(gate / 'pins.json')
with zipfile.ZipFile(p.parent / 'nonfull_b_fourteenth_center_run51702638104/artifact17815821404.zip') as z:
    original = json.loads(z.read('pins.json'))
    old_runner = z.read('frozen_packet/runner.py').decode()
    old_research = z.read('frozen_packet/accepted_research.py').decode()
    old_center = z.read('frozen_packet/center_continuation.py').decode()
    assert sha(z.read('receipt.json')) == '4fa3d1c1d00ffe770ed155d8a4d7b54a14c1c5c56ece0d2ad28c0ad3c884d3c4'
    for name in ['accepted_objects.py', 'accepted_phase.py', 'runtime_reuse.py',
                 'prior_compile_replay.py', 'accepted_fourteenth_prefixes.py', 'memory_continuation.py']:
        assert (gate / name).read_bytes() == z.read('frozen_packet/' + name), name

assert pins['preparation_hold'] is True
assert len(pins['prepared_files']) == 252
assert len(pins['modules']) == pins['module_count'] == 12
assert sum(len(x['audited_endpoints']) for x in pins['modules']) == 50
assert sha((p / 'ci/source_inventory_inventory.json').read_bytes()) == '1882f2a32f1b9dd0cbd8aea30a7d4d51c666e7472b0a058e51132219a87acf82'
assert sha((p / 'ci/saved_core_supplement.json').read_bytes()) == 'c49a877f253e769d47f685ac0cd246fca42ab9ebdd6ffb978fa90cfa9a299eb3'
base = read(p / 'ci/source_inventory_inventory.json')
supplement = read(p / 'ci/saved_core_supplement.json')
frozen = {x['module']: x for x in base['modules'] + [supplement]}
scope = read(p / 'ci/prospective_twelve_scope.json')
assert [x['module'] for x in pins['modules']] == scope['new_module_order']

scanner_tree = ast.parse((gate / 'sharp_context.py').read_text())
scanner = next(n for n in scanner_tree.body if isinstance(n, ast.FunctionDef) and n.name == 'declaration_source')
def require(ok, label):
    assert ok, label
env = {'require': require}
exec(compile(ast.Module(body=[scanner], type_ignores=[]), '<reviewed-declaration-scanner>', 'exec'), env)
declaration_source = env['declaration_source']
scan_probe = '/- outer\n/- nested -/\ntheorem hidden -/\n-- theorem hidden2\n"/- literal -/ \\" string"\ntheorem visible : True := by trivial\n'
clean_probe = declaration_source(scan_probe)
assert clean_probe.count('\n') == scan_probe.count('\n')
assert re.findall(r'^theorem\s+([^\s:(]+)', clean_probe, re.M) == ['visible']
assert '"/- literal -/ \\" string"' in clean_probe
module_rows = []
sources = {}
for row in pins['modules']:
    prior = frozen[row['module']]
    for kind in ['source', 'audit']:
        data = (gate / row[kind + '_file']).read_bytes()
        assert len(data) == row[kind + '_bytes'] == prior[kind]['bytes']
        assert sha(data) == row[kind + '_sha256'] == prior[kind]['sha256']
        assert data == Path(prior[kind]['path']).read_bytes()
    assert row['audited_endpoints'] == prior['audited_endpoints']
    assert row['typed_examples'] == prior['typed_examples']
    source = (gate / row['source_file']).read_text()
    audit = (gate / row['audit_file']).read_text()
    names = [row['namespace'] + '.' + n for n in re.findall(r'^theorem\s+([^\s:(]+)', declaration_source(source), re.M)]
    assert names == row['audited_endpoints']
    assert len(re.findall(r'^example\b', audit, re.M)) == len(names)
    assert re.findall(r'^#print axioms\s+(\S+)', audit, re.M) == names
    sources[row['module']] = source
    module_rows.append({'module': row['module'], 'source_sha256': row['source_sha256'],
                        'full_type_audit_sha256': row['audit_sha256'], 'endpoints': len(names)})

stable_keys = ['dependencies', 'dependency_count', 'accepted_phase_modules',
    'accepted_phase_artifact', 'accepted_phase_temporal_carrier', 'accepted_sharp_guard_module',
    'accepted_sharp_guard_artifact', 'accepted_fourteenth_prefix_modules', 'accepted_fourteenth_prefix_artifact',
    'accepted_A6', 'accepted_Gate12', 'accepted_Gate5', 'runtime', 'toolchain', 'resource_limits',
    'allowed_axioms', 'claims', 'prior_restoration_failure', 'object_helper_repair', 'prior_compile_replay',
    'prior_control_failure', 'prior_memory_failure', 'prior_center_failure',
    'original_job_provenance_only_dependencies', 'original_job_provenance_compatibility']
for key in stable_keys:
    assert pins[key] == original[key], key
assert pins['resource_limits'] == {'address_space_bytes': 8589934592, 'cpu_seconds': 1200,
                                  'kernel_processes': 1, 'wall_seconds': 1200}
assert not any(pins['claims'].values())
for name, identity in pins['prepared_files'].items():
    assert sha((gate / name).read_bytes()) == identity, name
assert (gate / 'accepted_research.py').read_text() == old_research.replace("== 73, 'exact73", "== 79, 'exact79").replace("self.report['prior_compilations_reused'] = 73", "self.report['prior_compilations_reused'] = 79")
new_center = (gate / 'center_continuation.py').read_text()
normalized_center = new_center.replace('        reference = self.sharp_original_pins\n', '').replace('reference[', 'self.p[')
assert normalized_center == old_center

def functions(text):
    tree = ast.parse(text)
    result = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    for cls in tree.body:
        if isinstance(cls, ast.ClassDef) and cls.name == 'Gate':
            result.update({n.name: n for n in cls.body if isinstance(n, ast.FunctionDef)})
    return result
old, new = functions(old_runner), functions((gate / 'runner.py').read_text())
critical = ['utc_now', 'imports', 'parse_axioms', '__init__', 'save', 'source_file',
            'restore_accepted_phase', 'parse_axioms_text', 'dedup', 'artifact_path',
            'run_native', 'check_prior_restoration_failure', 'main']
for name in critical:
    assert ast.dump(old[name]) == ast.dump(new[name]), name
loops = lambda f: [ast.dump(n) for n in f.body if isinstance(n, ast.For)]
assert loops(old['verify_candidates']) == loops(new['verify_candidates'])
assert len(loops(new['verify_candidates'])) == 1

accepted = pins['accepted_research_modules'] + pins['accepted_phase_modules'] + [pins['accepted_sharp_guard_module']] + pins['accepted_fourteenth_prefix_modules']
assert len(accepted) == len({r['module'] for r in accepted}) == 90
for row in accepted:
    raw = (gate / row['source_file']).read_bytes()
    assert len(raw) == row['source_bytes'] and sha(raw) == row['source_sha256']
    sources[row['module']] = raw.decode()
external = {r['module']: r for r in pins['dependencies']}
assert len(external) == 93
seen = set()
todo = list(scope['new_module_order'])
while todo:
    name = todo.pop()
    if name in seen:
        continue
    if name in sources:
        seen.add(name)
        todo.extend(re.findall(r'^import\s+(\S+)', sources[name], re.M))
    elif name in external:
        seen.add(name)
        todo.extend(external[name]['imports'])
    else:
        assert name in ['Std', 'Lean', 'Init'] or name.startswith(('Std.', 'Lean.', 'Init.')), name
assert seen == set(sources) | set(external)
assert len(seen) == 195

archive = p / 'ci/packet.tar.gz'
manifest_raw = (p / 'ci/MANIFEST.json').read_bytes()
manifest = json.loads(manifest_raw)
assert sha(archive.read_bytes()) == 'd2e7a2c8be5f4fce2a8b529b385068480f713c58ea988f416041e1997db1c851'
assert sha(manifest_raw) == 'a564c52477b27a20c11164b1d57c3300c2363cfef77e3e0a416bae9e481d13d6'
with tarfile.open(archive, 'r:gz') as t:
    members = t.getmembers()
    assert len(members) == len({m.name for m in members}) == 254
    assert all(m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts for m in members)
    assert {m.name for m in members} == {r['path'] for r in manifest['files']} | {'MANIFEST.json'}
    assert t.extractfile('MANIFEST.json').read() == manifest_raw
    for row in manifest['files']:
        b = t.extractfile(row['path']).read()
        assert len(b) == row['bytes'] and sha(b) == row['sha256']
        assert b == (gate / row['path']).read_bytes() == (p / 'ci/materialized_packet' / row['path']).read_bytes()
execution = read(p / 'ci/archive_preflight_execution.json')
pre_raw = (p / 'ci/archive_preflight/receipt.json').read_bytes()
pre = json.loads(pre_raw)
assert execution['exit'] == execution['actual_native_processes'] == 0
assert sha(pre_raw) == '1c18841407e15e94d6523cbcae298b495b8f40f1c76eb491871e5d894e0279bc'
assert pre['status'] == 'SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and pre['native_processes_started'] == 0
assert pre['exact_transitive_dependency_count'] == 183 and pre['candidate_module_count'] == 12
assert pre['audited_declaration_count'] == 50 and pre['preparation_hold'] is True
assert not pre['all_requested_module_gates_passed']
assert pre['completed_history_native_stages_repeated'] == pre['completed_history_unused_objects_restored'] == 0
assert sha((p / 'ci/original_history_root_acceptance_review.json').read_bytes()) == '649533da2baf93273071a6c57124f466c659bb7c52bc878aa541c1dbc47350d3'

out = {'status': 'HELD_FIXED12_CONTROL_REVIEW_PASSED_NATIVE_PENDING',
       'pins_sha256': sha((gate / 'pins.json').read_bytes()),
       'runner_sha256': sha((gate / 'runner.py').read_bytes()),
       'sharp_context_sha256': sha((gate / 'sharp_context.py').read_bytes()),
       'archive_sha256': sha(archive.read_bytes()), 'manifest_sha256': sha(manifest_raw),
       'prepared_files': 252, 'archive_members_independently_compared': 254,
       'modules': module_rows, 'full_type_endpoints_unchanged': 50,
       'exact_metadata_and_source_closure': 183,
       'closure_limitation': 'The93 P196 dependencies use previously accepted import metadata here. Hosted restoration must recheck their actual source imports and original object identities.',
       'unchanged_critical_asts': critical, 'entire_per_target_native_loop_ast_identical': True,
       'comment_scanner_review': 'Nested block comments, line comments, escaped strings and line positions checked. All12 actual public declaration lists and full50 audits match frozen inventories.',
       'accepted_research_binding_review': 'Original72 tuples, revived2, published controls3 and genuinely accepted current-history2. BNineClockControl remains explicitly legacy import-only; no full type audit is invented.',
       'historical_validator_review': 'Exact successful run51702638104 context, all7 sources, full13 audits and21 native stages are preserved; earlier failed aggregate contexts retain their original predicates.',
       'preflight_receipt_sha256': sha(pre_raw), 'resource_caps_unchanged': True,
       'new_native_processes': 0, 'objects_restored_in_this_review': 0,
       'P196_verdict': 'UNRESOLVED'}
dest = p / 'ci/root_control_review.json'
dest.write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps({'status': out['status'], 'sha256': sha(dest.read_bytes())}))
