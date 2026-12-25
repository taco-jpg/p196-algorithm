from pathlib import Path
import ast, hashlib, json, re, tarfile, zipfile

p = Path(__file__).resolve().parents[1]
sha = lambda b: hashlib.sha256(b).hexdigest()
gate = p / 'gate'
pins_raw = (gate / 'pins.json').read_bytes()
pins = json.loads(pins_raw)
with zipfile.ZipFile(p.parent / 'nonfull_b_fourteenth_remaining_run51700223923/artifact17814282946.zip') as z:
    previous = json.loads(z.read('pins.json'))
    old_runner = z.read('frozen_packet/runner.py').decode()
    old_memory = z.read('frozen_packet/memory_continuation.py').decode()
    old_research = z.read('frozen_packet/accepted_research.py').decode()
    assert sha(z.read('receipt.json')) == '24aa7ad3077785efbc4630eda0122b3b4ac58be36c1e5e5e0dcab571a52a3ce2'
assert pins['preparation_hold'] is True
assert len(pins['prepared_files']) == 192
assert len(pins['modules']) == pins['module_count'] == 7
assert sum(len(x['audited_endpoints']) for x in pins['modules']) == 13
assert [x['module'] for x in pins['modules']] == [x['module'] for x in previous['modules'][3:]]
for new, old in zip(pins['modules'],previous['modules'][3:]):
    expected = dict(old)
    if new['module'].endswith('BThirteenthComplementaryCenterSpec'):
        expected.update(source_sha256='1568bb328b16f9c2707f59d1cc841cc2af8cef2b2763f35218a233fa4d8c9656',source_bytes=4122)
    assert new == expected
    assert sha((gate/new['source_file']).read_bytes()) == new['source_sha256']
    assert sha((gate/new['audit_file']).read_bytes()) == new['audit_sha256']
unused = {'P196Research13.BThirteenthCenterSearchSpec','P196Research13.BThirteenthPrefixDefs'}
assert pins['accepted_research_modules'] == [x for x in previous['accepted_research_modules'] if x['module'] not in unused]
assert len(pins['accepted_research_modules']) == 73
for key in ['dependencies','dependency_count','accepted_research_artifacts','accepted_phase_modules','accepted_phase_artifact','accepted_phase_temporal_carrier','accepted_sharp_guard_module','accepted_sharp_guard_artifact','accepted_fourteenth_prefix_modules','accepted_fourteenth_prefix_artifact','accepted_A6','accepted_Gate12','accepted_Gate5','runtime','toolchain','resource_limits','allowed_axioms','claims','prior_restoration_failure','object_helper_repair','prior_compile_replay','prior_control_failure','prior_memory_failure','original_job_provenance_only_dependencies','original_job_provenance_compatibility']:
    assert pins[key] == previous[key], key
assert pins['resource_limits'] == {'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
assert not any(pins['claims'].values())
for name, identity in pins['prepared_files'].items():
    assert sha((gate/name).read_bytes()) == identity, name
assert (gate/'sources/P196Research13/BThirteenthComplementaryCenterSpec.lean.txt').read_bytes() == (p.parent/'p196_thirteenth_complementary_center_parens_repair_v1/BThirteenthComplementaryCenterSpec.lean.txt').read_bytes()
new_memory = (gate/'memory_continuation.py').read_text()
normalized = new_memory.replace('        reference = self.center_original_pins\n','').replace('reference[','self.p[')
normalized = re.sub(r'self\.center_reference_source\(([^\n]+?)\)',r'self.source_file(\1).read_bytes()',normalized)
assert normalized == old_memory, 'memory validator changes only historical reference source'
assert (gate/'accepted_research.py').read_text() == old_research.replace("== 75, 'exact75", "== 73, 'exact73").replace("self.report['prior_compilations_reused'] = 75","self.report['prior_compilations_reused'] = 73")
methods = lambda text: {n.name:n for c in ast.parse(text).body if isinstance(c,ast.ClassDef) and c.name=='Gate' for n in c.body if isinstance(n,ast.FunctionDef)}
old_methods, new_methods = methods(old_runner), methods((gate/'runner.py').read_text())
same = ['__init__','save','source_file','check_prior_restoration_failure','restore_accepted_phase','parse_axioms_text','dedup','artifact_path','run_native']
for name in same:
    assert ast.dump(old_methods[name]) == ast.dump(new_methods[name]), name
old_loops = [ast.dump(n) for n in old_methods['verify_candidates'].body if isinstance(n,ast.For)]
new_loops = [ast.dump(n) for n in new_methods['verify_candidates'].body if isinstance(n,ast.For)]
assert old_loops == new_loops and len(old_loops) == 1
manifest_raw = (p/'ci/MANIFEST.json').read_bytes()
manifest = json.loads(manifest_raw)
archive = p/'ci/packet.tar.gz'
assert sha(archive.read_bytes()) == '415e34ddbe05f332a1f521a5bd7a5c69464dc75e2ee7336fb8752f3241cc1bf4'
assert sha(manifest_raw) == 'cf64e4d9614786e2cc02b4404fc526d53bf94a6e82ae30ef5741e1f2d21afe12'
with tarfile.open(archive,'r:gz') as t:
    members = t.getmembers()
    assert len(members) == len({m.name for m in members}) == 194
    assert all(m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts for m in members)
    assert {m.name for m in members} == {r['path'] for r in manifest['files']} | {'MANIFEST.json'}
    assert t.extractfile('MANIFEST.json').read() == manifest_raw
    for row in manifest['files']:
        b = t.extractfile(row['path']).read()
        assert len(b) == row['bytes'] and sha(b) == row['sha256']
        assert b == (gate/row['path']).read_bytes()
        assert b == (p/'ci/materialized_packet'/row['path']).read_bytes()
run = json.loads((p/'ci/archive_preflight_execution.json').read_text())
pre_raw = (p/'ci/archive_preflight/receipt.json').read_bytes()
pre = json.loads(pre_raw)
assert run['exit'] == run['actual_native_processes'] == 0
assert sha(pre_raw) == '67eb92d0603a63788cf0257779a7a0468e561943f6d88c8b3a47770946a617d2'
assert pre['status'] == 'SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and pre['native_processes_started'] == 0
assert pre['exact_transitive_dependency_count'] == 177
assert pre['candidate_module_count'] == 7 and pre['audited_declaration_count'] == 13
assert pre['preparation_hold'] is True and not pre['all_requested_module_gates_passed']
assert pre['newly_completed_unused_native_stages'] == pre['newly_completed_unused_objects_restored'] == 0
assert all(pre[k] is True for k in ['prior_center_failure_preserved','prior_memory_failure_preserved','prior_control_failure_preserved','prior_restoration_failure_preserved'])
out = {
    'status':'HELD_SEVEN_MODULE_CONTROL_REVIEW_PASSED_NATIVE_PENDING',
    'pins_sha256':sha(pins_raw),'runner_sha256':sha((gate/'runner.py').read_bytes()),
    'center_validator_sha256':sha((gate/'center_continuation.py').read_bytes()),
    'archive_sha256':sha(archive.read_bytes()),'manifest_sha256':sha(manifest_raw),
    'exact_prepared_files':192,'archive_members_compared':194,
    'remaining_modules':7,'complete_endpoints':13,'accepted_closure':177,
    'unchanged_critical_runner_methods':same,'entire_per_target_native_loop_ast_identical':True,
    'accepted_research_delta':'Only removal of the two inputs not used by the remaining dependency closure; exact original73 tuples retained.',
    'memory_validator_delta':'Historical v5 reference context only; original v4 failure predicates unchanged.',
    'center_validator_manual_review':'Checks actual failed run, all nine original passing logs and full audits, exact failure log, only two source parentheses, unchanged six other modules and all13 audit types. Completed unused interfaces are neither restored nor rerun.',
    'resource_caps_unchanged':True,'whole_project_acceptance_claimed':False,
    'extracted_archive_preflight_sha256':sha(pre_raw),'new_native_processes':0,
    'P196_verdict':'UNRESOLVED'
}
f = p/'ci/root_control_review.json';f.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes())}))
