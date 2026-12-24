#!/usr/bin/env python3
"""Independent static review. Never import or invoke the reviewed programs."""
import ast
import base64
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import tarfile
import zipfile

BASE = Path('/workspace/scratch/2cf5071bbd4d/rup19720_19847')
ROOT = BASE / 'complete_interface/hosted_preparation'
OUT = ROOT / 'reviews'
EXPECTED_MANIFEST = 'be56cddd1243fec320bc2464e0e4a7570cdd32d1b6b93518fe643481da19301e'
PFX = 'P196.FoldedDFAMonitor.Native22Refutation.'
LOCAL = PFX + 'SavedRupGroup19735_19847'
MODULE = PFX + 'SavedRup19720_19847CompleteInterface'
LOCAL_SHA = '3e3bfce6faf2fc9c39a1545c698a00c5a3d32844e8a9e4c6b19f46c325619346'
SOURCE_SHA = '996858cdd0eee9118a3e467d61f0a123c92624e5872c669586e4c8e790f4cca4'
OLD_CONTROLLER = 'f4f5ae11a0d34ff968adc458a5218451069409d0894df613b432f310069fc0bb'
OLD_WRAPPER = 'f03787c8f5e9f8b4c642425f81f607dfccd433e52bf60862e9ca7deb59510745'


def digest_bytes(raw):
    return hashlib.sha256(raw).hexdigest()


def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def identity(path):
    p = Path(path)
    return {'path': str(p), 'sha256': digest(p), 'bytes': p.stat().st_size}


def data(path):
    return json.loads(Path(path).read_bytes())


def assert_pin(pin):
    p = Path(pin['path'])
    assert p.is_file() and not p.is_symlink(), str(p)
    assert p.stat().st_size == pin['bytes'] and digest(p) == pin['sha256'], str(p)


def safe(name):
    p = PurePosixPath(name)
    assert p.parts and not p.is_absolute() and '..' not in p.parts and '\\' not in name
    assert str(p) == name
    return p


def function(tree, name):
    return next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name)


def named_calls(node, name):
    return [n for n in ast.walk(node) if isinstance(n, ast.Call) and ast.unparse(n.func) == name]


def expression(raw):
    return ast.dump(ast.parse(raw, mode='eval').body, include_attributes=False)


def ast_same(a, b):
    return ast.dump(a, include_attributes=False) == ast.dump(b, include_attributes=False)


def command_assignment(tree):
    nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == 'commands' for t in n.targets)]
    assert len(nodes) == 1
    return nodes[0].value


def verify_sources():
    manifest_path = ROOT / 'controls_manifest.json'
    assert digest(manifest_path) == EXPECTED_MANIFEST, 'Frozen controls manifest drift'
    manifest = data(manifest_path)
    assert manifest['schema'] == 'p196-root23-hosted-controls-manifest-v1'
    assert len(manifest['files']) == 54
    for name, pin in manifest['files'].items():
        safe(name)
        assert not name.startswith('reviews/')
        assert_pin({'path': str(ROOT / name), **pin})
    assert sum(p['bytes'] for p in manifest['files'].values()) == 3751459
    texts = {name: (ROOT / name).read_text() for name in manifest['files']
             if name.endswith('.py') or name.endswith('.py.txt')}
    trees = {name: ast.parse(text, filename=name) for name, text in texts.items()}
    return manifest, texts, trees


def verify_controller_delta(texts, trees):
    old_controller = (BASE / 'grouped/run_gate.py').read_text()
    old_wrapper = (BASE / 'complete_interface/run_gate.py').read_text()
    assert digest_bytes(old_controller.encode()) == OLD_CONTROLLER
    assert digest_bytes(old_wrapper.encode()) == OLD_WRAPPER
    assert old_controller == texts['history/original_grouped_controller.py.txt']
    assert old_wrapper == texts['history/original_local_wrapper.py.txt']
    helper = texts['controllers/grouped_controller_hosted.py.txt']
    expected = old_controller.split('\ndef main():\n')[0]
    assert expected.count("'native_slot':permit,") == 1
    expected = expected.replace("'native_slot':permit,", "'hosted_execution':permit,")
    expected += "\nif __name__ == '__main__':\n    raise RuntimeError('Import-only hosted helper; fixed pipeline owns both targets')\n"
    assert helper == expected, 'Unexpected change in strict gate helper'
    before_tree, after_tree = ast.parse(old_controller), ast.parse(helper)
    untouched = []
    for node in before_tree.body:
        if isinstance(node, ast.FunctionDef) and node.name not in ['main', 'execute']:
            assert ast_same(node, function(after_tree, node.name)), node.name
            untouched.append(node.name)
    wrapper = texts['controllers/complete_interface_hosted.py.txt']
    substitutions = [
        ('Requires accepted group113 and a native slot after012.', 'Requires actual accepted hosted group113 and genuine Actions identity.'),
        ("CONTROLLER = GROUP / 'run_gate.py'", "CONTROLLER = GROUP / 'run_gate_hosted.py'"),
        ("CONTROLLER_SHA = '" + OLD_CONTROLLER + "'", "CONTROLLER_SHA = '" + digest_bytes(helper.encode()) + "'"),
        ("parser.add_argument('--permit-file', type=Path)", "parser.add_argument('--execution-file', type=Path, required=True)"),
        ("    mandatory = {str(Path(__file__).resolve()), str(CONTROLLER), str(ROOT / 'generation.json'),",
         "    hosted_control = ROOT / 'hosted_preparation'\n    sys.path.insert(0, str(hosted_control))\n    from hosted_identity import validate_identity, verify_hosted_inputs\n    for pin in verify_hosted_inputs():\n        watch(pin)\n    mandatory = {str(ROOT / 'run_gate.py'), str(GROUP / 'run_gate.py'), str(ROOT / 'generation.json'),"),
        ("    assert args.permit_file, 'A later active native-slot receipt is required'\n    def permit_now():\n        permit = json.loads(args.permit_file.read_bytes())\n        assert permit['agentNumber'] == 23 and permit['status'] == 'active'\n        assert permit['expiresAt'] > time.time() * 1000, 'Native-slot receipt expired'\n        number = re.fullmatch(r'p196-shared-native-gate-([0-9]+)', permit['taskId'])\n        assert number and int(number.group(1)) > 12, 'Gate012 is reserved for group113; this candidate requires a later slot'\n        return permit\n    initial_permit = permit_now()\n",
         "    def permit_now():\n        return validate_identity(args.execution_file, MODULE)\n    initial_permit = permit_now()\n"),
        ("assert permit['taskId'] == initial_permit['taskId'], 'Native slot changed during this run'", "assert permit == initial_permit, 'Hosted execution identity changed during this run'"),
        ("'requires_later_slot_after': 12", "'requires_actual_hosted_execution': True"),
        ("'scope': 'Reserved gate012 remains the separate113-action prerequisite. CompleteInterface needs its accepted object and a later slot.'", "'scope': 'The first hosted group336 target must produce actual three-stage acceptance before CompleteInterface.'"),
        ("'kind': 'complete_interface', 'saved_ids': row['saved_ids'],", "'kind': 'complete_interface', 'saved_ids': row['saved_ids'],\n        'execution_backend': 'github_actions_isolated', 'hosted_execution': initial_permit,"),
    ]
    expected_wrapper = old_wrapper
    for old, new in substitutions:
        assert expected_wrapper.count(old) == 1, old
        expected_wrapper = expected_wrapper.replace(old, new)
    assert expected_wrapper.count("ROOT / 'preflight.json'") == 2
    expected_wrapper = expected_wrapper.replace("ROOT / 'preflight.json'", "ROOT / 'hosted_preflight.json'")
    assert expected_wrapper == wrapper, 'Unexpected complete wrapper delta'
    recorded = data(ROOT / 'controller_delta.json')
    assert recorded['deltas'][0]['before'] == "'native_slot':permit,"
    assert recorded['deltas'][0]['after'] == "'hosted_execution':permit,"
    assert [(r['before'], r['after']) for r in recorded['deltas'][1:]] == substitutions
    return {'strict_helper_full_prefix_preserved': True, 'unchanged_helper_function_AST': untouched,
            'execute_change': 'Only native_slot receipt-key spelling changes to hosted_execution.',
            'generic_helper_main': 'Removed; direct execution raises RuntimeError.',
            'complete_wrapper_exact_allowed_substitutions': len(substitutions),
            'preflight_path_replacements': 2,
            'original_wrapper': identity(BASE / 'complete_interface/run_gate.py'),
            'original_controller': identity(BASE / 'grouped/run_gate.py')}


def verify_stages(texts, trees):
    expected_group = "[('compile',[str(gate.LEAN),'-j1','-s65536','-DwarningAsError=true','-o',str(obj),str(source)]),('replay',[str(gate.CHECKER),'--verbose',LOCAL]),('audit',[str(gate.LEAN),'-j1','-s65536','-DwarningAsError=true',str(audit)])]"
    expected_interface = expected_group.replace("'--verbose',LOCAL", "'--verbose',MODULE")
    for name, expected in [('run_group.py', expected_group), ('controllers/complete_interface_hosted.py.txt', expected_interface)]:
        commands = command_assignment(trees[name])
        assert ast.dump(commands, include_attributes=False) == expression(expected), name
        assert len(named_calls(trees[name], 'gate.execute')) == 1
    group = texts['run_group.py']
    for exact in ["row['source_sha256']==LOCAL_SHA", "len(row['endpoints'])==len(set(row['endpoints']))==336",
                  "row['saved_ids']==list(range(19735,19848))", "assert not obj.exists() and not folder.exists()",
                  "set(report['import_closure'])==set(inventory['group113_imports'])",
                  "binding[role]==inventory['imports'][module][role]", "receipt['status']=='PASSED' and receipt['returncode']==0",
                  "receipt['object_sha256']==receipt['observed_object_sha256_after']==compiled",
                  "receipt['address_space_limit_bytes']==3*1024**3", "receipt['stack_limit_bytes']==64*1024**2",
                  "receipt['timeout_seconds']==1200", "gate.save(folder/'ACCEPTED.json',accepted)"]:
        assert exact in group, exact
    active_names = ['run_group.py', 'run_pipeline.py', 'hosted_identity.py',
                    'controllers/grouped_controller_hosted.py.txt', 'controllers/complete_interface_hosted.py.txt']
    for name in active_names:
        for forbidden in ['agentNumber', 'expiresAt', 'p196-shared-native-gate-', "['taskId']", "'native_slot':"]:
            assert forbidden not in texts[name], (name, forbidden)
    pipeline = trees['run_pipeline.py']; main = function(pipeline, 'main')
    calls = sorted(named_calls(main, 'child'), key=lambda n: n.lineno)
    assert len(calls) == 2
    assert ast.unparse(calls[0].args[0]) == "[sys.executable, '-B', str(CONTROL / 'run_group.py'), '--execution-file', str(results / 'execution.json')]"
    assert ast.unparse(calls[1].args[0]) == "[sys.executable, '-B', str(COMPLETE / 'run_gate_hosted.py'), '--execution-file', str(results / 'execution.json')]"
    ptext = texts['run_pipeline.py']
    first = ptext.index("child([sys.executable,'-B',str(CONTROL/'run_group.py')")
    captured = ptext.index("statuses[LOCAL]=capture(results,LOCAL);assert statuses[LOCAL]=='LEAN_KERNEL_CHECKED'")
    provenance = ptext.index("a['hosted_execution']==validate_identity(results/'execution.json',LOCAL)")
    second = ptext.index("child([sys.executable,'-B',str(COMPLETE/'run_gate_hosted.py')")
    assert first < captured < provenance < second
    for exact in ["assert not (BASE/'grouped/logs'/LOCAL.rsplit('.',1)[1]).exists()",
                  "assert not (BASE/'grouped/logs'/MODULE.rsplit('.',1)[1]).exists()",
                  "os.sched_setaffinity(0,{min(cpus)})", 'deadline=time.monotonic()+7350',
                  'start_new_session=True', 'os.killpg(proc.pid,signal.SIGKILL)', "assert code==0"]:
        assert exact in ptext, exact
    capture_fn = function(pipeline, 'capture')
    retained_branch = next(n for n in capture_fn.body if isinstance(n, ast.If))
    assert "read_json(retained)['status'] == 'LEAN_KERNEL_CHECKED'" in ast.unparse(retained_branch.test)
    assert not named_calls(retained_branch, 'shutil.copyfile')
    assert not named_calls(retained_branch, 'os.replace')
    assert named_calls(retained_branch, 'checked')
    saves = named_calls(retained_branch, 'save')
    assert len(saves) == 1 and "'later_observations'" in ast.unparse(saves[0].args[0])
    assert isinstance(retained_branch.body[-1], ast.Return) and retained_branch.body[-1].value.value == 'LEAN_KERNEL_CHECKED'
    assert max(n.end_lineno for n in ast.walk(retained_branch) if hasattr(n, 'end_lineno')) < min(n.lineno for n in named_calls(capture_fn, 'shutil.copyfile'))
    for exact in ["sha(folder/(short+'.lean.txt'))==a['source_sha256']", "sha(folder/(short+'.olean'))==a['object_sha256']",
                  "sha(receipt)==a['stage_receipts'][stage]", "r['status']=='PASSED' and r['returncode']==0",
                  "sha(folder/(stage+'.log'))==r['log_sha256']"]:
        assert exact in ptext, exact
    return {'ordered_new_targets': [LOCAL, MODULE], 'endpoint_counts': [336, 3122],
            'stages_per_target': ['strict compile', 'official same-object replay', 'strict imported endpoint audit'],
            'only_two_child_driver_calls': True, 'fresh_target_folders_required': True,
            'accepted_group_capture_and_actions_identity_check_before_interface': True,
            'accepted_packet_copy_is_immutable_on_later_capture': True,
            'retained_packet_files_rehashed_before_later_observations': True,
            'retention_bug_reported_during_preparation': 'RESOLVED_IN_FROZEN_SOURCE',
            'limits': {'address_space_bytes': 3221225472, 'stack_bytes': 67108864,
                       'stage_seconds': 1200, 'overall_controller_seconds': 7350, 'cpu_affinity_count': 1},
            'stage_argv': {'group': ast.unparse(command_assignment(trees['run_group.py'])),
                           'interface': ast.unparse(command_assignment(trees['controllers/complete_interface_hosted.py.txt']))}}


def verify_identity(texts):
    auth = texts['hosted_identity.py']; restore = texts['restore_inputs.py']
    expected = ["os.environ.get('GITHUB_ACTIONS')=='true'", "os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted'",
                "os.environ.get('RUNNER_OS')=='Linux'", "os.environ.get('RUNNER_ARCH')=='X64'",
                "not os.environ.get('GH_TOKEN') and not os.environ.get('GITHUB_TOKEN')", "activation['enabled'] is True",
                "activation['native_targets']==[LOCAL,MODULE]", "activation['coordination_reference'] and activation['sole_route'] is True",
                "run['id']==runid and run['run_attempt']==attempt and run['head_sha']==os.environ['GITHUB_SHA']",
                "run['repository']['full_name']==REPOSITORY and run['status']=='in_progress'",
                "run['path'].split('@')[0]==activation['expected_workflow_path']",
                "os.environ['GITHUB_REF'] in activation['allowed_refs']",
                "context['actual_workflow_sha256']==sha(CONTROL/'workflow.yml.disabled')",
                "job['runner_name']==os.environ['RUNNER_NAME'] and job['name']=='root23-ordered-hosted-proof'",
                "os.environ['GITHUB_JOB']=='verify-frozen-sequence'", "re.fullmatch('[0-9a-f]{40}',commit)",
                "context['control_manifest_sha256']==sha(CONTROL/'controls_manifest.json')",
                "context['restoration_status']=='ALL_INPUTS_HASH_VERIFIED'"]
    for fragment in expected:
        assert fragment in auth, fragment
    for fragment in ["api+'/actions/runs/'+str(runid)", "'/attempts/'+str(attempt)+'/jobs?per_page=100'",
                     "len(matches)==1", "activation['expected_workflow_path']+'?ref='+os.environ['GITHUB_WORKFLOW_SHA']",
                     "workflow_sha==sha(CONTROL/'workflow.yml.disabled')", "context['actual_workflow_sha256']=workflow_sha",
                     "context['actual_workflow_git_blob']=workflow['sha']"]:
        assert fragment in restore, fragment
    return {'actual_actions_run_and_attempt_api_lookup': True, 'actual_current_job_lookup': True,
            'repository_job_runner_ref_workflow_and_commit_binding': True,
            'actual_workflow_bytes_fetched_at_GITHUB_WORKFLOW_SHA': True,
            'native_token_rejection': True, 'shared_lease_fields_absent_from_active_drivers': True,
            'identity_context_rechecked_each_group_stage_and_interface_stage': True,
            'limitations': 'Source inspection of identity wiring; no live hosted identity was manufactured or exercised.'}


def verify_inputs():
    plan = data(ROOT / 'plan.json'); inv = data(ROOT / 'input_inventory.json')
    assert digest(ROOT / 'input_inventory.json') == plan['input_inventory_sha256']
    assert plan['native_targets'] == [LOCAL, MODULE]
    assert plan['group_source_sha256'] == LOCAL_SHA and plan['source_sha256'] == SOURCE_SHA
    assert plan['group_endpoint_count'] == 336 and plan['endpoint_count'] == 3122
    assert plan['remaining_input_publication_gaps'] == []
    activation = data(ROOT / 'activation.json')
    assert activation['enabled'] is False and activation['coordination_reference'] is None
    assert activation['native_targets'] == [LOCAL, MODULE]
    assert activation['sole_route'] is True
    rows = inv['required_files']; assert len(rows) == 312
    by_path = {r['path']: r for r in rows}; assert len(by_path) == 312
    for row in rows: assert_pin(row)
    for path in by_path:
        assert not any(part in path for part in ['/grouped/logs/', '/grouped/dependencies/',
            '/grouped/audits/', '/complete_interface/logs/']), path
    for module in [LOCAL, MODULE]:
        future_object = (BASE / 'grouped/lean' / Path(module.replace('.', '/'))).with_suffix('.olean')
        assert str(future_object) not in by_path
    pairs = inv['imports']; assert len(pairs) == 51
    assert pairs[LOCAL]['object'] is None and pairs[LOCAL]['status'] == 'MUST_PASS_HOSTED_GROUP_FIRST'
    assert sum(x['status'] == 'ACCEPTED_IMPORT' for x in pairs.values()) == 50
    for module, pair in pairs.items():
        for role in ['source', 'object']:
            pin = pair[role]
            if pin is None:
                assert module == LOCAL and role == 'object'
            else:
                assert all(by_path[pin['path']][k] == pin[k] for k in ['sha256', 'bytes'])
    import re
    def imports(path): return re.findall(r'^import\s+([^\s]+)\s*$', Path(path).read_text(), re.M)
    seen, standard = set(), set()
    def visit(module):
        if not module.startswith('P196.'):
            standard.add(module); return
        if module in seen: return
        assert module in pairs, module
        seen.add(module)
        for dep in imports(pairs[module]['source']['path']): visit(dep)
    for module in imports(ROOT / 'sources/SavedRup19720_19847CompleteInterface.lean.txt'): visit(module)
    assert seen == set(pairs)
    assert standard == set(inv['standard_imports'])
    assert set(inv['group113_imports']) == {PFX + x for x in ['RupComposition', 'SavedRupDirect19720', 'SavedRupRepresentatives19636_19709']}
    assert imports(ROOT / 'sources/SavedRupGroup19735_19847.lean.txt') == imports(pairs[LOCAL]['source']['path'])
    assert digest(ROOT / 'sources/SavedRupGroup19735_19847.lean.txt') == LOCAL_SHA
    assert digest(ROOT / 'sources/SavedRup19720_19847CompleteInterface.lean.txt') == SOURCE_SHA
    return plan, inv, {'inventory': identity(ROOT / 'input_inventory.json'), 'required_original_paths': 312,
                       'required_original_bytes': sum(r['bytes'] for r in rows), 'all_original_file_pins_match': True,
                       'required_inputs_disjoint_from_new_stage_objects_logs_dependencies_and_audits': True,
                       'accepted_import_pairs': 50, 'new_group_import_has_no_object': True,
                       'complete_import_graph_project_nodes': len(seen), 'complete_direct_imports': 25,
                       'first_group_accepted_imports': inv['group113_imports'],
                       'standard_imports': sorted(standard), 'dependency_recompilations': 0, 'dependency_replays': 0,
                       'origin_kinds': dict(Counter(r['origin']['kind'] for r in rows))}


def verify_origin_bytes(plan, inv):
    archive_paths = {
        'isolated113': Path('/tmp/p196-root23-isolated113-inputs/isolated113-inputs.tar.gz'),
        'peer22_v2': Path('/workspace/scratch/4afafa01ec65/checkpoint_incremental/serotine22-native22-actions19592-19719-v2-compact.tar.gz'),
        'root23_v3': Path('/tmp/p196-root23-checkpoint-v3.tar.gz'),
        'root23_v4': Path('/tmp/p196-root23-checkpoint-v4-delta/source-evidence-delta.tar.gz'),
        'supplement': Path('/tmp/p196-root23-complete-interface-supplemental-inputs/complete-interface-supplemental-inputs.tar.gz'),
    }
    artifact_paths = {
        'trace23': Path('/workspace/scratch/41adaf5a294f/restored_v13/accepted_object_archives/P196_Native22_TraceData_Kernel_PASS_51601125356.zip'),
        'coredata': Path('/workspace/scratch/41adaf5a294f/accepted_native22_inputs/P196_Native22_SharedData_Accepted_51608119836.zip'),
    }
    import re
    specifications = {**plan['checkpoints'], 'supplement': plan['supplemental_input']}
    for spec in specifications.values():
        assert re.fullmatch('[0-9a-f]{40}', spec['commit'])
        assert re.fullmatch('[0-9a-f]{40}', spec['git_blob_sha'])
        assert re.fullmatch('[0-9a-f]{64}', spec['sha256']) and spec['bytes'] > 0
        safe(spec['path'])
    for row in inv['required_files']:
        origin = row['origin']; kind = origin['kind']
        assert kind in {'tar_member', 'gzip_tar_member', 'gzip_base64_json_parts', 'json_utf8',
                        'zip_member', 'artifact_archive', 'pending_supplemental_publication'}
        if 'archive' in origin: assert origin['archive'] in plan['checkpoints']
        if 'artifact' in origin: assert origin['artifact'] in plan['artifacts']
        if 'member' in origin: safe(origin['member'])
        if 'members' in origin:
            assert origin['members'] and len(origin['members']) == len(set(origin['members']))
            for name in origin['members']: safe(name)
        if kind == 'zip_member':
            pin = inv['imports'][origin['module']][origin['role']]
            assert all(pin[k] == row[k] for k in ['path', 'sha256', 'bytes'])
            assert re.fullmatch('[0-9a-f]{64}', origin['accepted_key'])
        if kind == 'artifact_archive':
            spec = plan['artifacts'][origin['artifact']]
            assert row['sha256'] == spec['sha256'] and row['bytes'] == spec['bytes']
    publication = data(ROOT / 'supplement_publication.json')
    assert publication['commit'] == plan['supplemental_input']['commit']
    assert publication['archive_sha256'] == plan['supplemental_input']['sha256']
    assert publication['manifest_sha256'] == plan['supplemental_input']['manifest_sha256']
    assert publication['archive_blob'] == plan['supplemental_input']['git_blob_sha']
    assert publication['archive_bytes'] == plan['supplemental_input']['bytes']
    assert digest(ROOT / 'source_check.json') == '4aa72f0689d08cc5a60d465ce0c3b28f303e8d1f0fb4eaa19c28ac5b4aa815d3'
    missing = {key: str(path) for key, path in archive_paths.items() if not path.is_file()}
    if missing:
        return {'status': 'STATIC_ORIGIN_SPECIFICATIONS_VERIFIED_PRIOR_PAYLOAD_EVIDENCE_REUSED',
                'all_312_origin_specifications_structurally_bound': True,
                'all_312_origin_payloads_independently_rechecked_in_this_review': False,
                'all_312_current_original_source_object_receipt_file_pins_independently_verified': True,
                'unavailable_disposable_archive_copies': missing,
                'prior_preparation_member_check': identity(ROOT / 'source_check.json'),
                'supplemental_publication_record': identity(ROOT / 'supplement_publication.json'),
                'published_archive_specifications': specifications,
                'runtime_fail_closed_guards': ['Published commit and Git blob', 'Archive size and SHA256',
                    'Supplemental manifest SHA256', 'Every restored original file size and SHA256'],
                'limitation': 'Disposable /tmp copies vanished after original publication. Their archived-member check was not repeated or relabeled independent. No redownload or original receipt recovery performed.',
                'remote_mutations': 0, 'downloads_during_review': 0}
    return {'status': 'STATIC_ORIGIN_SPECIFICATIONS_VERIFIED', 'all_312_origin_specifications_structurally_bound': True, 'all_312_origin_payloads_independently_rechecked_in_this_review': False, 'downloads_during_review': 0}


def main():
    result = {'schema': 'p196-root23-independent-hosted-stage-input-review-v1',
              'reviewer': '/root/issue_audit/crossbatch_shapes',
              'scope': 'Stage ordering, strict gate preservation, real Actions identity, accepted packet retention, exact inherited input bindings. No mathematical proof recheck.',
              'outside_scope': ['GitHub job-level YAML context placement: parent issue_audit owns this review.',
                                'Bounded network transport/error/partial-download behavior: parent issue_audit owns this review.'],
              'native_invocations': 0, 'controller_invocations': 0, 'generator_invocations': 0,
              'workflow_dispatches': 0, 'remote_mutations': 0, 'new_Lean_acceptances': 0}
    manifest, texts, trees = verify_sources()
    result['controls_manifest'] = identity(ROOT / 'controls_manifest.json')
    result['frozen_control_count'] = len(manifest['files'])
    result['frozen_control_bytes'] = sum(p['bytes'] for p in manifest['files'].values())
    result['all_control_file_pins_verified'] = True
    result['parsed_python_sources'] = sorted(trees)
    result['controller_delta'] = verify_controller_delta(texts, trees)
    result['stages_and_retention'] = verify_stages(texts, trees)
    result['actions_identity'] = verify_identity(texts)
    plan, inv, binding = verify_inputs()
    result['input_manifest'] = binding
    result['published_origin_payloads'] = verify_origin_bytes(plan, inv)
    result['reused_prior_reviews'] = [identity(BASE / 'complete_interface/reviews/gate_wrapper_review.json'),
        identity(BASE / 'grouped/reviews/os_stack_runtime_delta_review.json'),
        identity(BASE / 'complete_interface/reviews/source_grouping_review.json'),
        identity(ROOT / 'evidence/existing_workflow_review.json')]
    result['activation'] = {'enabled': False, 'actual_workflow_installed_by_review': False,
                            'integration_readiness': 'PENDING_PARENT_YAML_CONTEXT_AND_TRANSPORT_REVIEW_AND_EXPLICIT_ROOT_ACTIVATION'}
    result['code_pins'] = {name: manifest['files'][name] for name in ['common.py', 'run_group.py', 'run_pipeline.py', 'hosted_identity.py',
        'controllers/grouped_controller_hosted.py.txt', 'controllers/complete_interface_hosted.py.txt', 'restore_inputs.py', 'workflow.yml.disabled']}
    verify_sources()
    result['status'] = 'PASS_STAGE_IDENTITY_RETENTION_AND_INPUT_BINDINGS_SOURCE_ONLY'
    result['limitations'] = ['Static source/AST/byte correspondence only; no reviewed program imported or executed.',
        'This scoped pass is not an overall hosted workflow readiness verdict.',
        'Disposable archive payload checks were not repeated after their local copies became unavailable; prior member/publication evidence is identified explicitly.',
        'No compiler, official checker, solver, restorer, generator, preflight or workflow invoked.',
        'P196 remains unresolved; this review adds no mathematical result or accepted theorem.']
    output = OUT / 'hosted_stage_input_review.json'
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': result['status'], 'report': identity(output), 'helper': identity(Path(__file__)),
                      'controls_manifest_sha256': EXPECTED_MANIFEST, 'native_invocations': 0}, indent=2))


if __name__ == '__main__':
    main()
