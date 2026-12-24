#!/usr/bin/env python3
"""Build the one reviewed source-repair overlay using only local bytes and AST checks."""
from pathlib import Path
import ast
import copy
import difflib
import hashlib
import json
import stat

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = ROOT / 'controls'
OUT = HERE / 'controls'
REPAIR = ROOT / 'source_repair'
ACTUAL = ROOT / 'actual_run51667493872/artifact'
OLD = '430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771'
NEW = '03af4f1ee39a41dfc309c9069df7563af035829800da4d4887ddae794d2a791d'
REVIEW = 'dbb7b6f3d9fdd91e0231f133e7d2f8c110dff20b9c5381b1cb7d7043576eb5a1'
FAILED_HEAD = '4b0d88bf7a5f57563233c53427da2748ae4d2b7a'
BASE_MANIFEST = '7a653b319b33173371d30e712789fbca0e60844e37deeb8b1819380c8b002b00'


def info(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def replace_once(text, old, new):
    assert text.count(old) == 1, ('Replacement occurrence count', old[:100], text.count(old))
    return text.replace(old, new, 1)


def write_exact(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert not path.is_symlink() and path.read_bytes() == data, ('Existing output differs', str(path))
    else:
        with path.open('xb') as out:
            out.write(data)


def main():
    baseline = {p.name: p.read_bytes() for p in BASE.iterdir() if p.is_file()}
    assert info(baseline['controls_manifest.json'])['sha256'] == BASE_MANIFEST
    old_manifest = json.loads(baseline['controls_manifest.json'])
    assert set(baseline) == set(old_manifest['files']) | {'controls_manifest.json'}
    for name, pin in old_manifest['files'].items():
        assert info(baseline[name]) == pin, name
    original = ACTUAL / 'sources/SavedRup19528_19591OriginalTrace.lean.txt'
    repaired = REPAIR / 'SavedRup19528_19591OriginalTrace.lean.txt'
    assert info(original.read_bytes())['sha256'] == OLD and original.stat().st_size == 620934
    assert info(repaired.read_bytes())['sha256'] == NEW and repaired.stat().st_size == 625861
    assert not repaired.is_symlink() and stat.S_ISREG(repaired.lstat().st_mode)
    review = (REPAIR / 'independent_review/final_source_review.json').read_bytes()
    assert info(review)['sha256'] == REVIEW
    review_obj = json.loads(review)
    assert review_obj['status'] == 'PASS_STATIC_SOURCE_REPAIR_REVIEW'
    assert review_obj['original_source']['sha256'] == OLD and review_obj['candidate_source']['sha256'] == NEW
    context = (ACTUAL / 'workflow_context.json').read_bytes()
    failed = (ACTUAL / 'GATE_RESULT.json').read_bytes()
    assert info(context)['sha256'] == '20289fb5470f5452530d4b7eda2bbad3515476ef26d9d28c219950e69b0e416e'
    assert info(failed)['sha256'] == '9471aa66d82f9d5f73479fb6792eba1c1e57b2f41827770a5e7fd8fe054c5767'
    assert json.loads(context)['GITHUB_SHA'] == FAILED_HEAD
    assert json.loads(context)['GITHUB_RUN_ID'] == '51667493872'
    assert json.loads(failed)['status'] == 'FAILED' and json.loads(failed)['accepted'] is False
    assert json.loads(failed)['source_sha256'] == OLD
    packet_bytes = (ACTUAL / 'original_packet_manifest.json').read_bytes()
    assert info(packet_bytes)['sha256'] == '35e27359877e0d50b90eafef25d2cba5cac638d93316b50bd25c28e884ec76dc'
    packet = json.loads(packet_bytes)
    old_plan = json.loads(baseline['plan.json'])
    assert packet['target'] == old_plan['target']

    files = dict(baseline)
    controller = baseline['check_trace_hosted.py'].decode()
    controller = replace_once(controller, OLD, NEW)
    controller = replace_once(controller, 'source.stat().st_size == 620934', 'source.stat().st_size == 625861')
    assert controller.replace(NEW, OLD).replace('source.stat().st_size == 625861', 'source.stat().st_size == 620934').encode() == baseline['check_trace_hosted.py']
    files['check_trace_hosted.py'] = controller.encode()

    wrapper = baseline['restore_inputs.py'].decode()
    wrapper = replace_once(wrapper, f"SOURCE_PIN = '{OLD}'", f"PACKET_SOURCE_PIN = '{OLD}'\nPACKET_SOURCE_BYTES = 620934\nSOURCE_PIN = '{NEW}'\nSOURCE_BYTES = 625861")
    wrapper = replace_once(wrapper,
        "    assert packet['target']['module'] == MODULE and packet['target']['source_sha256'] == SOURCE_PIN\n"
        "    assert packet['target']['endpoint_count'] == 734 and packet['target']['source_bytes'] == 620934\n",
        "    assert packet['target'] == plan['original_archive_target']\n"
        "    assert packet['target']['module'] == MODULE and packet['target']['source_sha256'] == PACKET_SOURCE_PIN\n"
        "    assert packet['target']['endpoint_count'] == 734 and packet['target']['source_bytes'] == PACKET_SOURCE_BYTES\n")
    wrapper = replace_once(wrapper,
        "    assert sha(target_source) == SOURCE_PIN and target_source.stat().st_size == 620934\n",
        "    assert not target_source.is_symlink() and stat.S_ISREG(target_source.lstat().st_mode)\n"
        "    assert sha(target_source) == PACKET_SOURCE_PIN and target_source.stat().st_size == PACKET_SOURCE_BYTES\n"
        "    assert plan['source_sha256'] == SOURCE_PIN and plan['source_bytes'] == SOURCE_BYTES\n"
        "    active = plan['target']\n"
        "    assert active['module'] == MODULE and active['endpoint_count'] == 734\n"
        "    assert active['source_sha256'] == SOURCE_PIN and active['source_bytes'] == SOURCE_BYTES\n"
        "    assert active['control_source'] == 'target_repair.lean.txt'\n"
        "    repair_source = CONTROL / safe_name(active['control_source'])\n"
        "    assert not repair_source.is_symlink() and stat.S_ISREG(repair_source.lstat().st_mode)\n"
        "    assert sha(repair_source) == SOURCE_PIN and repair_source.stat().st_size == SOURCE_BYTES\n"
        "    repair = plan['source_repair']\n"
        "    assert repair['failed_run_id'] == 51667493872\n"
        "    assert repair['failed_head_sha'] == '4b0d88bf7a5f57563233c53427da2748ae4d2b7a'\n"
        "    review_path = CONTROL / 'final_source_review.json'\n"
        "    assert not review_path.is_symlink() and stat.S_ISREG(review_path.lstat().st_mode)\n"
        "    assert sha(review_path) == repair['source_review_sha256'] == 'dbb7b6f3d9fdd91e0231f133e7d2f8c110dff20b9c5381b1cb7d7043576eb5a1'\n"
        "    review = json.loads(review_path.read_text())\n"
        "    assert review['status'] == 'PASS_STATIC_SOURCE_REPAIR_REVIEW' and review['original_run_id'] == 51667493872\n"
        "    assert review['original_source']['sha256'] == PACKET_SOURCE_PIN and review['original_source']['bytes'] == PACKET_SOURCE_BYTES\n"
        "    assert review['candidate_source']['sha256'] == SOURCE_PIN and review['candidate_source']['bytes'] == SOURCE_BYTES\n"
        "    failed_context_path = CONTROL / 'failed_workflow_context.json'\n"
        "    failed_result_path = CONTROL / 'failed_gate_result.json'\n"
        "    assert sha(failed_context_path) == repair['failed_workflow_context_sha256'] == '20289fb5470f5452530d4b7eda2bbad3515476ef26d9d28c219950e69b0e416e'\n"
        "    assert sha(failed_result_path) == repair['failed_gate_result_sha256'] == '9471aa66d82f9d5f73479fb6792eba1c1e57b2f41827770a5e7fd8fe054c5767'\n"
        "    failed_context = json.loads(failed_context_path.read_text())\n"
        "    failed_result = json.loads(failed_result_path.read_text())\n"
        "    assert failed_context['GITHUB_RUN_ID'] == '51667493872' and failed_context['GITHUB_SHA'] == repair['failed_head_sha']\n"
        "    assert failed_result['module'] == MODULE and failed_result['source_sha256'] == PACKET_SOURCE_PIN\n"
        "    assert failed_result['status'] == 'FAILED' and failed_result['accepted'] is False\n")
    wrapper = replace_once(wrapper,
        "    os.link(target_source, dest)\n",
        "    # Separate immutable source inode: never overwrite the extracted original.\n"
        "    with repair_source.open('rb') as source, dest.open('xb') as out:\n"
        "        shutil.copyfileobj(source, out, 1024 * 1024)\n"
        "    os.chmod(dest, 0o444)\n"
        "    assert not dest.is_symlink() and stat.S_ISREG(dest.lstat().st_mode)\n"
        "    assert not os.path.samefile(target_source, dest) and not os.path.samefile(repair_source, dest)\n"
        "    assert sha(target_source) == PACKET_SOURCE_PIN and target_source.stat().st_size == PACKET_SOURCE_BYTES\n"
        "    assert sha(dest) == SOURCE_PIN and dest.stat().st_size == SOURCE_BYTES\n")
    wrapper = replace_once(wrapper,
        "    shutil.copyfile(dest, source_output / (dest.name + '.txt'))\n",
        "    shutil.copyfile(dest, source_output / (dest.name + '.txt'))\n"
        "    original_output = source_output / (dest.stem + '.original430dd036.lean.txt')\n"
        "    shutil.copyfile(target_source, original_output)\n"
        "    assert sha(original_output) == PACKET_SOURCE_PIN and sha(source_output / (dest.name + '.txt')) == SOURCE_PIN\n"
        "    source_repair = {'schema': 'p196-r21-trace734-source-repair-restoration-v1',\n"
        "        'status': 'RESTORED_REVIEWED_SOURCE_REPAIR_NO_NATIVE',\n"
        "        'failed_run_id': repair['failed_run_id'], 'failed_head_sha': repair['failed_head_sha'],\n"
        "        'source_review_sha256': repair['source_review_sha256'],\n"
        "        'original_archive_target': packet['target'], 'active_target': active,\n"
        "        'original_source_output': original_output.relative_to(results).as_posix(),\n"
        "        'active_source_output': (source_output / (dest.name + '.txt')).relative_to(results).as_posix(),\n"
        "        'original_source_sha256_after_copy': sha(target_source),\n"
        "        'active_source_sha256_after_copy': sha(dest), 'same_inode': os.path.samefile(target_source, dest),\n"
        "        'candidate_manifest_role': 'UNCHANGED_ORIGINAL430DD_PROVENANCE',\n"
        "        'target_object_inherited': False, 'native_invocations': 0, 'new_acceptance': False}\n"
        "    save(results / 'source_repair.json', source_repair)\n")
    wrapper = replace_once(wrapper,
        "    summary = {'status': 'RESTORED_EXACT_ACCEPTED_INPUT_BYTES', 'input_commit': INPUT_COMMIT,\n",
        "    summary = {'status': 'RESTORED_EXACT_ACCEPTED_INPUTS_WITH_REVIEWED_SOURCE_REPAIR', 'input_commit': INPUT_COMMIT,\n")
    wrapper = replace_once(wrapper,
        "               'target_source_sha256': SOURCE_PIN, 'target_object_inherited': False,\n",
        "               'target_source_sha256': SOURCE_PIN, 'target_source_bytes': SOURCE_BYTES,\n"
        "               'original_archive_target_source_sha256': PACKET_SOURCE_PIN,\n"
        "               'original_archive_target_source_bytes': PACKET_SOURCE_BYTES,\n"
        "               'source_repair_sha256': sha(results / 'source_repair.json'),\n"
        "               'target_object_inherited': False,\n")
    files['restore_inputs.py'] = wrapper.encode()
    files['target_repair.lean.txt'] = repaired.read_bytes()
    files['final_source_review.json'] = review
    files['failed_workflow_context.json'] = context
    files['failed_gate_result.json'] = failed

    plan = copy.deepcopy(old_plan)
    plan['schema'] = 'p196-r21-one-originaltrace734-repair01-hosted-plan-v1'
    plan['source_sha256'], plan['source_bytes'] = NEW, 625861
    plan['original_archive_target'] = copy.deepcopy(old_plan['target'])
    plan['target'] = {'module': old_plan['module'], 'source_sha256': NEW, 'source_bytes': 625861,
        'control_source': 'target_repair.lean.txt',
        'control_repository_source': old_manifest['control_repository_prefix'] + '/target_repair.lean.txt',
        'endpoint_count': 734, 'endpoint_names_file': 'endpoint_names.json',
        'endpoint_names_sha256': old_plan['endpoint_names_sha256'],
        'acceptance': 'NOT_CLAIMED_NO_TARGET_OBJECT_INCLUDED'}
    plan['source_repair'] = {'status': 'SOURCE_ONLY_UNCOMPILED_PENDING_ACTUAL_REPAIRED_GATE',
        'failed_run_id': 51667493872, 'failed_head_sha': FAILED_HEAD,
        'failed_workflow_context_file': 'failed_workflow_context.json',
        'failed_workflow_context_sha256': info(context)['sha256'],
        'failed_gate_result_file': 'failed_gate_result.json',
        'failed_gate_result_sha256': info(failed)['sha256'],
        'source_review_file': 'final_source_review.json', 'source_review_sha256': REVIEW,
        'source_patch_sha256': '4f8965044b44547a19933ecc1ac91765ad8c6107fa3f5378d4d6f0a06ea4332a',
        'original_candidate_manifest_role': 'UNCHANGED_ORIGINAL430DD_PROVENANCE',
        'source_installation': 'EXCLUSIVE_BINARY_COPY_TO_NEW_REGULAR_INODE',
        'all734_statement_headers_and_proof_bodies_preserved': True,
        'new_mathematical_acceptance': False}
    files['plan.json'] = json_bytes(plan)

    permitted_plan = {'schema', 'source_sha256', 'source_bytes', 'target', 'original_archive_target', 'source_repair'}
    for key in set(old_plan) | set(plan):
        if key not in permitted_plan:
            assert old_plan[key] == plan[key], key
    assert plan['original_archive_target'] == packet['target']
    for key in ['input', 'runtime', 'limits', 'stages', 'branch', 'ownership', 'audit_sha256', 'endpoint_names_sha256']:
        assert plan[key] == old_plan[key]
    unchanged = ['audit734.lean.txt', 'endpoint_names.json', 'collect_results.py', 'launch_exact.py',
                 'workflow.yml', 'restore_runtime_materialize.py']
    for name in unchanged:
        assert files[name] == baseline[name]
    old_ast = ast.parse(baseline['restore_inputs.py'])
    new_ast = ast.parse(files['restore_inputs.py'])
    def named_nodes(tree):
        return {n.name: ast.dump(n, include_attributes=False) for n in tree.body
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}
    old_nodes, new_nodes = named_nodes(old_ast), named_nodes(new_ast)
    assert set(old_nodes) == set(new_nodes)
    assert [k for k in old_nodes if old_nodes[k] != new_nodes[k]] == ['restore_packet']
    # The original packet validation/extraction and import-pair loop stay literal-identical.
    packet_validation_start = "    assert packet['expected_import_map']['sha256'] == MAP_PIN\n"
    packet_validation_end = "    target_source = unpacked / packet['target']['archive_source']\n"
    def validation_span(text):
        return text.split(packet_validation_start, 1)[1].split(packet_validation_end, 1)[0]
    assert validation_span(baseline['restore_inputs.py'].decode()) == validation_span(wrapper)
    ast_files = []
    for name, data in files.items():
        if name.endswith('.py'):
            ast.parse(data, filename=name)
            ast_files.append(name)
    manifest = copy.deepcopy(old_manifest)
    manifest['schema'] = 'p196-r21-resumed734-repair01-frozen-controls-v1'
    manifest['source_sha256'] = NEW
    manifest['original_source_sha256'] = OLD
    manifest['source_bytes'] = 625861
    manifest['original_source_bytes'] = 620934
    manifest['files'] = {name: info(data) for name, data in sorted(files.items()) if name != 'controls_manifest.json'}
    files['controls_manifest.json'] = json_bytes(manifest)

    for name, data in files.items():
        write_exact(OUT / name, data)
    (OUT / 'target_repair.lean.txt').chmod(0o444)
    assert not (OUT / 'target_repair.lean.txt').samefile(repaired)
    diffs = {}
    for name in ['check_trace_hosted.py', 'restore_inputs.py', 'plan.json', 'controls_manifest.json']:
        patch = ''.join(difflib.unified_diff(baseline[name].decode().splitlines(True),
            files[name].decode().splitlines(True), fromfile='frozen430dd_controls/' + name,
            tofile='repair01_controls/' + name, n=3)).encode()
        write_exact(HERE / 'diffs' / (name + '.diff'), patch)
        diffs[name + '.diff'] = info(patch)
    record = {'schema': 'p196-r21-repair01-controls-static-check-v1',
        'status': 'PASS_LOCAL_BYTE_AND_AST_CHECKS_UNLAUNCHED',
        'baseline_controls_manifest_sha256': BASE_MANIFEST,
        'controls_manifest': info(files['controls_manifest.json']),
        'all_control_files': {name: info(data) for name, data in sorted(files.items())},
        'diffs': diffs, 'builder': info(Path(__file__).read_bytes()),
        'original_source_sha256': OLD, 'active_source_sha256': NEW,
        'source_review_sha256': REVIEW, 'original_failed_run_id': 51667493872,
        'original_failed_head_sha': FAILED_HEAD,
        'controller_changes': ['EXACT_SOURCE', 'source byte length assertion'],
        'wrapper_changed_functions': ['restore_packet'],
        'wrapper_unchanged_original_packet_validation_span': True,
        'unchanged_control_files': unchanged,
        'unchanged_plan_fields': sorted(set(old_plan) - permitted_plan),
        'original_archive_target_exactly_equals_packet_target': True,
        'wrapper_uses_exclusive_source_copy_not_hardlink': True,
        'wrapper_rechecks_original_source_after_copy': True,
        'wrapper_saves_both_source_files_and_source_repair_record': True,
        'original_candidate_manifest_preserved': True,
        'python_ast_parsed_files': ast_files, 'gate_controller_or_wrapper_execution': False,
        'native_invocations': 0, 'network_calls': 0, 'remote_writes': 0,
        'new_mathematical_acceptance': False, 'target_objects_present': [],
        'qualification': 'Source and AST review only. The hosted compile, same-object replay and imported734 audit have not been run for this repair.'}
    write_exact(HERE / 'STATIC_CHECK.json', json_bytes(record))
    assert {p.name: p.read_bytes() for p in BASE.iterdir() if p.is_file()} == baseline
    assert info(original.read_bytes())['sha256'] == OLD
    print(json.dumps({'controls': str(OUT), 'manifest': info(files['controls_manifest.json']),
        'static_check': info((HERE / 'STATIC_CHECK.json').read_bytes()),
        'file_count': len(files), 'total_control_bytes': sum(map(len, files.values()))}, sort_keys=True))


if __name__ == '__main__':
    main()
