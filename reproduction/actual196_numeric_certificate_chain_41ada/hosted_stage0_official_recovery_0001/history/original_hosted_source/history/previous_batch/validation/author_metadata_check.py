#!/usr/bin/env python3
"""Author metadata validation only: never loads or evaluates any subject source."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/tmp/p196_numeric_completeness_batch_41ada')
PACKET = ROOT / 'inert_packet_0002'
checks = []

def check(ok, label):
    checks.append({'label': label, 'pass': bool(ok)})
    if not ok:
        raise AssertionError(label)

def ident(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def read(path):
    return json.loads((PACKET / path).read_bytes())

def raw(path):
    return (PACKET / path).read_text()

def spans(text):
    lines = text.splitlines(keepends=True)
    result = {}
    for i, line in enumerate(lines):
        match = re.match(r'^(?:def|class) ([A-Za-z_][A-Za-z_0-9]*)', line)
        if not match:
            continue
        j = i + 1
        while j < len(lines):
            if lines[j].strip() and not lines[j][0].isspace() and not lines[j].startswith('#'):
                break
            j += 1
        result[match.group(1)] = ''.join(lines[i:j]).rstrip() + '\n'
    return result

def path_key(path):
    return path if path.startswith('/') else '/workspace/scratch/41adaf5a294f/' + path

report = {'schema': 'p196-numeric-certificate-chain-author-source-metadata-validation-v1',
          'status': 'RUNNING_METADATA_ONLY', 'subject_calls': 0, 'ast_calls': 0,
          'renderer_calls': 0, 'runtime_calls': 0, 'compiler_calls': 0,
          'checker_calls': 0, 'old_proof_calls': 0, 'original_intake_calls': 0,
          'activation_calls': 0, 'numeric_full_acceptance_bound': False,
          'independent_review': False, 'runtime_actual_binding_authorized': False}
try:
    manifest = read('source_manifest.json')
    plan = read('plan.unbound.json')
    report['validated_plan'] = ident((PACKET / 'plan.unbound.json').read_bytes())
    report['validated_manifest'] = ident((PACKET / 'source_manifest.json').read_bytes())
    manifest_rows = {r['path']: r for r in manifest['files']}
    actual_paths = {str(p.relative_to(PACKET)) for p in PACKET.rglob('*') if p.is_file()}
    check(len(manifest_rows) == len(manifest['files']), 'Unique source manifest paths')
    check(set(manifest_rows) | {'source_manifest.json'} == actual_paths, 'Complete exact source manifest')
    for path, row in manifest_rows.items():
        value = ident((PACKET / path).read_bytes())
        for key in value:
            check(row[key] == value[key], 'Manifest ' + key + ': ' + path)
    frozen = {r['path']: r for r in plan['frozen_source_files']}
    check(len(frozen) == len(plan['frozen_source_files']), 'Unique frozen inert source paths')
    check(set(frozen) == actual_paths - {'source_manifest.json','plan.unbound.json'}, 'Every renderer input frozen')
    for path, row in frozen.items():
        check(all(row[k] == manifest_rows[path][k] for k in ['sha256','bytes','git_blob']), 'Frozen source identity: ' + path)

    operations = replacements = 0
    unchanged = []
    derived = []
    for path in sorted((PACKET / 'derivations').glob('*.json')):
        d = json.loads(path.read_text())
        if d['schema'] != 'p196-exact-source-literal-derivation-v1':
            continue
        before = raw(d['parent_path'])
        value = before
        check(ident(before) == d['parent'], 'Original derivation identity: ' + d['output_path'])
        for n, edit in enumerate(d['operations']):
            label = d['output_path'] + ':' + str(n)
            check(ident(value)['sha256'] == edit['before_sha256'], 'Forward prior digest ' + label)
            check(value.count(edit['old']) == edit['count'], 'Exact literal count ' + label)
            starts = [m.start() for m in re.finditer(re.escape(edit['old']), value)]
            check(starts == edit['positions'], 'Exact source positions ' + label)
            value = value.replace(edit['old'], edit['new'])
            check(ident(value)['sha256'] == edit['after_sha256'], 'Forward result digest ' + label)
        check(value == raw(d['output_path']) and ident(value) == d['output'], 'Complete exact forward ' + d['output_path'])
        inverse = value
        for edit in reversed(d['operations']):
            for at in reversed(edit['result_positions']):
                check(inverse[at:at + len(edit['new'])] == edit['new'], 'Inverse positional literal ' + d['output_path'])
                inverse = inverse[:at] + edit['old'] + inverse[at + len(edit['new']):]
        check(inverse == before, 'Complete exact inverse ' + d['output_path'])
        check(d['operation_count'] == len(d['operations']), 'Exact operation count ' + d['output_path'])
        check(d['replacement_count'] == sum(e['count'] for e in d['operations']), 'Exact substitution count ' + d['output_path'])
        operations += d['operation_count']
        replacements += d['replacement_count']
        derived.append(d['output_path'])
        parent_spans, current_spans = spans(before), spans(value)
        for name in sorted(set(parent_spans) & set(current_spans)):
            if parent_spans[name] == current_spans[name]:
                unchanged.append({'path': d['output_path'], 'function': name, **ident(current_spans[name])})
    check(len(derived) == 10, 'Exactly ten operational source derivatives')
    check(operations == 156 and replacements == 229, 'Exact aggregate operations and replacements')

    names = ['ProfileCompactCertificateCompleteness','ProfileCheckedNumericCharacterization']
    counts = [3,1]
    numeric = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'
    check(plan['module_count'] == 2 and plan['endpoint_count'] == 4, 'Only two modules/four endpoints')
    check([s['name'] for s in plan['stages']] == names, 'Exact ordered stage names')
    check([s['endpoint_count'] for s in plan['stages']] == counts, 'Exact endpoint counts')
    check([s['accepted_dependency_count'] for s in plan['stages']] == [86,87], 'Exact accepted dependency counts')
    check([s['closure_count'] for s in plan['stages']] == [87,88], 'Exact target closure counts')
    for i, stage in enumerate(plan['stages']):
        text = raw('sources/' + stage['name'] + '.lean.txt')
        check(ident(text)['sha256'] == stage['source_sha256'] and ident(text)['bytes'] == stage['source_bytes'], 'Exact new source: ' + stage['name'])
        direct = [m.group(1).strip() for m in re.finditer(r'^import (P196\.[A-Za-z0-9_.]+)\s*$', text, re.M)]
        expected = [numeric if i == 0 else plan['stages'][i-1]['module']]
        check(direct == expected == stage['direct_p196_imports'], 'Only actual topological direct import: ' + stage['name'])
        check(len(stage['endpoints']) == counts[i], 'Actual endpoint array size: ' + stage['name'])
        for endpoint in stage['endpoints']:
            check(bool(re.search(r'\btheorem\s+' + re.escape(endpoint) + r'\b', text)), 'Endpoint appears in unchanged source: ' + endpoint)
        review = read(stage['source_review']['path'])
        check(review['source_sha256'] == stage['source_sha256'], 'Existing source/API review binds exact source')
        check(review['endpoint_count'] == counts[i], 'Existing source/API review endpoint count')
        check(stage['source_review']['status'] == review['status'], 'Exact source review status')
        for key in ['actual_compile_receipt','actual_object','actual_official_receipt','actual_invocation','actual_stage_verification']:
            check(stage[key] is None, 'Future stage evidence unbound: ' + stage['name'] + ':' + key)
        for suffix, field in [('compile_new_module.py.template','compile_template_sha256'),('run_first_replay.py.template','official_template_sha256')]:
            check(ident(raw('templates/' + stage['name'] + '/' + suffix))['sha256'] == stage[field], 'Exact stage template pin: ' + suffix)
        wrapper = raw('templates/' + stage['name'] + '/run_first_replay.py.template')
        check("inventory['accepted_dependency_modules'] == " + str(86+i) in wrapper, 'Official exact dependency count')
        check("inventory['prospective_total_module_closure'] == " + str(87+i) in wrapper, 'Official exact closure count')
        check('len(protected_files) == ' + str(172+2*i) in wrapper, 'Official exact imported source/object key count')
        check('extend_original_scope(inherited, ' + str(i) + ')' in wrapper, 'Official exact current predecessor index')
        check('require_official_authorization(' + str(i) + ', plan,' in wrapper, 'Official exact authorization index')
        check(stage['namespace'] in wrapper and stage['source_sha256'] in wrapper, 'Official exact namespace and source')

    for key in ['actual_numeric_acceptance','base_binding_sha256','base_inventory_sha256','base_execution_inputs_sha256','requirements_sha256','restorer_sha256','base_protected_paths','base_distinct_payloads','actual_run_id','actual_job_id','actual_source_commit','actual_artifact','independent_execution_review','actual_primary_schema']:
        check(plan[key] is None, 'No invented actual plan binding: ' + key)
    check(plan['first_compile_seconds'] == 60 and plan['max_compile_seconds'] == 1200, 'Original strict and maximum compile limits')
    check(plan['compile_threads'] == 1 and plan['compile_stack_kib'] == 262144 and plan['warning_as_error'] is True, 'Original strict flags')
    check(plan['address_space_limit_bytes'] == 8589934592 and plan['official_timeout_per_step_seconds'] == 1200, 'Original memory/official limits')
    check(plan['runtime_restore_limit'] == plan['same_object_replays_per_stage'] == 1, 'Single fresh runtime and single replay per stage')
    pin_files = {'binding_guard_sha256':'batch_binding.py','renderer_sha256':'binding/render_bound_batch.js',
                 'coordinator_template_sha256':'templates/run_fixed_batch.py.template','restorer_template_sha256':'templates/restore_inputs.py.template',
                 'workflow_sha256':'workflow.yml.draft','diagnostic_sha256':'print_retained_diagnostics.py','helper_sha256':'replay_owned_module.py',
                 'known_85_inventory_sha256':'reference/known_85_import_inventory.json','known_2340_inputs_sha256':'reference/known_2340_official_execution_inputs.json',
                 'original_requirements_sha256':'reference/known_2340_official_requirements.json'}
    for key, path in pin_files.items():
        check(plan[key] == ident((PACKET/path).read_bytes())['sha256'], 'Every named plan digest: ' + key)
    check(plan['helper_sha256'] == '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c', 'Unchanged accepted official helper')

    inventory = read('reference/known_85_import_inventory.json')
    check(inventory['accepted_dependency_modules'] == len(inventory['modules']) == 85, 'Actual 85 accepted predecessor import rows')
    check(inventory['source_sha256'] == '396c21e61a45a61dd83653d2dac86168980e19267f67b09e250a467e86b42848' and inventory['source_bytes'] == 12883, 'Correct repaired Numeric source header retained')
    by_module = {r['module']: r for r in inventory['modules']}
    check(len(by_module) == 85 and numeric not in by_module, 'No prospective Numeric target already accepted in known inventory')
    requirements = read('reference/known_2340_official_requirements.json')
    check(requirements['required_paths'] == len(requirements['destinations']) == 2340, 'All 2340 reviewed original restoration destinations retained')
    check(requirements['distinct_payloads'] == len(requirements['contents']) == 1372, 'All 1372 reviewed original payload locators retained')
    rows = {r['path']: r for r in requirements['destinations']}
    check(len(rows) == 2340, 'Unique predecessor restoration destinations')
    for row in rows.values():
        content = requirements['contents'][row['content_key']]
        check(row['sha256'] == row['content_key'] == content['sha256'] and row['bytes'] == content['bytes'], 'Exact predecessor content binding: ' + row['path'])
    snap = read('reference/known_2340_official_execution_inputs.json')
    check(snap['protected_files'] == [{k:r[k] for k in ['path','sha256','bytes']} for r in requirements['destinations']], 'Exact source-only snapshot of predecessor destinations')
    check(snap['numeric_full_acceptance'] is None, 'Prepared predecessor scope never labelled full acceptance')
    for row in inventory['modules']:
        for kind in ['source','object']:
            path = path_key(row[kind])
            check(path in rows and rows[path]['sha256'] == row[kind+'_sha256'] and rows[path]['bytes'] == row[kind+'_bytes'], 'Actual accepted pair retained: ' + row['module'] + ':' + kind)
    compile_record = read('reference/numeric_original_compile_receipt.json')
    check(compile_record['status'] == 'COMPILER_SUCCESS' and compile_record['returncode'] == 0, 'Only genuine original Numeric strict success retained')
    check(compile_record['protected_inputs_before'] == compile_record['protected_inputs_after'], 'Original Numeric strict protection equality')
    for path, pin in compile_record['protected_inputs_before'].items():
        check(path_key(path) in rows and rows[path_key(path)]['sha256'] == pin, 'Every original Numeric compile protection retained: ' + path)
    strict = read('reference/numeric_original_strict_acceptance.json')
    check(strict['object']['sha256'] == 'bd8bd67c01460d02da556ec74a62217d0aa3c2eb12c2f52b75d347c13bd3ed77' and strict['object']['bytes'] == 391976, 'Genuine fixed original Numeric object')
    check(strict['full_kernel_acceptance'] is False and strict['official_kernel_replays'] == 0, 'Historical strict review remains strict-only')
    guard, renderer = raw('batch_binding.py'), raw('binding/render_bound_batch.js')
    check('stages:2,endpoints:4,old_import_compiles:0,old_proof_replays:0,' in renderer, 'Correct current renderer return counts')
    check('stages:3,endpoints:11,' not in renderer, 'No stale parent renderer result caption')
    check('require_official_authorization' in guard and "'not_an_independent_review': True" in guard, 'Exact generated authorization remains non-independent')
    for value in [strict['object']['sha256'], strict['compile_receipt']['sha256'], strict['source']['sha256'], ident((PACKET/'reference/numeric_original_strict_acceptance.json').read_bytes())['sha256']]:
        check(value in guard and value in renderer, 'Both binding boundaries pin genuine prior strict identity: ' + value)
    coord = raw('templates/run_fixed_batch.py.template')
    check('for index in range(2):' in coord and 'for index in range(3):' not in coord, 'Only fixed two-stage execution loop')
    check(coord.index('certificate = verify_stage(') < coord.index('previous.append(certificate)'), 'No predecessor availability before actual compile/replay/audit success')
    check("'no_automatic_retry': True" in coord and "'successful_stages_must_never_repeat': True" in coord, 'Failure stops before later stages without repeating success')
    check('not (gate / \'invocations\').exists()' in coord and 'not (gate / \'transport_kernel_verification\').exists()' in coord, 'Fresh official helper histories required')
    check("'source_recompile': False" in coord and "'old_import_replays': 0" in coord, 'No accepted source/proof repetition')
    printer = raw('print_retained_diagnostics.py')
    check(repr(tuple(names)) in printer, 'Only two fixed stdout stage role expansions')
    check('2 * 1024 * 1024' in printer or '2 << 20' in printer, 'Retained per-file diagnostic bound')
    check('8 * 1024 * 1024' in printer or '8 << 20' in printer, 'Retained total diagnostic bound')
    workflow = raw('workflow.yml.draft')
    check('contents: read' in workflow and 'actions: read' in workflow, 'Read-only workflow permissions')
    check('always()' in workflow and 'upload-artifact' in workflow, 'Original complete evidence always retained')
    contract = read('binding_contract.unbound.json')
    check(contract['root_authorization_status'] == 'PASS_FIXED_NUMERIC_CERTIFICATE_CHAIN_SOURCE_AND_EXECUTION_BOUNDARY', 'Separate future Root authorization required')
    check(contract['actual_full_primary'] is None and contract['actual_root_independent_acceptance'] is None, 'Actual Numeric acceptance deliberately unresolved')
    check(contract['stage_future_objects'] == contract['stage_future_receipts'] == [None,None], 'Both new object and receipt slots unbound')
    check('strict_acceptance' in contract['required_original_roles'] and 'strict_acceptance' in contract['required_renderer_inputs'], 'Original strict acceptance retained in both binding interfaces')
    report.update(status='PASS_AUTHOR_SOURCE_METADATA_ONLY', source_files=len(actual_paths),
        derivations=len(derived), operations=operations, replacements=replacements,
        unchanged_function_blocks=len(unchanged), unchanged_functions=unchanged,
        fixed_modules=names, endpoint_counts=counts, stage_imports=[86,87], stage_closures=[87,88],
        inherited_prepared_paths=2340, inherited_payloads=1372,
        known_accepted_imports=85, required_actual_base_imports=86)
except BaseException as error:
    report.update(status='FAIL_AUTHOR_SOURCE_METADATA_ONLY', error_class=type(error).__name__, error=str(error))
finally:
    report['checks'] = checks
    report['check_count'] = len(checks)
    report['checks_passed'] = sum(c['pass'] for c in checks)
    report['checks_failed'] = sum(not c['pass'] for c in checks)
    destination = ROOT / 'author_validation_0001.json'
    assert not destination.exists()
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['checks','unchanged_functions']}, indent=2))
