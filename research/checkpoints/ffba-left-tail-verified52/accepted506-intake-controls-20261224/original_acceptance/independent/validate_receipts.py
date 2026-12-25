#!/usr/bin/env python3
"""Independent original36 receipt/ZIP/source comparison; no proof execution."""
from pathlib import Path
import hashlib
import json
import re
import time
import traceback
import zipfile

ROOT = Path('/workspace/scratch/ffba608bf883')
BASE = ROOT / 'p196-runtime/original36'
OUT = BASE / 'independent_receipt_review'
SOURCE = ROOT / 'provenance/completion36_assembly/frozen'
RECEIPTS = ROOT / 'p196-runtime/root35/original36_receipts'
ROOT_ACCEPTANCE = ROOT / 'p196-runtime/root35/original36_acceptance'
checks = []
reads = []

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def check(name, condition, detail=None):
    checks.append({'check': name, 'passed': bool(condition), 'detail': detail})
    if not condition:
        raise AssertionError(name)

def get(path):
    return json.loads(path.read_bytes())

def core_tuple(row):
    return {k: row[k] for k in ('module', 'source_sha256', 'object_sha256', 'imports')}

def run():
    core501_path = ROOT / 'p196-runtime/accepted501-preparation/frozen/accepted501_core.json'
    core506_path = ROOT_ACCEPTANCE / 'accepted506_core.json'
    prior = get(core501_path)
    current = get(core506_path)
    check('exact_prior_core_pin', sha(core501_path.read_bytes()) == '794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77')
    check('exact_root506_core_pin', sha(core506_path.read_bytes()) == 'cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57')
    check('prior501_length', len(prior['pairs']) == 501)
    check('current506_exact_ordered_prefix', current['pairs'][:501] == prior['pairs'] and len(current['pairs']) == 506)
    check('unique_prior_modules', len({r['module'] for r in prior['pairs']}) == 501)
    manifest = get(SOURCE / 'manifest.json')
    registry = get(SOURCE / 'registry.json')['Completion36']
    gate = get(RECEIPTS / 'new_target_gate/receipt.json')
    intake = get(RECEIPTS / 'intake.json')
    extraction = get(ROOT / 'p196-runtime/root35/original36_receipt_extraction.json')
    custody = get(BASE / 'custody_validation.json')
    check('original_identity', extraction['original_run'] == 51818078399 and extraction['original_job'] == 160198367334 and extraction['attempt'] == 1 and extraction['head'] == 'e93ebf8f64f29fc8703b26f482e685a881cb9adc')
    check('custody_full_crc_and_library_saved', custody['full_crc_checked'] and custody['library_save']['library_file_id'] == 'libfile_38e690b023d0819195f89c1ae5e00c2e' and custody['github_download_calls'] == 1)
    check('gate_hash_bound', sha((RECEIPTS / 'new_target_gate/receipt.json').read_bytes()) == extraction['gate_sha256'] == '089ed8565bcc1be7507d16f4af4c8c7661e47c16afd892f6550922797ddacd94')
    check('whole_gate_remains_failed', gate['status'] == 'FAILED_INDIVIDUAL_RESULTS_PRESERVED' and gate['p196_decided'] is False)
    check('native_intake_exact501_zero_old_execution', intake['status'] == 'EXACT501_REUSED_ZERO_PROOF_EXECUTION' and intake['reused_pair_count'] == 501 and intake['accepted_source_compilations'] == intake['accepted_object_replays'] == 0)
    check('intake_core_identity', intake['observed_core_sha256'] == sha(core501_path.read_bytes()))
    check('native_gate_old_pairs_preserved', gate['accepted_object_pairs_unchanged'] == 501 and gate['accepted_dependency_compilations_in_this_gate'] == gate['accepted_dependency_replays'] == 0)
    check('registered_source_count', manifest['new_module_count'] == 24 and manifest['endpoint_audit_count'] == 61)
    check('registered_target_order', registry['modules'] == gate['requested_new_modules'] == [x['module'] for x in manifest['targets']] == [x['module'] for x in gate['targets']])
    check('registered_endpoint_order', registry['endpoints'] == [ep for x in manifest['targets'] for ep in x['endpoints']])
    source_by_module = {x['module']: x for x in manifest['targets']}
    known = {x['module'] for x in prior['pairs']}
    check('targets_exclude_every_prior501_module', not known.intersection(source_by_module))
    new_pairs = []
    statuses = {'PASSED': [], 'FAILED_NOT_ACCEPTED': [], 'BLOCKED_MISSING_ACCEPTED_IMPORTS': []}
    audit_total = 0
    receipt_count = 0
    new_object_reads = 0
    with zipfile.ZipFile(BASE / 'P196_Completion36_Original_51818078399.zip') as archive:
        names = set(archive.namelist())
        def read(name, kind='text'):
            check('safe_selected_path:' + name, name in names and not name.startswith('/') and '..' not in Path(name).parts)
            info = archive.getinfo(name)
            check('selected_member_not_encrypted:' + name, not info.flag_bits & 1)
            raw = archive.read(name)
            reads.append({'path': name, 'kind': kind, 'bytes': len(raw), 'sha256': sha(raw)})
            return raw
        for frame in extraction['exact_receipt_frames']:
            raw = (RECEIPTS / frame['path']).read_bytes()
            check('local_original_frame_pin:' + frame['path'], len(raw) == frame['bytes'] and sha(raw) == frame['sha256'])
            check('same_zip_original_frame_bytes:' + frame['path'], read(frame['path']) == raw)
        check('all_twelve_original_receipt_frames', len(extraction['exact_receipt_frames']) == 12)
        accepted_raw = (OUT / 'accepted501.json').read_bytes()
        plan_raw = (OUT / 'plan.json').read_bytes()
        check('exact_original_prior_manifest_pin', sha(accepted_raw) == intake['accepted_manifest_sha256'] == 'ce622c7eaa980c6d953e6d0e8d8702cd9bc1c1d133c0e3b48d6e10b2bdd8d8b7')
        check('exact_original_plan_pin', sha(plan_raw) == gate['plan_sha256'] == '542ea8012006e042b3aa2bd6c01b4fd47b7997b3c7435c67569208e5e961d2d7')
        accepted = json.loads(accepted_raw)
        plan = json.loads(plan_raw)
        check('all_original501_manifest_tuples_exact', [core_tuple(x) for x in accepted] == prior['pairs'])
        check('all_original501_plan_tuples_exact', [core_tuple(x) for x in plan['accepted']] == prior['pairs'])
        check('plan_sources_match_frozen24', plan['new_targets'] == manifest['targets'])
        check('plan_source_context_pins', plan['target_manifest_sha256'] == sha((SOURCE / 'manifest.json').read_bytes()) and plan['registry_sha256'] == sha((SOURCE / 'registry.json').read_bytes()))
        check('plan_has_no_old_proof_actions', plan['accepted_source_compilations'] == plan['accepted_object_replays'] == 0 and plan['accepted_to_restore'] == [])
        check('gate_intake_same_receipt', gate['intake_receipt_sha256'] == plan['intake_receipt_sha256'] == sha((RECEIPTS / 'intake.json').read_bytes()))
        check('original_plan_root_work_relationship', plan['root'] == plan['work'].rstrip('/') + '/lean')
        prefix = plan['work'].rstrip('/') + '/'
        def relative(path):
            check('receipt_path_under_original_root:' + path, path.startswith(prefix))
            return path[len(prefix):]
        for target in gate['targets']:
            module = target['module']; expected = source_by_module[module]
            status = target['status']; check('known_status:' + module, status in statuses)
            statuses[status].append(module)
            raw = (SOURCE / expected['source_path']).read_bytes()
            check('frozen_source_sha_size:' + module, len(raw) == expected['source_utf8_bytes'] and sha(raw) == expected['source_sha256'] == target['source_sha256'])
            check('same_zip_complete_target_source:' + module, read('lean/' + expected['target_source_path']) == raw)
            imports = re.findall(r'^import\s+(\S+)\s*$', raw.decode('utf-8'), flags=re.M)
            check('exact_declared_imports:' + module, imports == expected['imports'])
            check('exact_registered_endpoints:' + module, target['endpoints'] == expected['endpoints'] and all(registry['endpoint_modules'][ep] == module for ep in target['endpoints']))
            missing = [m for m in imports if m.startswith('P196.') and m not in known]
            if status == 'BLOCKED_MISSING_ACCEPTED_IMPORTS':
                check('blocked_for_actual_prior_missing_imports:' + module, target['missing_imports'] == missing and missing != [])
                check('blocked_has_no_builder_credit:' + module, 'builder_receipt' not in target and 'object_sha256' not in target)
                continue
            check('attempted_targets_have_accepted_dependencies:' + module, missing == [])
            receipt_rel = relative(target['builder_receipt'])
            builder_raw = (RECEIPTS / receipt_rel).read_bytes()
            check('builder_matches_exact_gate_hash:' + module, sha(builder_raw) == target['builder_receipt_sha256'])
            builder = json.loads(builder_raw); receipt_count += 1
            check('builder_source_identity:' + module, builder['module'] == module and builder['source_sha256'] == target['source_sha256'])
            check('original_source_snapshot:' + module, read(relative(builder['source_snapshot'])) == raw)
            check('original_pinned_native_tools:' + module, builder['lean_sha256'] == intake['lean_sha256'] and builder['checker_sha256'] == intake['checker_sha256'])
            for step in builder['steps']:
                check('original_step_log_sha:' + module + ':' + step['name'], sha(read(relative(step['log']))) == step['log_sha256'])
            if status == 'FAILED_NOT_ACCEPTED':
                check('failed_builder_has_no_success_credit:' + module, builder['passed'] is False and any(s['exit_code'] != 0 for s in builder['steps']))
                check('failed_not_in_new_core:' + module, module not in {x['module'] for x in current['pairs'][501:]})
                continue
            check('passed_builder_strict_same_source_object:' + module, builder['passed'] is True and builder['source_unchanged'] is True and builder['axiom_audit_passed'] is True and builder['olean_sha256'] == target['object_sha256'])
            check('passed_compile_and_official_replay:' + module, [s['name'] for s in builder['steps']] == ['compile','official_kernel_replay'] and all(s['exit_code'] == 0 for s in builder['steps']))
            object_rel = 'lean/' + expected['target_source_path'][:-5] + '.olean'
            check('new_original_object_bytes_match_receipt:' + module, sha(read(object_rel, 'new_original_object_hash_only')) == target['object_sha256'])
            new_object_reads += 1
            audit = target['imported_endpoint_audit']
            check('same_object_imported_audit_success:' + module, audit['exit_code'] == 0 and audit['error_class'] is None)
            check('imported_audit_log_sha:' + module, sha(read(relative(audit['log']))) == audit['log_sha256'])
            check('all_declared_imported_axioms_exact:' + module, set(builder['axioms']) == set(target['endpoints']) == set(target['imported_endpoint_axioms']))
            for ep in target['endpoints']:
                check('registered_endpoint_axiom_inventory:' + ep, builder['axioms'][ep] == target['imported_endpoint_axioms'][ep] and set(builder['axioms'][ep]) <= {'propext','Classical.choice','Quot.sound'})
            audit_total += len(target['endpoints'])
            new_pairs.append({'module':module,'source_sha256':target['source_sha256'],'object_sha256':target['object_sha256'],'imports':imports})
            known.add(module)
    check('exact_original_partition', [len(statuses[x]) for x in statuses] == [5,2,17])
    check('exact_imported_audit_count', audit_total == gate['endpoint_audits_checked'] == 13)
    check('exact_new_object_count', new_object_reads == gate['new_objects_checked'] == 5)
    check('exact_original_builder_count', receipt_count == 7)
    check('failed_and_blocked_lists_preserved', statuses['FAILED_NOT_ACCEPTED'] == gate['failed_modules'] and statuses['BLOCKED_MISSING_ACCEPTED_IMPORTS'] == gate['blocked_modules'])
    check('root506_extension_exact', current['pairs'] == prior['pairs'] + new_pairs)
    check('new_modules_unique_and_old_unmodified', len(known) == 506)
    (OUT / 'accepted_new5.json').write_text(json.dumps(new_pairs,indent=2)+'\n')
    (OUT / 'accepted506_core.json').write_bytes(core506_path.read_bytes())
    return {'schema':'p196-original36-independent-receipt-review/v1','status':'PASS_EXACT_ORIGINAL_RECEIPTS_SOURCES_NEW_OBJECTS_AND_506_EXTENSION','original_run':51818078399,'original_job':160198367334,'attempt':1,'head':'e93ebf8f64f29fc8703b26f482e685a881cb9adc','artifact_id':17860712870,'artifact_sha256':custody['sha256'],'artifact_bytes':custody['bytes'],'original_full_receipts':12,'builder_receipts':7,'passed':5,'failed':2,'blocked':17,'imported_endpoint_audits':13,'accepted_prefix':501,'accepted_total':506,'whole_original_gate_passed':False,'p196_decided':False,'accepted506_core_sha256':sha(core506_path.read_bytes()),'original_job_log_refetches':0,'original_job_log_reads_by_reviewer':0,'github_archive_transfers_by_custodian':1,'proof_compilations':0,'official_checker_calls':0,'full_intake_calls':0,'numeric_queries':0,'new_object_members_hashed':5,'prior501_object_members_reread':0,'scope_note':'The native exact501 reuse receipt and every prior ordered tuple are verified; prior accepted object bytes are not redundantly rehashed here. Five original new object bytes and all 24 target sources are hashed against the exact preserved original receipts. No executable artifact is invoked.','custody_validation_sha256':sha((BASE/'custody_validation.json').read_bytes()),'frozen_source_manifest_sha256':sha((SOURCE/'manifest.json').read_bytes()),'frozen_registry_sha256':sha((SOURCE/'registry.json').read_bytes()),'original_receipt_extraction_sha256':sha((ROOT/'p196-runtime/root35/original36_receipt_extraction.json').read_bytes())}

if __name__ == '__main__':
    start=time.monotonic();error=None;report=None
    try:
        report=run()
    except BaseException as exc:
        error={'type':type(exc).__name__,'message':str(exc),'traceback':traceback.format_exc()}
    (OUT/'checks.json').write_text(json.dumps(checks,indent=2)+'\n')
    (OUT/'archive_reads.json').write_text(json.dumps(reads,indent=2)+'\n')
    execution={'status':'PASS' if error is None else 'FAILED_VALIDATION','seconds':time.monotonic()-start,'checks':len(checks),'passed_checks':sum(c['passed'] for c in checks),'error':error,'validator_sha256':sha(Path(__file__).read_bytes()),'proof_calls':0,'network_calls':0,'process_calls':0}
    (OUT/'execution.json').write_text(json.dumps(execution,indent=2)+'\n')
    if report is not None:
        report.update(check_count=len(checks),checks_sha256=sha((OUT/'checks.json').read_bytes()),archive_reads_sha256=sha((OUT/'archive_reads.json').read_bytes()),execution_sha256=sha((OUT/'execution.json').read_bytes()),validator_sha256=execution['validator_sha256'])
        (OUT/'review.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(execution))
    if error:raise SystemExit(1)
