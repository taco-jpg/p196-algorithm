#!/usr/bin/env python3
"""Independent post hoc inspection of repaired candidate81e577; never executes Lean."""
from datetime import datetime
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import sys
import zipfile

MODULE = 'P196.UniformSixRelaxationProbe.ReturnedFifthPhysicalSeparation'
ENDPOINTS = [
    'UniformSixRelaxationProbe.ReturnedFifthPhysicalSeparation.observed_wb_not_physical',
    'UniformSixRelaxationProbe.ReturnedFifthPhysicalSeparation.coherent_fifth_without_physical_match']
SOURCE_HASH = '52ad0c8503a712008c25624b67c184fc3410f2dfa2bae0ef1c5c81cdd399a106'
PIN_HASH = 'bc0388df372d2edc56b278cc13f7c470f1cb5917a8fb0e0f8f9b2fae224ed793'
CONTROLLER_HASH = '8ad7fdefbef1223fdf260575c80706ebfb019766eb77e6fb0cba6ca7e4a16446'
NATIVE_HASH = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
WORKFLOW_HASH = '622a66f9be649e9419d8506da26447df9c9c9311021d4a4f77b66f80a8d3a44d'
COMMIT = '81e577f4c998b1077a9364a5296a9f75f1d2a239'
LIMITS = {'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}


def require(value, message):
    if not value:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def parse_axioms(text):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    require(not pattern.sub('', text).strip(), 'Unrecognized raw axiom output')
    result = {}
    for match in pattern.finditer(text):
        require(match[1] not in result, 'Duplicate endpoint in raw axiom output')
        result[match[1]] = [part.strip() for part in (match[2] or '').split(',') if part.strip()]
    return result


def main():
    archive = Path(sys.argv[1])
    blob = archive.read_bytes()
    require(len(blob) == 4266936 and sha(blob) == '6f010e9912e26c4454fc5db751c759a495635732c264346121fe569f44328fe8',
            'Exact original repaired-run artifact required')
    evidence = {'archive_bytes':len(blob),'archive_sha256':sha(blob),'native_calls':0,
                'new_replay_performed':False,'source_control_mutations':0}
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), 'Duplicate ZIP members')
        for name in names:
            p = PurePosixPath(name)
            mode = z.getinfo(name).external_attr >> 16
            require(not p.is_absolute() and '..' not in p.parts and '\\' not in name and
                    (mode & 0o170000) != 0o120000, 'Unsafe or symlink ZIP member')
        evidence['zip_member_count'] = len(names)
        raw_receipt = z.read('receipt.json')
        r = json.loads(raw_receipt)
        evidence.update(receipt_sha256=sha(raw_receipt),original_status=r['status'],
                        workflow_run=r.get('workflow_run'),workflow_commit=r.get('workflow_commit'))
        require(int(r['workflow_run']) == 51668098733 and int(r['workflow_attempt']) == 1 and
                r['workflow_commit'] == COMMIT, 'Wrong original execution')
        require(r['pins_sha256'] == PIN_HASH and r['runner_sha256'] == CONTROLLER_HASH and
                r['reviewed_native_controller_sha256'] == NATIVE_HASH, 'Wrong release control identity')
        all_logs = {}
        for step in r['steps']:
            name = 'logs/' + step['label'] + '.log'
            raw = z.read(name)
            require(sha(raw) == step['log_sha256'], 'Raw step log hash mismatch')
            all_logs[name] = {'bytes':len(raw),'sha256':sha(raw),'text':raw.decode()}
        evidence['actual_logs'] = all_logs
        require(r['status'] == 'ONE_SEPARATION_TARGET_TWO_ENDPOINTS_PASSED',
                'This exact repaired attempt lacks a complete success receipt; no acceptance')
        pin_raw = z.read('pins.json')
        require(sha(pin_raw) == PIN_HASH, 'Original pins bytes differ')
        p = json.loads(pin_raw)
        require(p['preparation_hold'] is False and p['module_count'] == 1 and p['endpoint_count'] == 2,
                'Wrong released target scope')
        require(sha(z.read('frozen_packet/controller.py')) == CONTROLLER_HASH and
                sha(z.read('frozen_packet/reviewed_runner.py')) == NATIVE_HASH and
                sha(z.read('frozen_packet/workflow.yml.txt')) == WORKFLOW_HASH,
                'Wrong actual frozen controls')
        for name, expected in p['prepared_files'].items():
            require(sha(z.read('frozen_packet/' + name)) == expected, 'Frozen input changed: '+name)
        require(r['completed_modules'] == r['target_modules'] == [MODULE] and
                len(r['modules']) == 1 and r['all_target_endpoints_verified'] is True and
                r['accepted_endpoint_count'] == 2 and r['target_compilations'] == r['target_replays'] ==
                r['imported_audits'] == 1 and r['native_processes_started'] == len(r['steps']) == 4,
                'Wrong actual completed-stage or endpoint counts')
        require(r['dependency_compilations'] == r['dependency_replays'] == 0 and
                r['verified_dependency_pairs'] == 135 and r['complete_source_closure_count'] == 136 and
                r['dependency_bytes_unchanged'] is True, 'Dependency closure or reuse changed')
        require(r['canonical_whole_project_pass'] is False and r['p196_proved_or_disproved'] is False,
                'Unwarranted global claim')
        row = p['modules'][0]
        record = r['modules'][0]
        module_raw = z.read('module_receipts/ReturnedFifthPhysicalSeparation.json')
        require(json.loads(module_raw) == record and record['module'] == MODULE and
                record['stage'] == 'complete' and
                record['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED',
                'Separate/master module receipt or final stage disagrees')
        require(all(record[k] is True for k in [
            'verified','same_object','source_unchanged','dependency_bytes_unchanged',
            'source_present_at_exit','object_present_at_exit']), 'Missing actual verification fact')
        source_member = 'target_sources/' + MODULE.replace('.','/') + '.lean'
        object_member = 'target_objects/' + MODULE.replace('.','/') + '.olean'
        source = z.read(source_member)
        obj = z.read(object_member)
        require(source == z.read('frozen_packet/' + row['source_file']) and
                sha(source) == SOURCE_HASH == row['source_sha256'] == record['source_sha256'] ==
                record['source_at_exit']['sha256'] and
                len(source) == row['source_bytes'] == record['source_at_exit']['bytes'] == 4573,
                'Actual original source differs')
        object_hash = sha(obj)
        require(object_hash == record['object_sha256_before_replay'] == record['object_sha256_after_replay'] ==
                record['object_sha256_after_audit'] == record['object_at_exit']['sha256'] and
                len(obj) == record['object_bytes'] == record['object_at_exit']['bytes'],
                'The emitted object differs from the compiled/replayed/audited object')
        require(record['object_at_exit']['artifact'] == object_member and
                record['source_at_exit']['artifact'] == source_member, 'Wrong emitted member binding')
        require([n for n in names if n.startswith('target_objects/')] == [object_member],
                'Unexpected target objects')
        require(record['expected_endpoints'] == row['endpoints'] == ENDPOINTS,
                'Wrong two public endpoints')
        audit = 'import ' + MODULE + '\n\n' + ''.join('#print axioms '+name+'\n' for name in ENDPOINTS)
        audit_bytes = z.read('frozen_packet/' + row['audit_file'])
        require(audit_bytes.decode() == audit and sha(audit_bytes) == row['audit_sha256'],
                'The independent audit is not the original import-only two-endpoint file')
        source_prints = re.findall(r'^#print axioms (\S+)$',source.decode(),re.M)
        require([row['namespace']+'.'+name for name in source_prints] == ENDPOINTS,
                'Wrong source axiom-print endpoints')
        steps = {s['label']:s for s in r['steps']}
        require(len(steps) == 4, 'Duplicate stage labels')
        findings = {}
        stage_evidence = []
        for stage_name in ['strict_compile','official_same_object_replay','imported_endpoint_audit']:
            stage = record['stages'][stage_name]
            step = steps[stage['native_label']]
            raw_log = z.read('logs/'+step['label']+'.log')
            require(stage['status'] == stage['native_status'] == step['status'] == 'PASSED' and
                    stage['process_started'] is True and stage['exit_code'] == step['exit_code'] == 0 and
                    stage['log_sha256'] == step['log_sha256'] == sha(raw_log) and
                    not stage['wall_timeout'] and not step['wall_timeout'] and
                    step['child_reaped'] is True and step['child_wait_attempted'] is True and
                    step['process_group_cleanup_attempted'] is True and
                    not step['control_errors'] and not step['cleanup_errors'],
                    'An original stage did not fully pass or reap')
            require(step['limits'] == LIMITS and isinstance(step['pid'],int) and step['pid']>0 and
                    datetime.fromisoformat(step['started_at_utc']) <=
                    datetime.fromisoformat(step['finished_at_utc']), 'Invalid actual stage controls/timestamps')
            env,command = step['environment'],step['command']
            require(env['LEAN_NUM_THREADS'] == env['KERNEL_REPLAY_JOBS'] ==
                    env['KERNEL_REPLAY_BATCH_SIZE'] == '1', 'Wrong native concurrency controls')
            if stage_name == 'official_same_object_replay':
                require(len(command)==2 and command[-1] == MODULE and
                        command[0].endswith('/lean4checker'), 'Replay did not name the exact module')
            else:
                require('-j1' in command and '-DwarningAsError=true' in command,
                        'Compilation/audit was not strict and serial')
                findings[stage_name] = parse_axioms(raw_log.decode())
                require(set(findings[stage_name]) == set(ENDPOINTS) and
                        all(set(xs) <= {'propext','Classical.choice','Quot.sound'}
                            for xs in findings[stage_name].values()), 'Unexpected axiom dependency')
            stage_evidence.append({'stage':stage_name,'label':step['label'],'exit_code':step['exit_code'],
                'started_at_utc':step['started_at_utc'],'finished_at_utc':step['finished_at_utc'],
                'log_sha256':sha(raw_log),'child_reaped':step['child_reaped'],'limits':step['limits']})
        require(findings['strict_compile'] == findings['imported_endpoint_audit'] == record['imported_axioms'],
                'Source and imported axiom results differ')
        version = z.read('logs/runtime_identity.log').decode().strip()
        require(version == p['compiler_version'] and
                r['runtime_reuse']['compiler_sha256'] == p['runtime']['compiler_sha256'] and
                r['runtime_reuse']['checker_sha256'] == p['runtime']['checker_sha256'],
                'Official runtime identity differs')
        version_step = steps['runtime_identity']
        require(version_step['status'] == 'PASSED' and version_step['exit_code'] == 0 and
                version_step['child_reaped'] is True and not version_step['wall_timeout'] and
                not version_step['control_errors'] and not version_step['cleanup_errors'],
                'Actual runtime identity did not complete cleanly')
        prior = r['reviewed_failed_attempt']
        require(prior['artifact'] == p['reviewed_failed_attempt']['artifact'] and
                prior['overall_status'] == 'FAILED' and prior['accepted_endpoints'] == 0 and
                prior['object_present'] is False and prior['original_full_artifact_verified'] is True and
                prior['original_receipts_rewritten'] is False and prior['prior_attempt_replayed'] is False,
                'Exact reviewed first failure was not preserved')
        coherent, gap = r['dependency_reuse'], r['gap_dependency_reuse']
        require(coherent['dependency_pairs'] == 128 and coherent['compilations'] == coherent['official_replays'] == 0 and
                coherent['original_receipts_rewritten'] is False and coherent['new_dependency_acceptance_claimed'] is False and
                gap['pairs'] == 4 and gap['new_compilations'] == gap['new_replays'] == 0 and
                gap['original_receipts_rewritten'] is False,
                'Original128/four-Gap reuse differs')
        transport = r['archive_transport']
        require(transport['archive_sha256'] == p['accepted_archive']['sha256'] and
                transport['part_count'] == 35 and transport['existing_chunks_reused'] is True and
                transport['chunks_republished'] is False and transport['source_objects_rebuilt'] is False,
                'Original accepted archive transport changed')
        reuse = r['accepted_fifth_dependency_reuse']
        require(reuse['nested_overall_status'] == 'FAILED' and len(reuse['pairs'])==3 and
                [x['endpoints'] for x in reuse['pairs']] == [8,3,5],
                'Inherited acceptance scope or historical failure changed')
        require(reuse['compilations'] == reuse['replays'] == reuse['new_audits'] == 0 and
                reuse['original_receipts_rewritten'] is False and
                reuse['artifact'] == p['pending_fifth_acceptance']['artifact'],
                'Accepted three-pair reuse is not exact and passive')
        accepted = {row['module']:row for row in p['pending_fifth_acceptance']['modules']}
        require(set(accepted) == {row['module'] for row in reuse['pairs']},
                'Wrong three reused accepted modules')
        for pair in reuse['pairs']:
            row = accepted[pair['module']]
            require(pair['source_sha256'] == row['accepted_source_sha256'] and
                    pair['object_sha256'] == row['accepted_object_sha256'] and
                    pair['endpoints'] == len(row['endpoints']),
                    'An accepted source/object/endpoint identity changed')
        evidence.update(status='ACTUAL_REPAIRED_SOURCE_SAME_OBJECT_TWO_IMPORTED_AXIOM_AUDITS_VERIFIED',
            original_pins_sha256=sha(pin_raw),module_receipt_sha256=sha(module_raw),
            source_sha256=sha(source),source_bytes=len(source),
            object_sha256=object_hash,object_bytes=len(obj),
            source_member=source_member,object_member=object_member,
            source_axioms=findings['strict_compile'],imported_axioms=findings['imported_endpoint_audit'],
            actual_stages=stage_evidence,dependency_pairs=135,
            dependency_compilations=0,dependency_replays=0,
            original_nested_failure_preserved=True,
            original_first_separation_failure_preserved=True,
            imported_audit_scope='Exact two imported axiom prints; types separately bound by frozen source/API review and strict compilation',
            original_dependency_reuse={'coherent':coherent,'gap':gap,'fifth':reuse,'archive':transport},
            p196_proved_or_disproved=False)
    print(json.dumps(evidence,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
