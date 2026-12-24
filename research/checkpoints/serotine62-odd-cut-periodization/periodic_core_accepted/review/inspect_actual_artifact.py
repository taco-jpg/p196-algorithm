#!/usr/bin/env python3
"""Inspect only the frozen three-consumer run; no Lean, checker, network or ref action."""
from datetime import datetime
from pathlib import Path, PurePosixPath
import gzip
import hashlib
import json
import re
import sys
import zipfile

COMMIT = '084957e594ce9c2badfc2e85b574f01dc388042b'
PIN_HASH = '716bfb78cfb39c25e11ab2f285f114c2e5805fb0568aa33880cf823154c0a80b'
CONTROLLER_HASH = '715f821defe04fba94b7806b0add6508298517ac9009c91b413a008a736d1a76'
NATIVE_HASH = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
WORKFLOW_HASH = 'e7b8003051ef2dcc93ebe30a29bb1e68be9819736a8f5bcfa3892c0835a935c2'
PREFIX = 'P196.UniformSixRelaxationProbe.'
MODULES = [PREFIX+x for x in ['PeriodicObservedCore','PeriodicFourthCheckerCore','ClosedTwelvePhysicalCore']]
SOURCE_PINS = dict(zip(MODULES, [
    (8294,'48f3a8cd23f7c388cfe3a260e3047c7920725bc935863e3ba19be3ff85fdeb17'),
    (2716,'bd4cdb0d16c9af424c5e7ba356b61b63895132590768fdae17289eadd531e8dc'),
    (5376,'9b20783416e067f6b7e063c034b58707a9abe4903581a3fb0904c35ffbca4348')]))
ENDPOINTS = {m:[m.removeprefix('P196.')+'.'+n for n in ns] for m,ns in zip(MODULES,[
    ['coherent_twelve_periodic_triple','coherent_twelve_in_saved_core','coherent_ge_twelve_in_saved_core',
     'coherent_twenty_in_saved_core','coherent_every_horizon_in_saved_core'],
    ['check_in_saved_core','check_false_of_outside_core'],
    ['coherent_closed_twelve_in_saved_core','fields_closed_twelve_in_saved_core']])}
STAGES = ['strict_compile','official_same_object_replay','imported_endpoint_audit']
LIMITS = {'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
ALLOWED_AXIOMS = {'propext','Classical.choice','Quot.sound'}


def require(value, message):
    if not value:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def parse_axioms(text):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    require(not pattern.sub('',text).strip(), 'Unrecognized raw axiom output')
    result = {}
    for match in pattern.finditer(text):
        require(match[1] not in result, 'Duplicate endpoint axiom output')
        result[match[1]] = [x.strip() for x in (match[2] or '').split(',') if x.strip()]
    return result


def passed_stage(z, step, stage, module):
    raw = z.read('logs/'+step['label']+'.log')
    require(stage['status'] == stage['native_status'] == step['status'] == 'PASSED' and
            stage['process_started'] is True and stage['exit_code'] == step['exit_code'] == 0 and
            stage['log_sha256'] == step['log_sha256'] == sha(raw) and
            not stage['wall_timeout'] and not step['wall_timeout'] and
            step['child_reaped'] is True and step['child_wait_attempted'] is True and
            step['process_group_cleanup_attempted'] is True and
            not step['control_errors'] and not step['cleanup_errors'],
            'A claimed accepted stage did not pass and reap: '+step['label'])
    require(step['limits'] == LIMITS and isinstance(step['pid'],int) and step['pid'] > 0 and
            datetime.fromisoformat(step['started_at_utc']) <= datetime.fromisoformat(step['finished_at_utc']),
            'Actual stage controls or timestamps differ')
    env, command = step['environment'], step['command']
    require(env['LEAN_NUM_THREADS'] == env['KERNEL_REPLAY_JOBS'] == env['KERNEL_REPLAY_BATCH_SIZE'] == '1',
            'Actual native concurrency differs')
    if step['label'].endswith('official_same_object_replay'):
        require(len(command) == 2 and command[-1] == module and command[0].endswith('/lean4checker'),
                'Replay did not name exactly the claimed new module')
    else:
        require('-j1' in command and '-DwarningAsError=true' in command,
                'Compiler or imported audit was not strict and serial')
    return raw


def verify_module(z, row, record, steps, index):
    module = row['module']
    short = module.split('.')[-1]
    require(record['module'] == module and record['expected_endpoints'] == row['endpoints'] == ENDPOINTS[module] and
            record['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED' and
            record['stage'] == 'complete' and record['prior_completed_modules'] == MODULES[:index],
            'Accepted module scope, order or status differs')
    require(all(record[k] is True for k in [
        'verified','same_object','source_unchanged','dependency_bytes_unchanged',
        'source_present_at_exit','object_present_at_exit']), 'Missing actual accepted-module fact')
    source_member = 'target_sources/'+module.replace('.','/')+'.lean'
    object_member = 'target_objects/'+module.replace('.','/')+'.olean'
    source, obj = z.read(source_member), z.read(object_member)
    require(source == z.read('frozen_packet/'+row['source_file']) and
            (len(source),sha(source)) == SOURCE_PINS[module] and
            sha(source) == row['source_sha256'] == record['source_sha256'] == record['source_at_exit']['sha256'] and
            len(source) == row['source_bytes'] == record['source_at_exit']['bytes'],
            'Accepted source is not the exact frozen declaration/proof')
    object_hash = sha(obj)
    require(len(obj) > 0 and object_hash == record['object_sha256_before_replay'] ==
            record['object_sha256_after_replay'] == record['object_sha256_after_audit'] ==
            record['object_at_exit']['sha256'] and
            len(obj) == record['object_bytes'] == record['object_at_exit']['bytes'],
            'Emitted, compiled, replayed and audited objects differ')
    require(record['source_at_exit']['artifact'] == source_member and
            record['object_at_exit']['artifact'] == object_member, 'Wrong emitted member binding')
    audit = ('import '+module+'\n'+''.join('#print axioms '+name+'\n' for name in ENDPOINTS[module])).encode()
    require(z.read('frozen_packet/'+row['audit_file']) == audit and sha(audit) == row['audit_sha256'],
            'Imported audit is not the exact endpoint axiom-print file')
    require([row['namespace']+'.'+x for x in re.findall(r'^#print axioms (\S+)$',source.decode(),re.M)] ==
            ENDPOINTS[module], 'Source axiom-print endpoints differ')
    findings, stage_evidence = {}, []
    for name in STAGES:
        stage = record['stages'][name]
        expected_label = str(index+1).zfill(2)+'_'+short+'_'+name
        require(stage['native_label'] == expected_label, 'Wrong actual stage label/order')
        step = steps[expected_label]
        raw = passed_stage(z,step,stage,module)
        if name != 'official_same_object_replay':
            findings[name] = parse_axioms(raw.decode())
            require(set(findings[name]) == set(ENDPOINTS[module]) and
                    all(set(xs) <= ALLOWED_AXIOMS for xs in findings[name].values()),
                    'Unexpected imported/source axiom dependency')
        stage_evidence.append({k:step[k] for k in [
            'label','exit_code','log_sha256','started_at_utc','finished_at_utc','child_reaped','limits']})
    require(findings['strict_compile'] == findings['imported_endpoint_audit'] == record['imported_axioms'],
            'Actual source and imported axiom findings differ')
    return {'module':module,'verified':True,'endpoints':ENDPOINTS[module],
            'source_sha256':sha(source),'source_bytes':len(source),
            'object_sha256':object_hash,'object_bytes':len(obj),
            'source_member':source_member,'object_member':object_member,
            'source_axioms':findings['strict_compile'],'imported_axioms':findings['imported_endpoint_audit'],
            'actual_stages':stage_evidence}


def main():
    require(len(sys.argv) == 5, 'Usage: inspector ZIP EXPECTED_RUN EXPECTED_ZIP_SHA256 EXPECTED_ZIP_BYTES')
    archive = Path(sys.argv[1])
    expected_run, expected_hash, expected_bytes = int(sys.argv[2]),sys.argv[3],int(sys.argv[4])
    require(expected_run > 0 and re.fullmatch('[0-9a-f]{64}',expected_hash) and expected_bytes > 0,
            'Exact actual artifact identity is required')
    blob = archive.read_bytes()
    require(len(blob) == expected_bytes and sha(blob) == expected_hash, 'Actual downloaded artifact differs')
    evidence = {'schema':'p196-three-periodic-consumers-actual-artifact-intake-v1',
                'archive_bytes':len(blob),'archive_sha256':sha(blob),'native_calls':0,
                'new_replay_performed':False,'source_control_mutations':0,'accepted_modules':[],
                'accepted_endpoints_by_inspection':0,
                'imported_audit_scope':'Exact endpoint axiom prints; types separately bound by frozen source/API reviews and strict compilation'}
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), 'Duplicate original ZIP members')
        for name in names:
            pth = PurePosixPath(name)
            mode = z.getinfo(name).external_attr >> 16
            require(not pth.is_absolute() and '..' not in pth.parts and '\\' not in name and
                    (mode & 0o170000) != 0o120000, 'Unsafe original ZIP member')
        raw = z.read('receipt.json')
        r = json.loads(raw)
        require(int(r['workflow_run']) == expected_run and int(r['workflow_attempt']) == 1 and
                r['workflow_commit'] == COMMIT and r['pins_sha256'] == PIN_HASH and
                r['runner_sha256'] == CONTROLLER_HASH and r['reviewed_native_controller_sha256'] == NATIVE_HASH,
                'Actual run or frozen controls differ')
        require(r['target_modules'] == MODULES and r['dependency_compilations'] == r['dependency_replays'] == 0,
                'Wrong new target scope or repeated accepted proof work')
        evidence.update(receipt_sha256=sha(raw),receipt_bytes=len(raw),workflow_run=r['workflow_run'],
                        workflow_commit=r['workflow_commit'],actual_overall_status=r['status'],
                        actual_global_endpoint_count=r['accepted_endpoint_count'])
        steps = {s['label']:s for s in r['steps']}
        require(len(steps) == len(r['steps']), 'Duplicate native stage labels')
        evidence['actual_logs'] = {}
        for label, step in steps.items():
            member = 'logs/'+label+'.log'
            if member in names:
                data = z.read(member)
                if 'log_sha256' in step:
                    require(sha(data) == step['log_sha256'], 'Actual native log hash differs')
                evidence['actual_logs'][member] = {'bytes':len(data),'sha256':sha(data),'text':data.decode()}
        require([m['module'] for m in r['modules']] == MODULES[:len(r['modules'])] and len(r['modules']) <= 3,
                'Attempted modules are not an ordered frozen prefix')
        if 'pins.json' not in names:
            require(not r['completed_modules'] and not r['modules'] and r['accepted_endpoint_count'] == 0,
                    'An acceptance lacks the actual frozen packet')
            evidence.update(status='EARLY_TERMINATION_NO_ACCEPTANCE',error=r.get('error'),phase=r.get('phase'),
                            actual_steps=r['steps'],completed_modules=[])
            print(json.dumps(evidence,indent=2,sort_keys=True))
            return
        pin_raw = z.read('pins.json')
        require(sha(pin_raw) == PIN_HASH, 'Actual released pins bytes differ')
        p = json.loads(pin_raw)
        require(p['preparation_hold'] is False and p['module_count'] == 3 and p['endpoint_count'] == 9 and
                [x['module'] for x in p['modules']] == MODULES, 'Wrong actual released scope')
        for file, expected in p['prepared_files'].items():
            require(sha(z.read('frozen_packet/'+file)) == expected, 'Frozen packet member changed: '+file)
        require(sha(z.read('frozen_packet/controller.py')) == CONTROLLER_HASH and
                sha(z.read('frozen_packet/reviewed_runner.py')) == NATIVE_HASH and
                sha(z.read('frozen_packet/serotine62-periodic-observed-core.yml.txt')) == WORKFLOW_HASH,
                'Actual native controls or workflow differ')
        manifest = json.loads(gzip.decompress(z.read('frozen_packet/dependency_manifest.json.gz')))
        require(len(manifest['dependencies']) == 391 and manifest['targets'] == p['modules'],
                'Frozen accepted dependency closure differs')
        for index, record in enumerate(r['modules']):
            row = p['modules'][index]
            module_raw = z.read('module_receipts/'+row['module'].split('.')[-1]+'.json')
            require(json.loads(module_raw) == record, 'Master and separate module receipts differ')
            if record.get('verified') is True and record.get('status') == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED':
                verified = verify_module(z,row,record,steps,index)
                verified['module_receipt_sha256'] = sha(module_raw)
                evidence['accepted_modules'].append(verified)
            else:
                require(index == len(r['modules'])-1, 'A later module ran after an unverified predecessor')
                emitted = {}
                for kind in ['source','object']:
                    if record.get(kind+'_present_at_exit'):
                        info = record[kind+'_at_exit']
                        data = z.read(info['artifact'])
                        require(sha(data) == info['sha256'] and len(data) == info['bytes'],
                                'Partial emitted bytes differ from their actual receipt')
                        emitted[kind] = {'member':info['artifact'],'bytes':len(data),'sha256':sha(data),
                                         'accepted_by_inspection':False}
                evidence['unfinished_module'] = {'actual_receipt':record,'module_receipt_sha256':sha(module_raw),
                                                 'actual_emitted_files':emitted}
        completed = [x['module'] for x in evidence['accepted_modules']]
        require(completed == MODULES[:len(completed)] == r['completed_modules'],
                'Verified prefix differs from the actual completed prefix')
        evidence['accepted_endpoints_by_inspection'] = sum(len(x['endpoints']) for x in evidence['accepted_modules'])
        evidence['not_verified_modules'] = MODULES[len(completed):]
        evidence['completed_modules'] = completed
        if completed:
            require(r['verified_dependency_pairs'] == r['restored_dependency_pairs'] == 391 and
                    r['complete_source_closure_count'] == 394 and r['accepted_dependency_tree_materialized'] is True and
                    r['source_preflight_passed'] is True, 'The full accepted context was not actually restored')
            reuse = r['accepted_proof_reuse']
            require({k:reuse[k] for k in ['coherent','rank_old','rank_new_original_acceptances','tailbridge','fourth_six','fourth_old']} ==
                    {'coherent':128,'rank_old':55,'rank_new_original_acceptances':199,'tailbridge':1,'fourth_six':6,'fourth_old':2} and
                    reuse['dependency_compilations'] == reuse['dependency_replays'] == 0 and
                    reuse['original_receipts_rewritten'] is False and reuse['historical_old_two_imported_audits_fabricated'] is False,
                    'Original391 accepted-pair reuse changed')
            version = steps['runtime_identity']
            require(version['status'] == 'PASSED' and version['exit_code'] == 0 and version['child_reaped'] is True and
                    not version['wall_timeout'] and not version['control_errors'] and not version['cleanup_errors'] and
                    z.read('logs/runtime_identity.log').decode().strip() == p['compiler_version'] and
                    r['runtime_reuse']['compiler_sha256'] == p['runtime']['compiler_sha256'] and
                    r['runtime_reuse']['checker_sha256'] == p['runtime']['checker_sha256'],
                    'Actual original runtime identity differs')
            evidence['accepted_dependency_reuse'] = reuse
            evidence['dependency_archival_qualifications'] = r.get('dependency_reuse',{})
        if len(completed) == 3:
            require(r['status'] == 'THREE_PERIODIC_CONSUMERS_NINE_ENDPOINTS_PASSED' and
                    r['all_target_endpoints_verified'] is True and r['accepted_endpoint_count'] == 9 and
                    r['target_compilations'] == r['target_replays'] == r['imported_audits'] == 3 and
                    r['native_processes_started'] == len(r['steps']) == 10 and r['dependency_bytes_unchanged'] is True,
                    'Original aggregate success does not match all nine accepted endpoints')
            evidence['status'] = 'ACTUAL_THREE_MODULES_NINE_ENDPOINTS_VERIFIED'
        elif completed:
            evidence['status'] = 'ACTUAL_VERIFIED_PREFIX_PRESERVED_LATER_WORK_NOT_ACCEPTED'
        else:
            evidence['status'] = 'ACTUAL_ATTEMPT_NO_ACCEPTED_NEW_MODULE'
        require(r['canonical_whole_project_pass'] is False and r['p196_proved_or_disproved'] is False,
                'Unexpected whole-project or P196 claim')
        evidence.update(original_pins_sha256=sha(pin_raw),actual_steps=r['steps'],
                        actual_error=r.get('error'),actual_phase=r.get('phase'),
                        overall_status_preserved=True,p196_proved_or_disproved=False)
    print(json.dumps(evidence,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
