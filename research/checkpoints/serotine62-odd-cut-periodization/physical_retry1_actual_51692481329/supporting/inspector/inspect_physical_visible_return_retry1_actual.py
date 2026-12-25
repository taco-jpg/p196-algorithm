#!/usr/bin/env python3
"""Inspect the selective physical two-target retry artifact; data only, no proof action."""
from datetime import datetime
from pathlib import Path, PurePosixPath
import gzip
import hashlib
import io
import json
import re
import sys
import zipfile

REVIEWED_HELD_PIN_SHA256 = '1882492b15394723697b448dfa0b9aff88e0a3d4d78e3317c93ed7559f77286e'
HELD_PIN_CANONICAL_HASH = '203553e8c604da7633cbb7b8056b99107ee604a43fe9f41be766118e9af88897'
HELD_SOURCE_CHECKPOINT = None
CONTROLLER_HASH = '8df85d00443a7b34f1b4ee721657370c0096cd4573dc00bbc94b904376f4ad7d'
NATIVE_HASH = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
WORKFLOW_HASH = '80a13a772fd91dc4b99e6c6e49aefa3d7f45ee03ab5da55d0ef1cfc6e3d5e24f'
PREFIX = 'P196.UniformSixRelaxationProbe.'
MODULES = ['P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore', 'P196.UniformSixRelaxationProbe.StationaryThreeReturnControl']
SOURCE_PINS = {'P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore': (3252, 'b98493d6adb350c21397402680963a1a83d8c74eed39c9fe6b2c5bdf183acd6f'), 'P196.UniformSixRelaxationProbe.StationaryThreeReturnControl': (1539, 'bb7aab106b7c5b15ad665cfe7f403a1a060af928378548d1ad3faa5ecdfa169a')}
AUDIT_PINS = {'P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore': (2171, 'd6bb00b10a56266399020287fcd3417513ceb4e5f79bbbfff6fde873ff2e21ae'), 'P196.UniformSixRelaxationProbe.StationaryThreeReturnControl': (1170, 'fd78a82e0c5a7091150ec65ee98fc22e6fc514dccff2002dac71b7cf9753679e')}
ENDPOINTS = {'P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore': ['UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore.fields_four_visible_return_in_saved_core'], 'P196.UniformSixRelaxationProbe.StationaryThreeReturnControl': ['UniformSixRelaxationProbe.StationaryThreeReturnControl.three_return_without_quotient_return']}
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
    audit = z.read('frozen_packet/'+row['audit_file'])
    require((len(audit),sha(audit)) == AUDIT_PINS[module] and
            sha(audit) == row['audit_sha256'] == record['imported_audit_source_sha256'] and
            record['imported_full_type_assertions'] is True and
            record['imported_type_assertion_count'] == len(ENDPOINTS[module]),
            'Actual imported audit is not the exact complete intended-type assertion file')
    require(re.findall(r'^import (\S+)$',audit.decode(),re.M) == [module] and
            re.findall(r'^#print axioms (\S+)$',audit.decode(),re.M) == ENDPOINTS[module],
            'Imported full-type audit names the wrong module or endpoints')
    intended = json.loads(z.read('frozen_packet/intended_types.json'))['modules'][module]
    require(intended['source_sha256'] == row['source_sha256'] and
            intended['audit_sha256'] == sha(audit) and intended['independently_reviewed'] is True and
            [x['endpoint'] for x in intended['assertions']] == ENDPOINTS[module],
            'Complete intended types are not bound to the exact source and endpoints')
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
            'imported_full_type_assertions':True,'imported_type_assertion_count':len(ENDPOINTS[module]),
            'imported_audit_sha256':sha(audit),'imported_audit_bytes':len(audit),
            'source_axioms':findings['strict_compile'],'imported_axioms':findings['imported_endpoint_audit'],
            'actual_stages':stage_evidence}


def verify_original_physical_prefix(z, receipt):
    """Read original acceptance bytes; never grant fresh target credit."""
    raw = z.read('frozen_packet/physical_prefix_transport.json')
    require(sha(raw) == 'c31294a02ff6babe2c769a18fc75ce6ae680259881d1f71fea5a08b13059f367',
            'Original physical-prefix transport changed')
    transport = json.loads(raw)
    require(transport['checkpoint_commit'] == 'cee780ed7289616c1d7bf46c2266a13455c11c29' and
            transport['native_calls'] == 0 and not transport['original_receipts_rewritten'], 'Original prefix provenance')
    def frozen(spec):
        data = z.read('frozen_packet/'+spec['file'])
        require(len(data) == spec['bytes'] and sha(data) == spec['sha256'] and
                hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == spec['git_blob'],
                'Copied original evidence differs')
        return data
    handoff_raw = frozen(transport['original_handoff'])
    require(sha(handoff_raw) == 'feb53977a2552207e7d08fcd7c67d34e802f04007c170520c7f416456721dccd',
            'Original accepted-prefix handoff differs')
    handoff = json.loads(handoff_raw)
    original = {role:frozen(spec) for role,spec in transport['original_failure']['files'].items()}
    require(len(original['zip']) == 2822890 and sha(original['zip']) ==
            'a2d0ec742bd05091bb2f6b72b6e9cd5f7cbd7277b9d90764c039a8650a26b24d', 'Exact original failed ZIP')
    master = json.loads(original['master'])
    prefix = [PREFIX+'PhysicalThreeTailStep',PREFIX+'PhysicalThreeVisibleReturnCore']
    require(master['status'] == handoff['original_master_status'] == 'FAILED' and
            master['accepted_endpoint_count'] == handoff['original_master_aggregate_accepted_count'] == 0 and
            master['workflow_run'] == '51689239710' and master['workflow_attempt'] == '1' and
            master['workflow_commit'] == 'b0276b14769035f254ccaa1211caadb32c28a1e0' and
            master['completed_modules'] == prefix and 'dependency_bytes_unchanged' not in master,
            'Successful per-module prefix remains inside the original FAILED aggregate')
    rows, checked = [], 0
    with zipfile.ZipFile(io.BytesIO(original['zip'])) as old:
        entries = old.infolist(); names = [x.filename for x in entries]
        require(len(names) == len(set(names)) == 144 and
                all(not x.is_dir() and not PurePosixPath(x.filename).is_absolute() and
                    '..' not in PurePosixPath(x.filename).parts and '\\' not in x.filename and
                    ((x.external_attr >> 16) & 0o170000) in {0,0o100000} for x in entries), 'Original144 regular members')
        require(old.read('receipt.json') == original['master'] and old.read('pins.json') == original['pins'],
                'Original raw master and pins differ')
        require([x['dependency']['module'] for x in transport['module_transports']] == prefix, 'Exactly two old inputs')
        for item in transport['module_transports']:
            row = item['dependency']; module = row['module']; short = module.split('.')[-1]
            target = next(x for x in master['modules'] if x['module'] == module)
            members = {'source':'target_sources/'+module.replace('.','/')+'.lean',
                       'object':'target_objects/'+module.replace('.','/')+'.olean','master':'receipt.json','pins':'pins.json',
                       'module_receipt':'module_receipts/'+short+'.json',
                       'audit_source':'frozen_packet/audits/'+short+'ImportedAudit.lean.txt'}
            for stage,role in [('strict_compile','compile_log'),('official_same_object_replay','replay_log'),
                               ('imported_endpoint_audit','audit_log')]:
                members[role] = 'logs/'+target['stages'][stage]['native_label']+'.log'
            require(set(item['files']) == set(members), 'All nine original roles per input')
            data = {role:frozen(spec) for role,spec in item['files'].items()}
            for role,member in members.items():
                require(data[role] == old.read(member), 'All18 copied roles equal the same original ZIP')
                checked += 1
            expected = dict(handoff['accepted_dependency_rows'][module])
            expected['source_locator'] = item['files']['source']; expected['object_locator'] = item['files']['object']
            require(row == expected and json.loads(data['module_receipt']) == target and
                    target['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED' and
                    all(target[k] is True for k in ['verified','same_object','source_unchanged','dependency_bytes_unchanged']) and
                    row['acceptance']['per_module_dependency_postcheck_at_acceptance'] is True and
                    row['acceptance']['final_global_postfailure_checksum_claimed'] is False and
                    row['acceptance']['canonical_replay_key'] is None, 'Original per-module acceptance only')
            require(sha(data['source']) == row['lean']['sha256'] == target['source_sha256'] and
                    sha(data['object']) == row['olean']['sha256'] == target['object_sha256_before_replay'] ==
                    target['object_sha256_after_replay'] == target['object_sha256_after_audit'] and
                    len(data['object']) == row['olean']['bytes'] == target['object_bytes'] and
                    target['imported_full_type_assertions'] is True and target['imported_type_assertion_count'] == 1 and
                    sha(data['audit_source']) == target['imported_audit_source_sha256'], 'Original same-object/full-type evidence')
            rows.append(row)
    reuse = receipt['physical_prefix_input_reuse']; prior = receipt['prior_failed_run_validation']
    require(reuse['accepted_modules'] == prefix and reuse['accepted_endpoints'] == 2 and
            reuse['original_master_status'] == 'FAILED' and reuse['original_aggregate_accepted_count'] == 0 and
            reuse['per_module_dependency_postchecks_at_acceptance'] is True and
            reuse['global_postfailure_dependency_checksum_claimed'] is False and
            reuse['dependency_compilations'] == reuse['dependency_replays'] == 0 and
            prior['validated'] is True and prior['run_id'] == 51689239710 and
            prior['original_master_status'] == 'FAILED' and prior['original_aggregate_accepted_count'] == 0 and
            prior['accepted_prefix_modules'] == prefix and prior['failed_compile_module'] == MODULES[0] and
            prior['unattempted_module'] == MODULES[1] and prior['global_postfailure_dependency_checksum_claimed'] is False,
            'Actual reused-prefix/failure reports retain original scope and zero old proof actions')
    return transport, rows, {'original_run':51689239710,'original_master_status':'FAILED',
        'original_global_endpoint_count':0,'original_zip_members':144,'original_zip_sha256':sha(original['zip']),
        'original_roles_checked':checked,'accepted_input_modules':prefix,'accepted_input_endpoints':2,
        'new_target_credit':0,'old_proof_actions':0,'per_module_postchecks_at_original_acceptance':True,
        'final_global_postfailure_checksum_claimed':False}


def main():
    require(len(sys.argv) == 10, 'Usage: inspector ZIP ARTIFACTS_JSON EXPECTED_RUN EXPECTED_ARTIFACT_ID EXPECTED_ZIP_SHA256 EXPECTED_ZIP_BYTES EXPECTED_COMMIT EXPECTED_RELEASE_PIN_SHA256 EXPECTED_HELD_CHECKPOINT')
    archive, artifact_metadata_path = Path(sys.argv[1]),Path(sys.argv[2])
    expected_run, expected_artifact_id = int(sys.argv[3]),int(sys.argv[4])
    expected_hash, expected_bytes = sys.argv[5],int(sys.argv[6])
    expected_commit, expected_release_pin_hash = sys.argv[7],sys.argv[8]
    expected_held_checkpoint = sys.argv[9]
    require(expected_run > 0 and expected_artifact_id > 0 and
            re.fullmatch('[0-9a-f]{64}',expected_hash) and expected_bytes > 0 and
            re.fullmatch('[0-9a-f]{40}',expected_commit) and
            re.fullmatch('[0-9a-f]{64}',expected_release_pin_hash) and
            re.fullmatch('[0-9a-f]{40}',expected_held_checkpoint),
            'Exact physical artifact, source commit, released pins and held checkpoint identities are required')
    metadata_raw = artifact_metadata_path.read_bytes()
    metadata = json.loads(metadata_raw)
    matches = [x for x in metadata['artifacts'] if x['id'] == expected_artifact_id]
    require(len(matches) == 1, 'One exact artifact in saved original provider metadata')
    artifact_entry = matches[0]
    require(artifact_entry['size_in_bytes'] == expected_bytes and
            artifact_entry['digest'] == 'sha256:'+expected_hash and
            artifact_entry['workflow_run']['id'] == expected_run and
            artifact_entry['workflow_run']['head_sha'] == expected_commit,
            'Saved provider artifact identity differs from the supplied exact run and bytes')
    blob = archive.read_bytes()
    require(len(blob) == expected_bytes and sha(blob) == expected_hash, 'Actual downloaded artifact differs')
    evidence = {'schema':'p196-selective-physical-two-actual-artifact-intake-v1',
                'archive_bytes':len(blob),'archive_sha256':sha(blob),'native_calls':0,
                'gate_kind':'SELECTIVE_PHYSICAL_TWO_NEW_ENDPOINTS_TWO_REUSED_INPUTS','expected_commit':expected_commit,
                'expected_artifact_id':expected_artifact_id,
                'artifact_metadata_sha256':sha(metadata_raw),
                'original_provider_artifact_metadata':artifact_entry,
                'expected_released_pins_sha256':expected_release_pin_hash,
                'reviewed_held_pins_sha256':REVIEWED_HELD_PIN_SHA256,
                'expected_held_checkpoint':expected_held_checkpoint,
                'new_replay_performed':False,'source_control_mutations':0,'accepted_modules':[],
                'accepted_endpoints_by_inspection':0,
                'imported_audit_scope':'Exact full intended-type examples plus endpoint axiom prints against each same emitted object'}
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
                r['workflow_commit'] == expected_commit and r['pins_sha256'] == expected_release_pin_hash and
                r['runner_sha256'] == CONTROLLER_HASH and r['reviewed_native_controller_sha256'] == NATIVE_HASH,
                'Actual run or frozen controls differ')
        require(r['target_modules'] == MODULES and r['dependency_compilations'] == r['dependency_replays'] == 0,
                'Wrong new target scope or repeated accepted proof work')
        evidence.update(receipt_sha256=sha(raw),receipt_bytes=len(raw),workflow_run=r['workflow_run'],
                        workflow_commit=r['workflow_commit'],actual_overall_status=r['status'],
                        actual_global_endpoint_count=r['accepted_endpoint_count'])
        steps = {s['label']:s for s in r['steps']}
        require(len(steps) == len(r['steps']), 'Duplicate native stage labels')
        expected_labels = ['runtime_identity'] + [
            str(i+1).zfill(2)+'_'+module.split('.')[-1]+'_'+stage
            for i,module in enumerate(MODULES) for stage in STAGES]
        require(len(expected_labels) == 7 and
                list(steps) == expected_labels[:len(steps)] and len(steps) <= 7 and
                isinstance(r['native_processes_started'],int) and
                0 <= r['native_processes_started'] <= len(steps),
                'Actual native actions are not an ordered prefix within the seven-process maximum')
        evidence['native_process_maximum'] = 7
        evidence['actual_native_processes_started'] = r['native_processes_started']
        evidence['actual_logs'] = {}
        for label, step in steps.items():
            member = 'logs/'+label+'.log'
            if member in names:
                data = z.read(member)
                if 'log_sha256' in step:
                    require(sha(data) == step['log_sha256'], 'Actual native log hash differs')
                evidence['actual_logs'][member] = {'bytes':len(data),'sha256':sha(data),'text':data.decode()}
        require([m['module'] for m in r['modules']] == MODULES[:len(r['modules'])] and len(r['modules']) <= 2,
                'Attempted modules are not an ordered frozen prefix')
        if 'pins.json' not in names:
            require(not r['completed_modules'] and not r['modules'] and r['accepted_endpoint_count'] == 0,
                    'An acceptance lacks the actual frozen packet')
            evidence.update(status='EARLY_TERMINATION_NO_ACCEPTANCE',error=r.get('error'),phase=r.get('phase'),
                            actual_steps=r['steps'],completed_modules=[])
            print(json.dumps(evidence,indent=2,sort_keys=True))
            return
        pin_raw = z.read('pins.json')
        require(sha(pin_raw) == r['pins_sha256'] == expected_release_pin_hash,
                'Actual released pins bytes differ from the supplied final physical identity')
        p = json.loads(pin_raw)
        require(isinstance(p['source_checkpoint_commit'],str) and
                re.fullmatch('[0-9a-f]{40}',p['source_checkpoint_commit']) and
                p['source_checkpoint_commit'] == expected_held_checkpoint,
                'Actual release lacks its explicit source checkpoint commit')
        held = dict(p);held['preparation_hold'] = True;held['release_reference'] = None
        held['source_checkpoint_commit'] = HELD_SOURCE_CHECKPOINT
        require(sha((json.dumps(held,indent=2,sort_keys=True)+'\n').encode()) == HELD_PIN_CANONICAL_HASH,
                'Actual pins changed beyond the three reviewed readiness fields')
        evidence['release_source_checkpoint_commit'] = p['source_checkpoint_commit']
        require(p['preparation_hold'] is False and p['module_count'] == 2 and p['endpoint_count'] == 2 and
                isinstance(p['release_reference'],str) and
                p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/') and
                [x['module'] for x in p['modules']] == MODULES, 'Wrong actual released scope')
        require(len(p['prepared_files']) == 162 and p['accepted_dependency_pairs'] == 371 and
                p['pending_accepted_dependency_pairs'] == 0, 'Exact162 frozen files and371 accepted inputs')
        for file, expected in p['prepared_files'].items():
            require(sha(z.read('frozen_packet/'+file)) == expected, 'Frozen packet member changed: '+file)
        require(sha(z.read('frozen_packet/controller.py')) == CONTROLLER_HASH and
                sha(z.read('frozen_packet/reviewed_runner.py')) == NATIVE_HASH and
                sha(z.read('frozen_packet/'+p['workflow_file']+'.txt')) == WORKFLOW_HASH,
                'Actual native controls or workflow differ')
        context_raw = z.read('frozen_packet/accepted_context_manifest.json.gz')
        require(sha(context_raw) == '43b397f070e77701a5fdfaaf63c17df37c9baca31ddf2dcf1a5a3f222a856ae2',
                'Original391 accepted-context bytes changed')
        manifest = json.loads(gzip.decompress(context_raw))
        require(len(manifest['dependencies']) == 391, 'Original391 context cardinality differs')
        require(sha(z.read('frozen_packet/evidence/accepted_three_receipt.json')) ==
                '2d2ad9c90697de99d067b8707ce960e20e19736a2d3018d34dd63b645182db11' and
                sha(z.read('frozen_packet/evidence/accepted_three_pins.json')) ==
                '716bfb78cfb39c25e11ab2f285f114c2e5805fb0568aa33880cf823154c0a80b',
                'Original prior acceptance evidence changed')
        words = json.loads(z.read('frozen_packet/words_transport.json'))
        context = dict(manifest['dependencies']);context.update(words['dependencies'])
        periodic_raw = z.read('frozen_packet/periodic_transport.json')
        clock_raw = z.read('frozen_packet/clock_transport.json')
        absolute_raw = z.read('frozen_packet/absolute_transport.json')
        require(sha(periodic_raw) == '462c9f4328785318717101e1b46f7787b6aae7376742ef56b188f911e5ffafa9' and
                sha(clock_raw) == 'a7d351b3fdda2da13a36594dc3e579bb6ed0c4194f33a9cd0417d98eeed532ac' and
                sha(absolute_raw) == '5f0a01dc43dc76980709f9ecd065509cfd237682a9e7e466b270978f1a1b316c',
                'Exact original PeriodicSegment, accepted Complement and accepted Absolute transport bindings')
        periodic, clock, absolute = json.loads(periodic_raw),json.loads(clock_raw),json.loads(absolute_raw)
        for transport in [periodic,clock,absolute]:
            row = transport['dependency']
            require(row['module'] not in context and row['olean'] is not None,
                    'One genuine extra accepted pair without context replacement')
            context[row['module']] = row
        physical_transport, physical_rows, physical_reuse = verify_original_physical_prefix(z,r)
        for row in physical_rows:
            require(row['module'] not in context, 'No replacement by original physical inputs')
            context[row['module']] = row
        evidence['original_physical_prefix_reuse'] = physical_reuse
        require(len(context) == 398, 'Original context plus exactly seven accepted extra inputs differs')
        selection = json.loads(z.read('frozen_packet/dependency_selection.json'))
        seen, active, order = set(), set(), []
        def visit(module):
            if not module.startswith('P196.') or module in seen or module in MODULES:return
            require(module in context and module not in active, 'Missing or cyclic original selected import')
            active.add(module)
            for child in context[module]['imports']:visit(child)
            active.remove(module);seen.add(module);order.append(module)
        for row in p['modules']:
            for child in row['imports']:visit(child)
        require(len(seen) == 371 and order == selection['dependency_order'] and
                selection['dependency_count'] == 371 and not set(MODULES)&seen and
                PREFIX+'StationaryClockCore' not in seen and
                all(context[m]['olean'] is not None for m in seen),
                'Actual exact371 accepted dependency selection differs')
        groups = {g:sum(context[m]['group']==g for m in seen) for g in
                  ['COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2',
                   'PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1','CLOCK_ABSOLUTE_INPUT1','PHYSICAL_ACCEPTED_PREFIX2']}
        require(groups == {'COHERENT128':109,'RANK_OLD55':55,'RANK_NEW199':199,'TAILBRIDGE1':1,
                           'WORDS_ACCEPTED2':2,'PERIODIC_SEGMENT_ACCEPTED1':1,'CLOCK_COMPLEMENT_INPUT1':1,'CLOCK_ABSOLUTE_INPUT1':1,'PHYSICAL_ACCEPTED_PREFIX2':2},
                'Actual selected reuse groups differ')
        evidence['exact_dependency_selection'] = {'count':371,'full_source_count':373,
            'context_count':398,'unused_context_count':27,'groups':groups,'order_matches':True}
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
            require(r['verified_dependency_pairs'] == r['restored_dependency_pairs'] == 371 and
                    r['complete_source_closure_count'] == 373 and r['accepted_dependency_tree_materialized'] is True and
                    r['source_preflight_passed'] is True, 'The full accepted context was not actually restored')
            reuse = r['accepted_proof_reuse']
            require(reuse['original_context_pairs'] == 391 and reuse['selected_pairs'] == 364 and
                    reuse['original_run'] == 51668830869 and
                    reuse['dependency_compilations'] == reuse['dependency_replays'] == 0 and
                    reuse['original_receipts_rewritten'] is False and
                    reuse['prior_imported_full_type_checks_claimed'] is False,
                    'Original accepted-context reuse or historical audit qualification changed')
            word_reuse = r['words_input_reuse']
            require(word_reuse['new_pairs'] == 2 and word_reuse['historical_key_reuse_only'] is True and
                    word_reuse['historical_official_run'] == 51571338698 and
                    word_reuse['historical_report_sha256'] ==
                    '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d' and
                    word_reuse['recovery_master_status'] == 'failed' and
                    word_reuse['recovery_run'] == 51667300680 and
                    word_reuse['dependency_compilations'] == word_reuse['dependency_replays'] == 0,
                    'Original Words acceptance or failed recovery-cohort qualification changed')
            evidence['words_input_reuse'] = word_reuse
            additional = r['additional_accepted_input_reuse']
            require(set(additional) == {PREFIX+'PeriodicSegment',PREFIX+'StationaryClockComplement',PREFIX+'StationaryClockVisibleCycleCoreAbsolute',PREFIX+'PhysicalThreeTailStep',PREFIX+'PhysicalThreeVisibleReturnCore'},
                    'Only the five exact extra receipt-backed accepted dependencies were reused')
            for transport,full_types in [(periodic,False),(clock,True),(absolute,True)]+[(item,True) for item in physical_transport['module_transports']]:
                module = transport['dependency']['module'];entry = additional[module]
                origin = transport['expected_original'];files = transport['files']
                require(entry['original_run'] == origin['run_id'] and
                        entry['original_source_commit'] == origin['source_commit'] and
                        entry['original_master_status'] == origin['master_status'] and
                        entry['original_module_status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED' and
                        entry['source_sha256'] == transport['dependency']['lean']['sha256'] and
                        entry['object_sha256'] == transport['dependency']['olean']['sha256'] and
                        entry['original_master_sha256'] == files['master']['sha256'] and
                        entry['original_module_receipt_sha256'] == files['module_receipt']['sha256'] and
                        entry['original_imported_full_type_assertions'] is full_types and
                        entry['dependency_compilations'] == entry['dependency_replays'] == 0 and
                        entry['original_receipts_rewritten'] is False,
                        'Original additional acceptance or historical audit scope changed')
            evidence['additional_accepted_input_reuse'] = additional
            version = steps['runtime_identity']
            require(version['status'] == 'PASSED' and version['exit_code'] == 0 and version['child_reaped'] is True and
                    not version['wall_timeout'] and not version['control_errors'] and not version['cleanup_errors'] and
                    z.read('logs/runtime_identity.log').decode().strip() == p['compiler_version'] and
                    r['runtime_reuse']['compiler_sha256'] == p['runtime']['compiler_sha256'] and
                    r['runtime_reuse']['checker_sha256'] == p['runtime']['checker_sha256'],
                    'Actual original runtime identity differs')
            evidence['accepted_dependency_reuse'] = reuse
            evidence['dependency_archival_qualifications'] = r.get('dependency_reuse',{})
        if len(completed) == 2 and r['status'] == 'PHYSICAL_REMAINING_TWO_ENDPOINTS_PASSED_WITH_TWO_REUSED_TARGETS':
            require(r['all_target_endpoints_verified'] is True and r['accepted_endpoint_count'] == 2 and
                    r['target_compilations'] == r['target_replays'] == r['imported_audits'] == 2 and
                    r['native_processes_started'] == len(r['steps']) == 7 and r['dependency_bytes_unchanged'] is True and
                    r['imported_full_type_assertions_verified'] == 2,
                    'Actual aggregate success does not match the two fresh endpoints')
            evidence['status'] = 'ACTUAL_PHYSICAL_REMAINING_TWO_ENDPOINTS_VERIFIED_WITH_TWO_ORIGINAL_INPUTS'
        elif completed:
            evidence['status'] = 'ACTUAL_VERIFIED_PREFIX_PRESERVED_WITH_NON_SUCCESS_ENCLOSING_OUTCOME'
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

