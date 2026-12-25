#!/usr/bin/env python3
"""Data-only original Mirror2/Positive1-retry artifact inspector. Never executes proof tools."""
import argparse, gzip, hashlib, io, json, re, sys, zipfile
from datetime import datetime
from pathlib import Path, PurePosixPath
ROOT = Path(__file__).resolve().parents[1]
LIMITS = {'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
ALLOWED_AXIOMS = {'propext','Classical.choice','Quot.sound'}
STAGES = ['strict_compile','official_same_object_replay','imported_endpoint_audit']
NATIVE_HASH = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
CONFIG = {
 'mirror': {'packet':'mirrored_outer_three_word_retry1_held','modules':2,'endpoints':2,'dependencies':91,'support_pairs':4,'pins_count':67,'publication_leaves':77,'max_native':7,
  'pins':'33192a4991969759d9ce1de8a86c56b1f68617daac3ac680f43bacaa78447384',
  'controller':'feed827b929d81d3486c65013c96a61c2cd7619ccab74afe849975f6579cea92',
  'workflow':'6681048a83c92a4a7909b8ddb1ecde13e0562ef88d2b5a0f2a4128ea00260e19',
  'publication_manifest':'38d98308a5702257b969a1e6e8655a21b485009e3a26ee1e23e4a2121a9e3ea5',
  'success':'MIRRORED_OUTER_THREE_TWO_ENDPOINTS_PASSED',
  'literal_scope':'Only the fixed mirrored two-edge map is excluded; no actual196 zero-branch or global P196 exclusion.'},
 'positive': {'packet':'mirrored_nongrowth_three_tail_retry1_held','modules':1,'endpoints':1,'dependencies':88,'support_pairs':1,'pins_count':71,'publication_leaves':98,'max_native':4,
  'pins':'ca70272a9356cdfa8c84f457acba69a025fb5cd1d30541a411040ae61770a400',
  'controller':'017075aae967a25f8930e5bc1e3d25bd72babe4ec80f262e35904af48567bbe4',
  'workflow':'88e0ba2ec9437dee3f9f49d35b5194fc660154ed895b83db2c5a78001bd4326e',
  'publication_manifest':'3fe1b20b2e7d17704184818e9d72b2d1574e2a2003edf6795d3e84a8e4c86faf',
  'success':'MIRRORED_NONGROWTH_THREE_TAIL_ONE_ENDPOINT_PASSED',
  'literal_scope':'One admissible nongrowth step with H=m=false,u=0; no alternating clock, uniform six, Fields, saved core, closed return or P196 verdict.'}}
MODULES=[];ENDPOINTS={};SOURCE_PINS={};AUDIT_PINS={}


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

def load_frozen_scope(cfg):
    packet=ROOT/cfg['packet']; raw=(packet/'pins.json').read_bytes()
    require(sha(raw)==cfg['pins'], 'Wrong local frozen held pins')
    p=json.loads(raw); mr=(packet/'PUBLICATION_MANIFEST.json').read_bytes()
    require(sha(mr)==cfg['publication_manifest'], 'Wrong local publication manifest')
    m=json.loads(mr)
    require(len(m['files'])==cfg['publication_leaves'] and len(p['prepared_files'])==cfg['pins_count'],
            'Frozen publication or operative cardinality differs')
    for name,e in m['files'].items():
        q=PurePosixPath(name)
        require(not q.is_absolute() and '..' not in q.parts and '__pycache__' not in q.parts and
                not name.endswith('.pyc'), 'Unsafe or generated frozen publication member')
        b=(packet/name).read_bytes()
        require((len(b),sha(b))==(e['bytes'],e['sha256']), 'Local frozen publication leaf changed: '+name)
    require(p['preparation_hold'] is True and p['release_reference'] is None and
            p['source_checkpoint_commit'] is None and p['module_count']==cfg['modules'] and
            p['endpoint_count']==cfg['endpoints'] and p['accepted_dependency_pairs']==cfg['dependencies'] and
            p['resource_limits']==LIMITS and set(p['allowed_axioms'])==ALLOWED_AXIOMS,
            'Wrong reviewed held scope, readiness or caps')
    require(sha((packet/'controller.py').read_bytes())==cfg['controller'] and
            sha((packet/'reviewed_runner.py').read_bytes())==NATIVE_HASH and
            sha((packet/(p['workflow_file']+'.txt')).read_bytes())==cfg['workflow'],
            'Local frozen controller, engine or workflow changed')
    return packet,p

def inspect_native_prefix(z,r,cfg):
    labels=['runtime_identity']+[
        str(i+1).zfill(2)+'_'+m.split('.')[-1]+'_'+s for i,m in enumerate(MODULES) for s in STAGES]
    steps={s['label']:s for s in r['steps']}
    require(len(steps)==len(r['steps']) and list(steps)==labels[:len(steps)] and
            len(steps)<=cfg['max_native'] and len(labels)==cfg['max_native'], 'Unexpected native stage order or count')
    require(all(s.get('status')=='PASSED' for s in r['steps'][:-1]),
            'A later native action followed an unfinished or failed stage')
    require(r['native_processes_started']==sum('pid' in s for s in steps.values()), 'Native process count differs')
    counters={'target_compilations':'strict_compile','target_replays':'official_same_object_replay',
              'imported_audits':'imported_endpoint_audit'}
    for counter,suffix in counters.items():
        require(r[counter]==sum('pid' in s and label.endswith(suffix) for label,s in steps.items()),
                'Actual stage counter differs: '+counter)
    logs={}
    for label,s in steps.items():
        require(s['limits']==LIMITS, 'Actual native resource limits differ')
        env=s['environment'];command=s['command'];cwd=s['cwd']
        require(env['LEAN_NUM_THREADS']==env['KERNEL_REPLAY_JOBS']==env['KERNEL_REPLAY_BATCH_SIZE']=='1',
                'Actual native concurrency differs')
        lean=env['LEAN_SYSROOT']+'/bin/lean';module=next((m for m in MODULES if '_'+m.split('.')[-1]+'_' in label),None)
        if label=='runtime_identity':
            require(command==[lean,'--version'] and cwd==env['LEAN_PATH'], 'Wrong actual compiler identity command')
        elif label.endswith('strict_compile'):
            source=env['LEAN_PATH']+'/'+module.replace('.','/')+'.lean'
            obj=source.removesuffix('.lean')+'.olean'
            require(command==[lean,'-j1','-DwarningAsError=true','--root='+env['LEAN_PATH'],'-o',obj,source] and
                    cwd==env['LEAN_PATH'], 'Wrong actual target compile command or namespace')
        elif label.endswith('official_same_object_replay'):
            require(len(command)==2 and command[0].endswith('/runtime/lean4checker') and command[1]==module and
                    cwd==env['LEAN_PATH'], 'Replay named another module or namespace')
        else:
            require(command==[lean,'-j1','-DwarningAsError=true','--root='+cwd,cwd+'/ImportedAudit.lean'],
                    'Wrong actual imported full-type audit command')
        name='logs/'+label+'.log'
        if name in z.namelist():
            raw=z.read(name)
            if 'log_sha256' in s:require(sha(raw)==s['log_sha256'], 'Actual log digest differs')
            logs[name]={'bytes':len(raw),'sha256':sha(raw),'text':raw.decode(errors='replace')}
        if s.get('status')=='PASSED':
            require(s.get('exit_code')==0 and s.get('child_reaped') is True and
                    s.get('child_wait_attempted') is True and s.get('process_group_cleanup_attempted') is True and
                    not s.get('wall_timeout') and not s.get('control_errors') and not s.get('cleanup_errors') and
                    name in logs and 'log_sha256' in s, 'Claimed passed native stage lacks cleanup or raw log evidence')
    return steps,logs

def inspect_reuse(z,r,p,cfg):
    def read(name):return json.loads(z.read('frozen_packet/'+name))
    raw=z.read('frozen_packet/accepted_context_manifest.json.gz')
    require(sha(raw)=='43b397f070e77701a5fdfaaf63c17df37c9baca31ddf2dcf1a5a3f222a856ae2', 'Original391 map changed')
    original=json.loads(gzip.decompress(raw));context=dict(original['dependencies'])
    transport=read('support_transport.json');sums=read('support_evidence/SHA256SUMS.json')
    require(len(context)==391 and len(transport['dependencies'])==4 and not set(context)&set(transport['dependencies']),
            'Accepted-context overlap or original cardinality differs')
    context.update(transport['dependencies']);selection=read('dependency_selection.json')
    seen,active,order=set(),set(),[]
    def visit(module):
        if not module.startswith('P196.') or module in seen or module in MODULES:return
        require(module in context and module not in active, 'Missing or cyclic selected old input')
        active.add(module)
        for child in context[module]['imports']:visit(child)
        active.remove(module);seen.add(module);order.append(module)
    for row in p['modules']:
        for child in row['imports']:visit(child)
    groups={group:sum(context[m]['group']==group for m in seen) for group in ['COHERENT128','ORIGINAL_SUPPORT_FOUR']}
    require(len(context)==395 and len(seen)==cfg['dependencies']==selection['dependency_count'] and
            order==selection['dependency_order'] and groups=={'COHERENT128':87,'ORIGINAL_SUPPORT_FOUR':cfg['support_pairs']} and
            all(context[m]['olean'] is not None for m in seen), 'Exact accepted source closure differs')
    require(r['verified_dependency_pairs']==r['restored_dependency_pairs']==cfg['dependencies'] and
            r['complete_source_closure_count']==cfg['dependencies']+cfg['modules'] and
            r['source_preflight_passed'] is True and r['accepted_dependency_tree_materialized'] is True,
            'Actual full old-input materialization and source preflight are missing')
    reuse=r['accepted_proof_reuse'];support=r['support_input_reuse']
    require(reuse['original_context_pairs']==391 and reuse['selected_pairs']==87 and
            reuse['original_run']==51668830869 and reuse['dependency_compilations']==reuse['dependency_replays']==0 and
            reuse['original_receipts_rewritten'] is False and reuse['prior_imported_full_type_checks_claimed'] is False,
            'Original accepted context reuse or historical audit qualification changed')
    require(support['new_pairs']==cfg['support_pairs'] and support['source_object_archive_materialized'] is True and
            support['archive_sha256']==transport['archive']['sha256'] and support['original_archive_file_count']==218 and
            support['selected_original_member_count']==41 and
            support['old_proof_compilations']==support['old_proof_replays']==0 and
            support['original_receipts_rewritten'] is False, 'Original Support restoration or old-proof reuse differs')
    selected_support={m:context[m]['accepted_key'] for m in seen if context[m]['group']=='ORIGINAL_SUPPORT_FOUR'}
    require(support['actual_original_keys']==selected_support, 'Actual restored object/trace key inventory differs')
    chosen=read('support_evidence/archive_selection.json')['members']
    raw_roles={m:e for m,e in chosen.items() if not m.startswith('actual-files/')}
    require(len(raw_roles)==29, 'Original raw receipt/log selection differs')
    for name,e in raw_roles.items():
        b=z.read('reused_support_original_evidence/'+name)
        require((len(b),sha(b))==(e['bytes'],e['sha256']) and sums[name]==e,
                'Original restored receipt/log bytes changed: '+name)
    foundation='P196.Foundations.LychrelDigitSums';incoming='P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix'
    original_ledger=json.loads(z.read('reused_support_original_evidence/original-kernel-replay-ok.json'))
    actual_ledger=json.loads(z.read('reused_support_original_evidence/actual-kernel-replay-ok.json'))
    require(original_ledger=={incoming:transport['dependencies'][incoming]['accepted_key']} and foundation not in original_ledger,
            'Original one-target Incoming ledger was expanded or misattributed')
    official=read('support_evidence/verification.json')
    require(official['status']=='passed' and official['mode']=='changed' and
            official['verification_script_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9' and
            official['errors']==[] and official['phases']['kernel_replay']['status']=='passed' and
            official['phases']['kernel_replay']['errors']==[] and
            all(actual_ledger[m]==key for m,key in official['phases']['kernel_replay']['accepted_module_keys'].items()),
            'Original Support selected-module acceptance differs')
    ledger=read('foundation_evidence/kernel-replay-ok.json');binding=read('foundation_evidence/native_replay_ledger_binding.json')
    report=read('foundation_evidence/original_92af_verification.json');a6=read('foundation_evidence/verification.json')
    require(len(ledger)==6981 and ledger[foundation]==report['phases']['kernel_replay']['accepted_module_keys'][foundation]==
            context[foundation]['accepted_key'] and report['status']=='passed' and report['mode']=='full' and
            report['verification_script_sha256']==official['verification_script_sha256'] and report['errors']==[] and
            report['phases']['kernel_replay']['status']=='passed' and report['phases']['kernel_replay']['errors']==[] and
            report['source_commit']=='92af573a93dc23479019fd189ca711318fb086a1' and
            report['source_modules_sha256'][foundation]==context[foundation]['lean']['sha256'] and
            report['toolchain']==p['toolchain'], 'Original92af/A6 Foundation acceptance binding differs')
    require(binding['status']=='EXACT_OFFICIAL_LEDGER_COPY' and binding['entries_created_or_modified'] is False and
            binding['ledger_sha256']==sha(z.read('frozen_packet/foundation_evidence/kernel-replay-ok.json')) and
            binding['report_sha256']==sha(z.read('frozen_packet/foundation_evidence/verification.json')) and
            foundation not in a6['phases']['kernel_replay']['accepted_module_keys'], 'A6 inherited scope was relabeled as fresh acceptance')
    facts=support['foundation_acceptance']
    require(facts['status']=='ORIGINAL_92AF_REPORT_AND_INHERITED_A6_LEDGER_BOUND' and facts['key']==ledger[foundation] and
            facts['original_report_sha256']==sha(z.read('frozen_packet/foundation_evidence/original_92af_verification.json')) and
            facts['A6_ledger_sha256']==binding['ledger_sha256'] and facts['new_native_actions']==0 and
            facts['original_ledgers_rewritten'] is False and facts['fresh_replay_in_A6_claimed'] is False and
            facts['fresh_replay_in_92af_claimed'] is False, 'Actual Foundation reuse qualification differs')
    identities={m:{kind:{key:context[m][kind][key] for key in ['bytes','sha256']}
                   for kind in ['lean','olean']} for m in sorted(seen)}
    return {'selected_pairs':len(seen),'context_pairs':395,'full_source_nodes':len(seen)+len(MODULES),
        'groups':groups,'original_support_receipt_log_count':len(raw_roles),'actual_original_support_keys':selected_support,
        'exact_selected_source_object_identities':identities,
        'original_replay_key_serialization':transport['replay_key_function_source'],
        'original_verifier_sha256':official['verification_script_sha256'],
        'foundation_original_acceptance':facts,'original_coherent_reuse':reuse,
        'independent_old_object_payload_rehash_from_zip':False,
        'qualification':'Old object payloads are not uploaded. Exact original identities and actual audited-controller byte postchecks are checked; absent payloads are not independently rehashed here.'}

def inspect_runtime(z,r,p,steps):
    runtime=r['runtime_reuse'];expected=p['runtime'];version=steps['runtime_identity']
    require(version['status']=='PASSED' and z.read('logs/runtime_identity.log').decode().strip()==p['compiler_version'] and
            runtime['compiler_sha256']==expected['compiler_sha256'] and runtime['checker_sha256']==expected['checker_sha256'] and
            runtime['checker_source_commit']==expected['checker_source_commit'] and
            runtime['checker_bundle_sha256']==expected['checker_bundle_sha256'] and
            runtime['runtime_rebuilt'] is False and runtime['checker_rebuilt'] is False, 'Actual pinned runtime differs')
    raw=z.read('runtime_provenance/MANIFEST.json')
    require(sha(raw)==expected['manifest_sha256'], 'Original runtime export manifest changed')
    manifest=json.loads(raw)
    require(manifest['status']=='OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED', 'Runtime export status differs')
    for name in ['execution.json','runtime-files.json','lean4checker-source.bundle']:
        data=z.read('runtime_provenance/'+name);key='source/'+name if name.endswith('.bundle') else name
        row=manifest['files'][key]
        require((len(data),sha(data))==(row['bytes'],row['sha256']), 'Original runtime provenance changed: '+name)
    execution=json.loads(z.read('runtime_provenance/execution.json'))
    require(execution['checker_commit']==expected['checker_source_commit'] and
            execution['checker_sha256']==expected['checker_sha256'] and execution['compiler_sha256']==expected['compiler_sha256'],
            'Original compiler/checker identity binding differs')
    listing=z.read('runtime_provenance/runtime-files.json')
    require(sha(listing)==expected['runtime_files_sha256'] and
            len(json.loads(listing)['files'])==runtime['runtime_file_count'], 'Original runtime file identity inventory differs')
    return runtime

def inspect_prior_scope(z,r,p,kind,has_native):
    if kind=='positive':
        require(p['prior_run_policy']=='ALLOW_ONLY_EXACT_REVIEWED_ZERO_NATIVE_FAILURE_51699814297',
                'Wrong Positive retry scope')
        require(p['prior_run_scope']=={
            'workflow_file':p['workflow_file'],'target_modules':MODULES,
            'allowed_original_failed_run':51699814297,
            'allowed_original_failed_head':'8013ae58ed2e1a0ca112a7d089ecbfef935c4229',
            'allowed_original_attempt':1,'allowed_original_workflow_id':467502371},
            'Positive retry changes the reviewed same-workflow prior-run scope')
        def old_json(name):return json.loads(z.read('frozen_packet/retry_evidence/'+name))
        old_raw=z.read('frozen_packet/retry_evidence/receipt.json');old=json.loads(old_raw)
        zip_raw=z.read('frozen_packet/retry_evidence/original_artifact.zip')
        require((len(zip_raw),sha(zip_raw))==(1189,'5c1ce198cf7af41abbb73d15bbcab3bbf3928b5ee878f539d508ce5ffc21b6cd'),
                'Original Positive failed archive changed')
        with zipfile.ZipFile(io.BytesIO(zip_raw)) as previous:
            require(previous.namelist()==['receipt.json'] and previous.read('receipt.json')==old_raw and
                    len(old_raw)==2105 and sha(old_raw)=='26b004d4e10af6cf3ca1a65f136c5f3a16089299d5c0b7f294a73a487ecb63ce',
                    'Original Positive failed archive scope or receipt changed')
        original_run=old_json('provider_run.json');original_jobs=old_json('provider_jobs.json')
        original_artifacts=old_json('provider_artifacts.json');original_pins=old_json('pins.json')
        require(original_run['id']==51699814297 and
                original_run['head_sha']=='8013ae58ed2e1a0ca112a7d089ecbfef935c4229' and
                original_run['head_branch']==p['publisher_branch'] and original_run['run_attempt']==1 and
                original_run['status']=='completed' and original_run['conclusion']=='failure' and
                original_run['workflow_id']==467502371 and
                original_run['path']=='.github/workflows/'+p['workflow_file'],
                'Original Positive failed run identity differs')
        require(len(original_jobs['jobs'])==1 and original_jobs['jobs'][0]['id']==159818252794 and
                original_jobs['jobs'][0]['run_id']==51699814297 and
                original_jobs['jobs'][0]['status']=='completed' and original_jobs['jobs'][0]['conclusion']=='failure',
                'Original Positive failed job differs')
        require(len(original_artifacts['artifacts'])==1, 'Original Positive failure artifact inventory differs')
        artifact=original_artifacts['artifacts'][0]
        require(artifact['id']==17814996321 and artifact['size_in_bytes']==1189 and
                artifact['digest']=='sha256:'+sha(zip_raw) and
                artifact['workflow_run']['id']==51699814297 and
                artifact['workflow_run']['head_sha']==original_run['head_sha'],
                'Original Positive failure artifact differs')
        require(old['status']=='FAILED' and
                old['error']=='ValueError: regular frozen file: history/first_packet/PUBLICATION_MANIFEST.json' and
                old['workflow_run']=='51699814297' and old['workflow_attempt']=='1' and
                old['workflow_commit']==original_run['head_sha'] and old['phase']=='local_source_preflight' and
                old['runner_sha256']=='4227307336703c59d0e3d54bfbbca78708af4d9ac69da5a10ed27a490b486d3e' and
                old['reviewed_native_controller_sha256']==NATIVE_HASH and
                old['pins_sha256']==sha(z.read('frozen_packet/retry_evidence/pins.json'))==
                    '0a8c8c6ee330eca708727f4d22138f1cbf3290f7dba318e04b4f1432ec5d005a' and
                old['scope']==p['scope'] and old['target_modules']==MODULES and
                old['target_source_sha256']=={m:SOURCE_PINS[m][1] for m in MODULES} and
                old['modules']==old['steps']==old['completed_modules']==[] and old['artifacts']=={} and
                old['all_target_endpoints_verified'] is False and
                all(old[k]==0 for k in ['native_processes_started','target_compilations','target_replays',
                    'imported_audits','dependency_compilations','dependency_replays','accepted_endpoint_count']) and
                all(k not in old for k in ['source_preflight_passed','local_source_and_acceptance_metadata_passed',
                    'restored_dependency_pairs','runtime_reuse']),
                'Original Positive failure was changed or promoted to proof acceptance')
        require(original_pins['modules']==p['modules'] and original_pins['runtime']==p['runtime'] and
                original_pins['resource_limits']==p['resource_limits'] and original_pins['scope']==p['scope'] and
                original_pins['accepted_dependency_pairs']==88 and
                original_pins['module_count']==original_pins['endpoint_count']==1 and
                original_pins['preparation_hold'] is False and original_pins['workflow_file']==p['workflow_file'] and
                original_pins['publisher_branch']==p['publisher_branch'],
                'Original Positive released scope or native policy differs')
        historical=z.read('frozen_packet/history/first_packet/PUBLICATION_MANIFEST.json')
        require((len(historical),sha(historical))==
                (13345,'902e453873096117dcd1663f2309ef4a675f0253f3bfbbb8ac82d96313a46509'),
                'Previously omitted operative historical manifest was not preserved exactly')
        prior=r['reviewed_prior_failure']
        require(prior['run']==51699814297 and prior['job']==159818252794 and prior['artifact']==17814996321 and
                prior['head']==original_run['head_sha'] and prior['attempt']==1 and prior['original_status']=='FAILED' and
                prior['original_native_calls']==0 and prior['original_acceptance'] is False and
                prior['original_records_rewritten'] is False and prior['live_prior_run_check_required'] is True and
                prior['failure_zip_sha256']==sha(zip_raw) and prior['raw_receipt_sha256']==sha(old_raw),
                'Actual Positive retry authorization scope differs')
        if has_native:require(prior.get('live_prior_run_guard_passed') is True,
                              'Positive native action lacks the exact live one-prior-failure guard')
        return prior
    require(p['prior_run_policy']=='ALLOW_ONLY_EXACT_REVIEWED_ZERO_NATIVE_FAILURE_51693785964', 'Wrong Mirror retry scope')
    old_raw=z.read('frozen_packet/retry_evidence/receipt.json');old=json.loads(old_raw)
    zip_raw=z.read('frozen_packet/retry_evidence/original_artifact.zip')
    require(sha(zip_raw)=='0b88a2cad9e49a11e21af8519243fcf5f590b16fcc8e97527ab4322e7d0dfbe7', 'Original failed archive changed')
    with zipfile.ZipFile(io.BytesIO(zip_raw)) as previous:
        require(previous.namelist()==['receipt.json'] and previous.read('receipt.json')==old_raw, 'Original failed archive scope changed')
    require(old['status']=='FAILED' and old['error']=="KeyError: 'P196.Foundations.LychrelDigitSums'" and
            old['workflow_run']=='51693785964' and old['workflow_attempt']=='1' and
            old['workflow_commit']=='f4f2072f4fc990124746c7adc37ccc15a9ef6a60' and
            old['modules']==old['steps']==old['completed_modules']==[] and
            all(old[k]==0 for k in ['native_processes_started','target_compilations','target_replays','imported_audits',
                                  'dependency_compilations','dependency_replays','accepted_endpoint_count']),
            'Old failure was promoted to partial acceptance or another attempt')
    prior=r['reviewed_prior_failure']
    require(prior['run']==51693785964 and prior['job']==159798381196 and prior['artifact']==17812390807 and
            prior['head']==old['workflow_commit'] and prior['attempt']==1 and prior['original_status']=='FAILED' and
            prior['original_native_calls']==0 and prior['original_acceptance'] is False and
            prior['original_records_rewritten'] is False and prior['raw_receipt_sha256']==sha(old_raw),
            'Actual original retry authorization scope differs')
    if has_native:require(prior.get('live_prior_run_guard_passed') is True, 'Native action lacks the exact live prior-run guard')
    return prior

def emit_result(path,evidence,inventory):
    require(not path.exists(), 'Never overwrite an earlier actual inspection')
    contents=path.with_name(path.stem+'.contents.json')
    require(not contents.exists(), 'Never overwrite an original member inventory')
    path.parent.mkdir(parents=True,exist_ok=True)
    contents.write_text(json.dumps(inventory,indent=2,sort_keys=True)+'\n')
    evidence['complete_original_member_manifest']={'file':str(contents),'sha256':sha(contents.read_bytes())}
    path.write_text(json.dumps(evidence,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':evidence['status'],'review_file':str(path),'sha256':sha(path.read_bytes()),
        'accepted_new_modules':len(evidence['accepted_modules']),
        'accepted_new_endpoints':evidence['accepted_endpoints_by_inspection'],'native_calls_by_inspector':0},indent=2))

def main():
    global MODULES,ENDPOINTS,SOURCE_PINS,AUDIT_PINS
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--kind',required=True,choices=CONFIG)
    for name in ['archive','provider-run','provider-jobs','provider-artifacts','output']:
        ap.add_argument('--'+name,required=True,type=Path)
    for name in ['run-id','job-id','artifact-id','zip-bytes']:
        ap.add_argument('--'+name,required=True,type=int)
    for name in ['zip-sha256','release-commit','release-pins-sha256','source-checkpoint-commit']:
        ap.add_argument('--'+name,required=True)
    a=ap.parse_args();cfg=CONFIG[a.kind];packet,held=load_frozen_scope(cfg)
    require(all(x>0 for x in [a.run_id,a.job_id,a.artifact_id,a.zip_bytes]) and
            all(re.fullmatch('[0-9a-f]{64}',x) for x in [a.zip_sha256,a.release_pins_sha256]) and
            all(re.fullmatch('[0-9a-f]{40}',x) for x in [a.release_commit,a.source_checkpoint_commit]),
            'Explicit actual provider, release and archive identities are required')
    MODULES=[x['module'] for x in held['modules']]
    ENDPOINTS={x['module']:x['endpoints'] for x in held['modules']}
    SOURCE_PINS={x['module']:(x['source_bytes'],x['source_sha256']) for x in held['modules']}
    AUDIT_PINS={x['module']:(x['audit_bytes'],x['audit_sha256']) for x in held['modules']}
    run_raw=a.provider_run.read_bytes();jobs_raw=a.provider_jobs.read_bytes();artifacts_raw=a.provider_artifacts.read_bytes()
    run,jobs,artifacts=map(json.loads,[run_raw,jobs_raw,artifacts_raw])
    require(run['id']==a.run_id and run['head_sha']==a.release_commit and
            run['head_branch']==held['publisher_branch'] and run['run_attempt']==1 and run['status']=='completed' and
            run['path']=='.github/workflows/'+held['workflow_file'], 'Actual terminal run or frozen workflow differs')
    if a.kind=='mirror':require(run['workflow_id']==467472250, 'Mirror changed its original workflow identity')
    if a.kind=='positive':require(run['workflow_id']==467502371, 'Positive retry changed its original workflow identity')
    job_matches=[x for x in jobs['jobs'] if x['id']==a.job_id]
    require(len(job_matches)==1 and job_matches[0]['run_id']==a.run_id and job_matches[0]['status']=='completed',
            'Exact original terminal job missing')
    job=job_matches[0];matches=[x for x in artifacts['artifacts'] if x['id']==a.artifact_id]
    require(len(matches)==1, 'Exact original artifact missing')
    artifact=matches[0]
    require(artifact['size_in_bytes']==a.zip_bytes and artifact['digest']=='sha256:'+a.zip_sha256 and
            artifact['workflow_run']['id']==a.run_id and artifact['workflow_run']['head_sha']==a.release_commit,
            'Original provider artifact identity differs')
    blob=a.archive.read_bytes()
    require((len(blob),sha(blob))==(a.zip_bytes,a.zip_sha256), 'Original downloaded ZIP identity differs')
    evidence={'schema':'p196-r62-mirror-positive-actual-original-evidence-v1','gate_kind':a.kind,
        'actual_run':a.run_id,'actual_job':a.job_id,'actual_artifact':a.artifact_id,
        'release_commit':a.release_commit,'released_pins_sha256':a.release_pins_sha256,
        'source_checkpoint_commit':a.source_checkpoint_commit,'archive_bytes':len(blob),'archive_sha256':sha(blob),
        'provider_run_sha256':sha(run_raw),'provider_jobs_sha256':sha(jobs_raw),'provider_artifacts_sha256':sha(artifacts_raw),
        'provider_run_conclusion':run['conclusion'],'provider_job_conclusion':job['conclusion'],
        'native_calls':0,'downloads':0,'source_or_control_changes':0,'accepted_modules':[],
        'accepted_endpoints_by_inspection':0,'literal_scope_limit':cfg['literal_scope'],
        'local_publication_leaves_verified':cfg['publication_leaves'],
        'operative_frozen_leaf_count':cfg['pins_count'],
        'nonoperative_publication_leaves_uploaded_by_controller':False,
        'p196_proved_or_disproved':False}
    with zipfile.ZipFile(a.archive) as z:
        names=z.namelist();require(len(names)==len(set(names)), 'Duplicate original ZIP members')
        inventory={}
        for entry in z.infolist():
            path=PurePosixPath(entry.filename);mode=entry.external_attr>>16
            require(not path.is_absolute() and '..' not in path.parts and '\\' not in entry.filename and
                    (mode&0o170000)!=0o120000, 'Unsafe original ZIP member')
            if not entry.is_dir():
                data=z.read(entry);inventory[entry.filename]={'bytes':len(data),'sha256':sha(data)}
        evidence['original_zip_member_count']=len(names);evidence['original_regular_member_count']=len(inventory)
        raw=z.read('receipt.json');r=json.loads(raw)
        require(int(r['workflow_run'])==a.run_id and int(r['workflow_attempt'])==1 and
                r['workflow_commit']==a.release_commit and r['pins_sha256']==a.release_pins_sha256 and
                r['runner_sha256']==cfg['controller'] and r['reviewed_native_controller_sha256']==NATIVE_HASH and
                r['target_modules']==MODULES and r['target_source_sha256']=={m:SOURCE_PINS[m][1] for m in MODULES} and
                r['scope']==held['scope'] and r['dependency_compilations']==r['dependency_replays']==0,
                'Actual frozen scope, original controls or old-proof reuse differs')
        require(r['canonical_whole_project_pass'] is False and r['p196_proved_or_disproved'] is False and
                r['physical_cap_claimed'] is False and r['ordinary_reverse_add_return_claimed'] is False,
                'Unexpected mathematical scope expansion')
        steps,logs=inspect_native_prefix(z,r,cfg)
        evidence.update(actual_master_sha256=sha(raw),actual_master_bytes=len(raw),actual_overall_status=r['status'],
            actual_error=r.get('error'),actual_phase=r.get('phase'),actual_steps=r['steps'],actual_logs=logs,
            original_master=r,overall_status_preserved=True,native_process_maximum=cfg['max_native'])
        require([x['module'] for x in r['modules']]==MODULES[:len(r['modules'])] and len(r['modules'])<=cfg['modules'],
                'Attempted modules are not an ordered frozen prefix')
        if 'pins.json' not in inventory:
            require(not r['steps'] and not r['modules'] and not r['completed_modules'] and
                    r['native_processes_started']==r['accepted_endpoint_count']==0 and
                    r['all_target_endpoints_verified'] is False,
                    'Proof activity occurred without the original frozen-packet evidence')
            evidence.update(status='ACTUAL_EARLY_TERMINATION_NO_NEW_ACCEPTANCE',
                frozen_packet_uploaded=False,not_verified_modules=MODULES,completed_modules=[],
                actual_partial_reuse=r.get('support_input_reuse'),
                qualification='The original controller stopped before copying released pins and operative inputs. Receipt claims and all original members are preserved without acceptance.')
            emit_result(a.output,evidence,inventory)
            return
        pin_raw=z.read('pins.json');p=json.loads(pin_raw)
        require(sha(pin_raw)==a.release_pins_sha256 and p['preparation_hold'] is False and
                p['source_checkpoint_commit']==a.source_checkpoint_commit and
                isinstance(p['release_reference'],str) and
                p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'),
                'Actual raw release pins or readiness fields differ')
        normalized=dict(p)
        for key in ['preparation_hold','release_reference','source_checkpoint_commit']:
            normalized[key]=held[key]
        require(normalized==held, 'Release changed fields outside the three reviewed readiness fields')
        expected={'frozen_packet/'+name for name in p['prepared_files']}
        actual={name for name in inventory if name.startswith('frozen_packet/')}
        require(actual<=expected, 'Unexpected operative frozen-packet leaf')
        for name in sorted(actual):
            relative=name.removeprefix('frozen_packet/');data=z.read(name)
            require(sha(data)==p['prepared_files'][relative] and data==(packet/relative).read_bytes(),
                    'Actual frozen operative leaf changed: '+relative)
        evidence.update(original_pins_sha256=sha(pin_raw),released_readiness_fields={
            key:p[key] for key in ['preparation_hold','release_reference','source_checkpoint_commit']},
            operative_frozen_leaves_verified=len(actual),missing_frozen_leaves=sorted(expected-actual))
        if actual!=expected:
            require(not r['steps'] and not r['modules'] and not r['completed_modules'] and
                    r['native_processes_started']==r['accepted_endpoint_count']==0 and
                    r['all_target_endpoints_verified'] is False, 'Proof activity preceded complete frozen evidence')
            evidence.update(status='ACTUAL_EVIDENCE_COPY_TERMINATION_NO_NEW_ACCEPTANCE',
                not_verified_modules=MODULES,completed_modules=[],
                qualification='Only the copied original operative prefix is verified. No new theorem is accepted.')
            emit_result(a.output,evidence,inventory)
            return
        evidence['frozen_packet_uploaded']=True
        evidence['prior_run_scope']=inspect_prior_scope(z,r,p,a.kind,bool(r['native_processes_started']))
        evidence['old_input_reuse']=inspect_reuse(z,r,p,cfg)
        if steps.get('runtime_identity',{}).get('status')=='PASSED':
            evidence['runtime_identity']=inspect_runtime(z,r,p,steps)
        for index,record in enumerate(r['modules']):
            row=p['modules'][index]
            member='module_receipts/'+row['module'].split('.')[-1]+'.json'
            module_raw=z.read(member)
            require(json.loads(module_raw)==record, 'Actual master and separate module receipts differ')
            if record.get('verified') is True and record.get('status')=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED':
                verified=verify_module(z,row,record,steps,index)
                verified['module_receipt_sha256']=sha(module_raw)
                evidence['accepted_modules'].append(verified)
            else:
                require(index==len(r['modules'])-1 and record.get('verified') is not True,
                        'A later module ran after an unverified predecessor')
                emitted={}
                for kind in ['source','object']:
                    if record.get(kind+'_present_at_exit'):
                        info=record[kind+'_at_exit'];data=z.read(info['artifact'])
                        require((len(data),sha(data))==(info['bytes'],info['sha256']),
                                'Actual partial emitted bytes differ from the original receipt')
                        if kind=='source':
                            require(data==z.read('frozen_packet/'+row['source_file']),
                                    'Unfinished module used another source')
                        emitted[kind]={'member':info['artifact'],'bytes':len(data),'sha256':sha(data),
                                       'accepted_by_inspection':False}
                passed_prefix=[]
                for stage in STAGES:
                    item=record['stages'][stage]
                    if item['status']=='PASSED':
                        label=str(index+1).zfill(2)+'_'+row['module'].split('.')[-1]+'_'+stage
                        require(item['native_label']==label, 'Unfinished module stage label differs')
                        passed_stage(z,steps[label],item,row['module'])
                        passed_prefix.append(stage)
                require(passed_prefix==STAGES[:len(passed_prefix)], 'Unfinished module has a non-prefix passed-stage sequence')
                evidence['unfinished_module']={'actual_receipt':record,'module_receipt_sha256':sha(module_raw),
                    'actual_emitted_files':emitted,'completed_native_stage_prefix':passed_prefix,
                    'accepted_by_inspection':False}
        completed=[x['module'] for x in evidence['accepted_modules']]
        require(completed==MODULES[:len(completed)]==r['completed_modules'],
                'Inspected verified prefix differs from the original completed prefix')
        evidence['accepted_endpoints_by_inspection']=sum(len(x['endpoints']) for x in evidence['accepted_modules'])
        evidence['completed_modules']=completed
        evidence['not_verified_modules']=MODULES[len(completed):]
        if completed:
            require('runtime_identity' in evidence, 'Accepted prefix lacks actual runtime provenance')
        if len(completed)==cfg['modules'] and r['status']==cfg['success']:
            require(r['all_target_endpoints_verified'] is True and r['accepted_endpoint_count']==cfg['endpoints'] and
                    r['target_compilations']==r['target_replays']==r['imported_audits']==cfg['modules'] and
                    r['native_processes_started']==len(r['steps'])==cfg['max_native'] and
                    r['dependency_bytes_unchanged'] is True and
                    r['imported_full_type_assertions_verified']==cfg['endpoints'],
                    'Original aggregate success differs from the individually verified evidence')
            if run['conclusion']==job['conclusion']=='success':
                evidence['status']='ACTUAL_'+('MIRROR_TWO_MODULES_TWO_ENDPOINTS_VERIFIED' if a.kind=='mirror'
                                             else 'POSITIVE_ONE_MODULE_ONE_ENDPOINT_VERIFIED')
            else:
                evidence['status']='ACTUAL_ALL_TARGETS_VERIFIED_WITH_NON_SUCCESS_ENCLOSING_OUTCOME'
        elif completed:
            require(r['status']!=cfg['success'], 'Aggregate success omitted an accepted module')
            evidence['status']='ACTUAL_VERIFIED_PREFIX_PRESERVED_WITH_NON_SUCCESS_ENCLOSING_OUTCOME'
        else:
            require(r['status']!=cfg['success'] and r['accepted_endpoint_count']==0 and
                    r['all_target_endpoints_verified'] is False, 'Unsupported aggregate acceptance')
            evidence['status']='ACTUAL_ATTEMPT_NO_ACCEPTED_NEW_MODULE'
    emit_result(a.output,evidence,inventory)

if __name__=='__main__':
    main()
