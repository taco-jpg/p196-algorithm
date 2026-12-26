#!/usr/bin/env python3
"""Verify held original bytes only; never execute Lean or a project controller."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, stat, zipfile

ROOT = Path(__file__).resolve().parent
PREP = ROOT.parent / 'three-f3'
ACTIVE = ROOT.parent / 'three-f3-active-remote'
WORK = 'r64-fourteen-fourth-pruning-fifth-native'
BOOT = 'r64-fourteen-fourth-pruning-fifth-bootstrap'
HEAD = 'cfda06fa3779c6067bacbcefa00816abbfbdb824'
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
checks = []
def digest(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
def check(name, value, details=None):
    row = {'name': name, 'pass': bool(value)}
    if details is not None: row['details'] = details
    checks.append(row)
def local_json(path): return json.loads(path.read_text())
def runtime_guard(name, x):
    check(name + '.status', x['status'] == 'passed')
    check(name + '.inventory', (x['manifest_sha256'], x['declared_records'], x['actual_entries'], x['declared_regular_files']) == ('7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9',5145,5151,4672))
    check(name + '.parents', len(x['hydrator_parent_directories']) == 6 and all(v['type']=='directory' and v['mode']==493 for v in x['hydrator_parent_directories'].values()))
    check(name + '.unchanged', x['missing']==[] and x['extra']==[] and x['changed']==[] and x['expected_records_sha256']==x['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229')

outer_bytes = (ROOT/'ORIGINAL_ARTIFACT.zip').read_bytes()
sealed_bytes = (ROOT/'ORIGINAL_SEALED_EVIDENCE.zip').read_bytes()
check('outer.exact', len(outer_bytes)==37739550 and digest(outer_bytes)=='6c376150f377c9bfc0b06f8a6afa1bd58f3e00e25862f7c3e4c7565a72400069')
check('sealed.exact', len(sealed_bytes)==38595842 and digest(sealed_bytes)=='c2aeb81d5701ceb4d9841bf00c290957117cffc7f9d7aaeb0dc2c4a08813c16b')
with zipfile.ZipFile(ROOT/'ORIGINAL_ARTIFACT.zip') as outer:
    check('outer.only_original_carrier', outer.namelist()==['r64-fourteen-fourth-pruning-fifth-native-evidence.zip'])
    check('outer.original_carrier_bytes', outer.read(outer.namelist()[0])==sealed_bytes)

bindings = local_json(ROOT/'SELECTED_BODY_BINDINGS.json')
target_records = []
with zipfile.ZipFile(ROOT/'ORIGINAL_SEALED_EVIDENCE.zip') as archive:
    infos=archive.infolist(); names=archive.namelist(); nameset=set(names)
    check('sealed.unique2513', len(names)==len(nameset)==2513)
    check('sealed.safe_names', all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names))
    check('sealed.all_crc', archive.testzip() is None)
    expname=WORK+'-export-manifest.json'
    export=json.loads(archive.read(expname))
    check('export.complete_member_set', nameset==set(export['members'])|{expname})
    check('export.success_restricted', export['job_status']=='success' and not export['old_import_roots_exported'] and not export['provider_cache_exported'] and not export['runtime_binary_archive_exported'])
    for name, row in export['members'].items():
        b=archive.read(name); zi=archive.getinfo(name)
        check('export.member.'+name, len(b)==row['bytes'] and digest(b)==row['sha256'] and zi.file_size==len(b))
        check('export.mode.'+name, stat.S_ISREG(zi.external_attr>>16) and stat.S_IMODE(zi.external_attr>>16) in (0o444,0o600,0o644))
    check('selected.exact_count', bindings['actual_selected_members']==bindings['expected_selected_members']==21 and bindings['genuine_missing_members']==[] and len(bindings['bindings'])==21)
    for row in bindings['bindings']:
        b=archive.read(row['path']);zi=archive.getinfo(row['path'])
        check('selected.exact.'+row['path'], (len(b),digest(b),git(b),zi.external_attr>>16,f'{zi.CRC:08x}')==(row['bytes'],row['sha256'],row['git_blob_sha1'],row['original_zip_mode'],row['CRC32']) and (ROOT/'selected_originals'/row['path']).read_bytes()==b)
    pins_body=archive.read(BOOT+'/gate_pins.json'); pins=json.loads(pins_body)
    check('active.pins_exact_remote_readback', pins_body==(ACTIVE/'gate_pins.json').read_bytes())
    check('active.current_authority', pins['enabled'] is True and pins['native_task_fence']==3 and pins['activation_blockers']==[] and pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':'0d2a917ac9a5de61481a90542d785d83babb6f7b362bba1fa9942e02487d5a43'})
    check('active.current_control_exact', archive.read(BOOT+'/INDEPENDENT_CONTROL_REVIEW.json')==(ACTIVE/'INDEPENDENT_CONTROL_REVIEW.json').read_bytes())
    omissions=local_json(PREP/'PIN_EXPORT_DATA_MODEL.json')['omitted_paths']
    check('export.exact_four_omissions', export['omitted_regular_files']==[{'path':BOOT+'/'+p,'reason':'not_the_new_object'} for p in omissions])
    check('active.pin_count',len(pins['files'])==2391)
    for name,sha in pins['files'].items():
        full=BOOT+'/'+name
        check('pin.'+name, full not in nameset if name in omissions else full in nameset and digest(archive.read(full))==sha)
    run_body=archive.read(WORK+'/evidence/run.json');run=json.loads(run_body)
    check('run.head_status',run['source_commit']==HEAD and run['status']=='passed')
    check('run.active_pins',run['pins_sha256']==digest(pins_body)=='5e92cb6503c0cf57b9e736ae2879e05f1092e675772a0a8dd50d50325132dbe4')
    scope={'accepted_inputs':51,'new_modules':3,'new_endpoints':3,'native_stages':9}
    check('run.scope',run['scope']==pins['new_scope']==scope and len(run['targets'])==3 and len(run['stages'])==9 and run['native_processes_started']==run['native_launch_attempts']==9)
    check('run.no_old_or_canonical',all(run[k]==0 for k in ['old_source_compilations','old_replays','canonical_key_updates','version_probes']) and run['canonical_activation'] is False)
    accepted=json.loads(archive.read(BOOT+'/accepted_imports.json'))
    snapshot={x['module'].replace('.','/')+'.olean':x['object']['sha256'] for x in accepted['imports']}
    check('run.exact51',len(snapshot)==51 and run['accepted_import_count']==51 and run['accepted_import_snapshot']==snapshot)
    check('run.exact51links',len(run['accepted_import_links'])==51 and {k:v['object_sha256'] for k,v in run['accepted_import_links'].items()}==snapshot and all(v['target']=='/home/runner/work/_temp/'+WORK+'-imports/'+k for k,v in run['accepted_import_links'].items()))
    graph=json.loads(archive.read(BOOT+'/EXACT_SOURCE_CLOSURE.json'))
    check('run.graph54',run['source_graph']==graph['graph'] and len(run['source_graph'])==54 and graph['total_nodes']==54 and graph['project_edges']==90 and graph['standard_edges']==5)
    intake_body=archive.read(WORK+'/evidence/imports/intake.json')
    check('run.original_intake',digest(intake_body)==run['intake_sha256']=='25b24dbec720a8b55b314fa07b1895ce964529dd5e9bfe57be3db6c16b202dd0' and (ROOT/'selected_originals'/WORK/'evidence/imports/intake.json').read_bytes()==intake_body)
    check('run.lean_path',run['lean_path']=='/home/runner/work/_temp/'+WORK+'/objects' and run['project_lean_roots']==[run['lean_path']])
    check('run.runtime',run['runtime']==pins['runtime'])
    check('run.pinned_compiler',run['runtime']['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    check('run.unknown_original_fields_preserved',run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
    runtime_guard('run.before',run['runtime_inventory_before_native'])
    eps=json.loads(archive.read(BOOT+'/ENDPOINTS.json'))['endpoints']
    allowed=[];cumulative={}
    expected_object_hashes=['e1dbeac37c8f794f8e6fe57c88219d4f72d280b90cc5e85c15dd725f9ac954fe','1f5421762b6fd5cb887c26cc87f1045645e3ea46b00faecd3cd07eb5ba7e07fe','0c0a1cbc84d6b3153d2ae9bd84e62cc3b65cbc10feba33f029aee56527b4dbc8']
    for i,(target,actual,ep) in enumerate(zip(pins['targets'],run['targets'],eps)):
        module=target['module'];stem=module.split('.')[-1];mp=module.replace('.','/');name=target['endpoints'][0]
        check(stem+'.identity',module==actual['module']==ep['module'] and name==ep['endpoint'] and actual['status']=='passed')
        source_name=WORK+'/lean/'+mp+'.lean';audit_name=WORK+'/lean/Audits/'+stem+'.lean';object_name=WORK+'/objects/'+mp+'.olean';allowed.append(object_name)
        source=archive.read(source_name);audit=archive.read(audit_name);obj=archive.read(object_name)
        check(stem+'.source_exact',source==archive.read(BOOT+'/'+target['source_file']) and len(source)==target['source_bytes']==ep['source_bytes'] and digest(source)==target['source_sha256']==actual['source_sha256']==ep['source_sha256'])
        check(stem+'.audit_exact',audit==archive.read(BOOT+'/'+target['audit_file']) and len(audit)==target['audit_bytes']==ep['audit_bytes'] and digest(audit)==target['audit_sha256']==actual['audit_sha256']==ep['audit_sha256'])
        check(stem+'.object_exact',digest(obj)==actual['object_sha256']==expected_object_hashes[i] and (ROOT/'selected_originals'/object_name).read_bytes()==obj)
        check(stem+'.literal_full_type',ep['literal_type'] in source.decode() and ep['audit_literal_type'] in audit.decode() and digest(ep['literal_type'].encode())==ep['literal_type_sha256'] and digest(ep['audit_literal_type'].encode())==ep['audit_literal_type_sha256'])
        check(stem+'.original_public_scope',(ep['original_binders'],ep['original_premises'],ep['conclusion_implications'],ep['additional_public_premises'])==(17,14,5,0) and ep['literal_type'].startswith(ep['public_telescope']))
        authority=pins['source_authorities'][module];review_body=archive.read(BOOT+'/'+authority['file']);review=json.loads(review_body)
        check(stem+'.genuine_source_review',len(review_body)==authority['bytes'] and digest(review_body)==authority['sha256'] and git(review_body)==authority['git_blob_sha1'] and review['complete_source_type']==ep['literal_type'] and review['complete_literal_audit_type']==ep['audit_literal_type'] and review['public_telescope']==ep['public_telescope'])
        check(stem+'.no_prohibited_declarations',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',source.decode()+'\n'+audit.decode()))
        check(stem+'.actual_axioms',actual['endpoint_axioms']=={name:AXIOMS} and actual['trace_sha256'] is None and actual['canonical_replay_key'] is None)
        cumulative[mp+'.olean']=digest(obj)
        for j,stage_name in enumerate(['compile','official_replay','imported_audit']):
            st=run['stages'][3*i+j];prefix=stem+'.'+stage_name;log=archive.read(WORK+'/evidence/'+st['log'])
            check(prefix+'.result',st['module']==module and st['stage']==stage_name and st['status']=='passed' and st['returncode']==0 and 0<=st['seconds']<1200)
            check(prefix+'.log',digest(log)==st['log_sha256'])
            if stage_name=='official_replay':
                check(prefix+'.command',len(st['command'])==2 and st['command'][0].endswith('/checker/.lake/build/bin/lean4checker') and st['command'][1]==module)
                check(prefix+'.empty_success_log',log==b'')
            else:
                expected_tail=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
                expected_tail+=['-o',run['lean_path']+'/'+mp+'.olean',mp+'.lean'] if stage_name=='compile' else ['Audits/'+stem+'.lean']
                check(prefix+'.command',st['command'][0].endswith('/toolchain/bin/lean') and st['command'][1:]==expected_tail)
                normalized=' '.join(log.decode().split())
                check(prefix+'.full_endpoint_standard_axioms',normalized=="'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]")
            check(prefix+'.cwd',st['cwd']=='/home/runner/work/_temp/'+WORK+'/lean')
            post=st['postcheck']
            check(prefix+'.unchanged51',post['status']=='passed' and post['accepted_import_count']==post['actual_link_count']==51 and post['restored_objects']=={'status':'passed','count':51} and post['mode_failures']==[] and post['failures']==[])
            check(prefix+'.cumulative_objects',post['new_object_hashes']==cumulative)
            runtime_guard(prefix+'.runtime',post['runtime'])
        target_records.append({'label':target['label'],'module':module,'endpoint':name,'source_member':source_name,'audit_member':audit_name,'object_member':object_name,'source_bytes':len(source),'source_sha256':digest(source),'audit_bytes':len(audit),'audit_sha256':digest(audit),'object_bytes':len(obj),'object_sha256':digest(obj),'object_git_blob_sha1':git(obj),'original_zip_mode':archive.getinfo(object_name).external_attr>>16,'permission_mode':stat.S_IMODE(archive.getinfo(object_name).external_attr>>16),'literal_type':ep['literal_type'],'expanded_literal_audit_type':ep['audit_literal_type'],'public_telescope':ep['public_telescope'],'original_binders':17,'original_premises':14,'conclusion_implications':5,'additional_public_premises':0,'genuine_source_review':authority,'actual_stages':run['stages'][3*i:3*i+3],'endpoint_axioms':actual['endpoint_axioms'],'new_result':ep['new_result']})
    check('export.only_three_new_objects',sorted(n for n in names if n.endswith('.olean'))==sorted(allowed)==export['allowed_new_objects'])
    check('run.latest_postcheck',run['latest_postcheck']==run['stages'][-1]['postcheck'])

report={'schema':1,'status':'PASS_ROOT_ORIGINAL_NATIVE_VERIFICATION' if all(x['pass'] for x in checks) else 'FAIL_ROOT_ORIGINAL_NATIVE_VERIFICATION','P196':'UNDECIDED','execution_basis':'Pure data verification of already held complete original archive bytes; no Lean, controller, mathematical model, or original provider call.','original_run':{'run':52013113350,'job':160819869876,'attempt':1,'head':HEAD},'scope':{'accepted_inputs':51,'new_modules':3,'full_endpoints':3,'native_stages':9},'original_carriers':{'outer_bytes':len(outer_bytes),'outer_sha256':digest(outer_bytes),'sealed_bytes':len(sealed_bytes),'sealed_sha256':digest(sealed_bytes),'complete_members':2513},'original_acquisitions':{'LOG':1,'LOG_outcome':'transport_closed_no_complete_string_no_retry','ART':1,'ART_closed':True},'native_execution_by_this_verifier':0,'original_provider_calls_by_this_verifier':0,'checks':checks,'check_count':len(checks),'failed_checks':[x for x in checks if not x['pass']],'targets':target_records,'native_acceptance_requires_custody_publication':True}
(ROOT/'ROOT_ORIGINAL_NATIVE_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':report['failed_checks'],'targets':[{'module':x['module'],'object_bytes':x['object_bytes'],'object_sha256':x['object_sha256']} for x in target_records]},ensure_ascii=False))
raise SystemExit(0 if not report['failed_checks'] else 1)
