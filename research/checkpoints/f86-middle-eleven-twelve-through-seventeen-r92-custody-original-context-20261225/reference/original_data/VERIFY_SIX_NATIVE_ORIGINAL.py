"""Verify a saved complete original inner ZIP using frozen current context.

This is a read-only evidence verifier. It never launches Lean, restores providers,
downloads artifacts, invokes a compact decoder, or modifies accepted objects.
Root supplies the original inner ZIP after one documented acquisition and binds
its exact hash/bytes, actual run, genuine controls, and active pins in the context.
"""
import hashlib,json,re,stat,sys,zipfile,zlib
from pathlib import Path,PurePosixPath

FLAGS=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
STAGES=['compile','official_replay','imported_audit']
ALLOWED_AXIOMS={'propext','Classical.choice','Quot.sound'}

def unique(pairs):
    out={}
    for k,v in pairs:
        if k in out: raise ValueError('Duplicate JSON key: '+k)
        out[k]=v
    return out

def read_json(raw): return json.loads(raw,object_pairs_hook=unique)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def file_sha(path):
    with Path(path).open('rb') as stream: return hashlib.file_digest(stream,'sha256').hexdigest()
def safe(name):
    p=PurePosixPath(name)
    return bool(name) and '\\' not in name and '\0' not in name and not p.is_absolute() and '..' not in p.parts and p.as_posix()==name

def verify_saved_six_original(archive_path,context):
    checks=[]
    def check(name,condition,detail=None):
        row={'name':name,'passed':bool(condition)}
        if detail is not None:row['detail']=detail
        checks.append(row)
        if not condition:raise ValueError(name)
    check('context.actual.phase',context['status']=='ROOT_BOUND_ACTUAL_SIX_NATIVE_ORIGINAL')
    actual=context['actual'];authority=context['authority'];targets=context['targets'];runtime=context['runtime'];limits=context['limits']
    check('context.scope',context['scope']=={'accepted_inputs':63,'new_modules':6,'new_endpoints':6,'native_stages':18})
    check('context.targets',len(targets)==6 and len({t['module'] for t in targets})==6)
    check('context.current_authority',authority['admission_commit']=='80d5d0478ead9764872842ab226d3011ac2d5867'
          and authority['control_review_commit'] is not None and re.fullmatch('[0-9a-f]{40}',authority['control_review_commit']) is not None
          and authority['current_original_code_context_review_commit'] is not None
          and re.fullmatch('[0-9a-f]{40}',authority['current_original_code_context_review_commit']) is not None)
    check('actual.identity',type(actual['run_id']) is int and type(actual['job_id']) is int and type(actual['workflow_id']) is int
          and actual['attempt']==1 and re.fullmatch('[0-9a-f]{40}',actual['head']) is not None
          and actual['branch']==context['route']['branch'] and actual['conclusion']=='success')
    check('actual.acquisition_provenance',actual['acquisition_owner']=='Root64 / bowen'
          and type(actual['original_acquisitions']) is int and actual['original_acquisitions']==1
          and actual['acquisition_kind']=='saved_original_artifact'
          and actual['provider_log_requests']==0 and actual['provider_artifact_requests']==1
          and actual['compact_decoder_invocations']==0 and actual['prior_originals_reacquired']==0)
    check('resource_contract',limits=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
    archive_path=Path(archive_path)
    check('archive.regular',archive_path.is_file() and not archive_path.is_symlink())
    check('archive.exact_bytes',archive_path.stat().st_size==actual['inner_archive']['bytes'])
    check('archive.exact_sha256',file_sha(archive_path)==actual['inner_archive']['sha256'])
    prefix=context['projection']['prefix'];native=prefix+'-native/';bootstrap=prefix+'-bootstrap/'
    with zipfile.ZipFile(archive_path) as z:
        infos=z.infolist();names=[x.filename for x in infos]
        check('archive.unique_safe_members',len(names)==len(set(names)) and all(safe(n) for n in names))
        check('archive.regular_modes',all(not x.is_dir() and stat.S_IFMT(x.external_attr>>16) in (0,stat.S_IFREG) for x in infos))
        metadata={}
        for info in infos:
            digest=hashlib.sha256();crc=0;size=0
            with z.open(info) as stream:
                for chunk in iter(lambda:stream.read(1048576),b''):
                    digest.update(chunk);crc=zlib.crc32(chunk,crc);size+=len(chunk)
            check('archive.member_integrity.'+info.filename,size==info.file_size and crc&0xffffffff==info.CRC)
            metadata[info.filename]={'bytes':size,'sha256':digest.hexdigest(),'crc32':format(info.CRC,'08x'),
                'original_zip_mode_raw':info.external_attr>>16,'original_permission_mode':stat.S_IMODE(info.external_attr>>16)}
        export_name=prefix+'-native-export-manifest.json'
        check('export.present',export_name in metadata)
        export=read_json(z.read(export_name));members=export['members']
        check('export.schema_status',export['schema']==context['projection']['export_schema'] and export['job_status']=='success')
        check('export.complete_inventory',set(members)==set(metadata)-{export_name})
        for name,rec in members.items():
            check('export.member.'+name,rec=={k:metadata[name][k] for k in ('bytes','sha256')})
        check('export.no_old_objects',export['old_import_roots_exported'] is False and export['provider_cache_exported'] is False
              and export['runtime_binary_archive_exported'] is False)
        check('export.new_objects_allowlist',export['allowed_new_objects']==context['projection']['allowed_new_objects']
              and {n for n in names if n.endswith('.olean')}==set(export['allowed_new_objects']))
        check('export.all39_required_members',all(n in metadata for n in context['projection']['expected_paths'])
              and len(context['projection']['expected_paths'])==39)
        bootstrap_status=read_json(z.read(prefix+'-runtime-bootstrap-status.json'))
        check('runtime.bootstrap_exits',bootstrap_status['status']=='passed'
              and bootstrap_status['parent_exit']==bootstrap_status['download_exit']==bootstrap_status['hydration_exit']==0
              and bootstrap_status['native_processes_started']==0)
        hydration=read_json(z.read(prefix+'-runtime-hydration.json'))
        check('runtime.hydration_receipt',hydration['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH'
              and hydration['artifact_id']==runtime['provider']['artifact_id']==17786433755
              and hydration['artifact_sha256']==runtime['provider']['archive_sha256']
              and hydration['bundle_sha256']==runtime['provider']['original_tar_sha256']
              and hydration['manifest_sha256']==runtime['inventory']['sha256']
              and hydration['records_verified']==5145 and hydration['regular_files_verified']==4672
              and all(hydration[k]==0 for k in ['native_processes_launched','runtime_builds','p196_compilations','p196_replays','proof_acceptance_credit']))
        check('runtime.exported_manifest',metadata['runtime-evidence/runtime_manifest.json']['sha256']==runtime['inventory']['sha256'])
        check('runtime.exported_receipt',metadata['runtime-evidence/export_receipt.json']['sha256']==hydration['export_receipt_sha256'])
        active_pins_raw=z.read(bootstrap+'gate_pins.json');pins=read_json(active_pins_raw)
        check('active.pins_hash',sha(active_pins_raw)==actual['active_pins_sha256'])
        reviewed_raw=context['reviewed_disabled_pins_text'].encode()
        reviewed=read_json(reviewed_raw);reviewed_pin=context['reference_bindings']['gate_pins.json']
        check('active.reviewed_disabled_pins_exact',len(reviewed_raw)==reviewed_pin['bytes'] and sha(reviewed_raw)==reviewed_pin['sha256']
              and hashlib.sha1(b'blob '+str(len(reviewed_raw)).encode()+b'\0'+reviewed_raw).hexdigest()==reviewed_pin['git_blob_sha1']
              and reviewed['enabled'] is False and len(reviewed['activation_blockers'])==2)
        check('active.allowed_field_values',pins['enabled'] is True and pins['activation_blockers']==[]
              and pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':authority['control_review_sha256']}
              and pins['files']['INDEPENDENT_CONTROL_REVIEW.json']==authority['control_review_sha256'])
        inverse=read_json(active_pins_raw)
        inverse['enabled']=reviewed['enabled'];inverse['activation_blockers']=reviewed['activation_blockers']
        inverse['files']['INDEPENDENT_CONTROL_REVIEW.json']=reviewed['files']['INDEPENDENT_CONTROL_REVIEW.json']
        inverse['control_review']=reviewed['control_review']
        check('active.exact_four_field_inverse',inverse==reviewed)
        check('active.pins_scope',pins['enabled'] is True and pins['schema']==context['receipt_schema'][:-8]
              and pins['new_scope']==context['scope'] and pins['limits']==limits and pins['targets']==targets
              and pins['native_task_fence']==context['claim']['fence'] and pins['proposed_branch']==context['route']['branch'])
        for name,expected in pins['files'].items():
            check('bootstrap.pin.'+name,safe(name) and bootstrap+name in metadata and metadata[bootstrap+name]['sha256']==expected)
        check('bootstrap.complete_packet',set(n[len(bootstrap):] for n in names if n.startswith(bootstrap))==set(pins['files'])|{'gate_pins.json'})
        for name,expected in context['reference_bindings'].items():
            if name=='gate_pins.json':continue
            check('current.reference.'+name,bootstrap+name in metadata and metadata[bootstrap+name]['sha256']==expected['sha256']
                  and metadata[bootstrap+name]['bytes']==expected['bytes'])
        controls_raw=z.read(bootstrap+'INDEPENDENT_CONTROL_REVIEW.json');controls=read_json(controls_raw)
        check('controls.exact_identity',sha(controls_raw)==authority['control_review_sha256']
              and pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':authority['control_review_sha256']})
        check('controls.current_maps',controls['status']==context['required_control_status'] and controls['approved_scope']==context['scope']
              and controls['approved_limits']==limits
              and controls['approved_immutable_input_sha256']=={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'}
              and controls['approved_workflow_sha256']==pins['files']['WORKFLOW.yml']
              and controls['approved_code_sha256']=={n:pins['files'][n] for n in context['code_paths']})
        run=read_json(z.read(native+'evidence/run.json'))
        check('run.exact_success',run['schema']==context['receipt_schema'] and run['status']=='passed'
              and run['source_commit']==actual['head'] and run['pins_sha256']==actual['active_pins_sha256'] and run['scope']==context['scope'])
        check('run.exact18_stages',len(run['targets'])==6 and len(run['stages'])==18
              and run['native_processes_started']==18 and run['native_launch_attempts']==18
              and [(r['module'],r['stage']) for r in run['stages']]==[(t['module'],s) for t in targets for s in STAGES])
        check('run.no_old_native',run['old_source_compilations']==0 and run['old_replays']==0 and run['canonical_key_updates']==0 and run['canonical_activation'] is False)
        check('run.accepted63_snapshot',run['accepted_import_count']==63 and run['accepted_import_snapshot']==context['expected_snapshot']
              and len(context['expected_snapshot'])==63 and set(run['accepted_import_links'])==set(context['expected_snapshot']))
        intake_raw=z.read(native+'evidence/imports/intake.json');intake=read_json(intake_raw)
        check('restoration.exact_intake',sha(intake_raw)==run['intake_sha256'] and intake['status']=='passed'
              and intake['native_commands_run']==0 and len(intake['modules'])==63 and intake['object_snapshot']==context['expected_snapshot'])
        manifest=read_json(z.read(bootstrap+'accepted_imports.json'))
        check('restoration.manifest_binding',intake['manifest_sha256']==pins['files']['accepted_imports.json'] and len(manifest['imports'])==63)
        for row in manifest['imports']:
            imported=native+'evidence/imports/'+row['module'].replace('.','/')+'.lean'
            check('restoration.source.'+row['module'],metadata[imported]['sha256']==row['source']['sha256']
                  and metadata[imported]['bytes']==row['source']['bytes'])
        check('restoration.admitted_promotion',intake['exact_admitted63_promotion']['admission_commit']==authority['admission_commit']
              and intake['exact_admitted63_promotion']['part_count']==15 and intake['exact_admitted63_promotion']['old_objects_unchanged']==62)
        check('run.source_graph',run['source_graph']==context['source_graph'] and len(run['source_graph'])==69
              and sum(x in run['source_graph'] for xs in run['source_graph'].values() for x in xs)==106
              and sum(x in ('Std','Init') for xs in run['source_graph'].values() for x in xs)==5)
        check('run.exact_runtime',run['runtime']==runtime and run['version_probes']==0 and run['project_lean_roots']==[run['lean_path']])
        def runtime_check(name,r):
            check(name,r['status']=='passed' and r['manifest_sha256']==runtime['inventory']['sha256']
                  and r['declared_records']==5145 and r['actual_entries']==5151 and r['declared_regular_files']==4672
                  and r['expected_records_sha256']==r['actual_records_sha256']==context['runtime_records_sha256']
                  and r['missing']==[] and r['extra']==[] and r['changed']==[])
        runtime_check('runtime.before',run['runtime_inventory_before_native'])
        selected=[];completed={}
        for index,t in enumerate(targets):
            name=t['module'];short=name.rsplit('.',1)[1];obj_name=native+'objects/'+name.replace('.','/')+'.olean'
            src_name=native+'lean/'+name.replace('.','/')+'.lean';audit_name=native+'lean/Audits/'+short+'.lean'
            src=z.read(src_name);audit=z.read(audit_name)
            check(short+'.source_exact',len(src)==t['source_bytes'] and sha(src)==t['source_sha256'] and src==z.read(bootstrap+t['source_file']))
            check(short+'.audit_exact',len(audit)==t['audit_bytes'] and sha(audit)==t['audit_sha256'] and audit==z.read(bootstrap+t['audit_file']))
            endpoint=context['endpoints'][index];source_text=src.decode();audit_text=audit.decode();marker='theorem '+t['endpoints'][0].rsplit('.',1)[1]
            check(short+'.full_original_types',source_text.count(marker)==1 and audit_text.count('\nexample\n')==1
                  and source_text.split(marker,1)[1].split(' := by',1)[0]==endpoint['complete_source_type']
                  and audit_text.split('\nexample',1)[1].split(' :=',1)[0]==endpoint['complete_literal_audit_type']
                  and endpoint['original_binders']==17 and endpoint['original_premises']==14 and endpoint['original_conclusion_implications']==5
                  and endpoint['additional_public_premises']==0 and endpoint['new_public_premises']==[])
            obj=metadata[obj_name];raw=z.read(obj_name);obj_hash=sha(raw)
            check(short+'.object_regular',len(raw)>0 and obj['original_zip_mode_raw']==33188 and obj['original_permission_mode']==420)
            completed[name.replace('.','/')+'.olean']=obj_hash
            rt=run['targets'][index]
            check(short+'.target_receipt',rt['module']==name and rt['status']=='passed' and rt['source_sha256']==t['source_sha256']
                  and rt['audit_sha256']==t['audit_sha256'] and rt['object_sha256']==obj_hash and rt['trace_sha256'] is None and rt['canonical_replay_key'] is None)
            for offset,stage in enumerate(STAGES):
                row=run['stages'][index*3+offset];log_name=native+'evidence/'+short+'.'+stage+'.log';log=z.read(log_name)
                check(short+'.'+stage+'.actual',row['status']=='passed' and row['returncode']==0 and type(row['seconds']) in (int,float)
                      and 0<=row['seconds']<=1200 and row['log']==short+'.'+stage+'.log' and row['log_sha256']==sha(log))
                command=row['command'];cwd=row['cwd'];lean=str(PurePosixPath(cwd).parent/'objects'/PurePosixPath(name.replace('.','/')+'.olean'))
                expected=[context['compiler'],*FLAGS,'-o',lean,name.replace('.','/')+'.lean'] if stage=='compile' else ([context['checker'],name] if stage=='official_replay' else [context['compiler'],*FLAGS,'Audits/'+short+'.lean'])
                check(short+'.'+stage+'.command',command==expected and cwd.endswith('/'+prefix+'-native/lean'))
                post=row['postcheck']
                check(short+'.'+stage+'.postcheck',post['status']=='passed' and post['accepted_import_count']==63 and post['actual_link_count']==63
                      and post['failures']==[] and post['mode_failures']==[] and post['restored_objects']=={'status':'passed','count':63}
                      and post['new_object_hashes']==completed)
                runtime_check(short+'.'+stage+'.runtime',post['runtime'])
                if stage=='official_replay':
                    check(short+'.official_replay.complete_empty_log',log==b'')
                if stage in ('compile','imported_audit'):
                    match=re.fullmatch(r"\s*'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*",log.decode())
                    check(short+'.'+stage+'.complete_axiom_log',match is not None)
                    printed,words=match.groups();axioms=[x.strip() for x in (words or '').split(',') if x.strip()]
                    check(short+'.'+stage+'.axioms',printed==t['endpoints'][0] and not(set(axioms)-ALLOWED_AXIOMS)
                          and (stage!='imported_audit' or rt['endpoint_axioms']=={printed:axioms}))
            selected.append({'module':name,'source':metadata[src_name],'audit':metadata[audit_name],
                'object':{**obj,'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()},'endpoint_axioms':rt['endpoint_axioms']})
        check('run.final_objects',run['latest_postcheck']['new_object_hashes']==completed and run['latest_postcheck']['status']=='passed')
        runtime_check('runtime.after',run['latest_postcheck']['runtime'])
    return {'schema':1,'status':'PASS_SAVED_SIX_NATIVE_ORIGINAL_DATA','check_count':len(checks),'failed':[],
        'checks':checks,'actual':actual,'scope':context['scope'],'selected_targets':selected,'source_graph':context['source_graph'],
        'accepted63_unchanged':True,'native_acceptance':False,'independent_admission_recommendation_pending':True,
        'execution':{'provider_requests':0,'compact_decoder_invocations':0,'native_processes':0,'controller_executions':0,'read_only_saved_original_verifier':True}}

if __name__=='__main__':
    if len(sys.argv)!=4:raise SystemExit('VERIFY_SIX_NATIVE_ORIGINAL.py SAVED_INNER_ZIP ROOT_BOUND_CONTEXT_JSON REPORT_JSON')
    context=read_json(Path(sys.argv[2]).read_bytes())
    result=verify_saved_six_original(sys.argv[1],context)
    Path(sys.argv[3]).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'check_count':result['check_count'],'failed':0}))
