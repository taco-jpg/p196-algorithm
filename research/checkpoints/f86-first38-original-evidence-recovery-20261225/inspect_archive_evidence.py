#!/usr/bin/env python3
"""Data-only inspection of an already acquired archive; no project code is executed."""
import ast
import hashlib
import io
import json
import pathlib
import re
import stat
import zipfile
import zlib

BASE = pathlib.Path('/home/agent/uniform_first38_recovery_0001')
SAVED = pathlib.Path('/workspace/scratch/f86b97150128/recovery_v132/first38/P196_First38_Simp_Original_51887010101.zip')
AUTH = pathlib.Path('/home/agent/cap_first38_success_custody_0001/AUTHENTICATED_GIT_METADATA.json')
HEAD = '188a5fc064a456c1c590a251c95052ea7e8745ca'
BP = 'r64-five-nine-eighth-first-bootstrap/'
NP = 'r64-five-nine-eighth-first-native/'
MOD = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport'
END = MOD + '.actual196_0001000_eleven_five_nine_eighth_first_support'
STEM = 'OuterElevenFiveNineEighthFirstSupport'
EXPECTED_SCOPE = {'accepted_inputs':38,'new_modules':1,'new_endpoints':1,'native_stages':3}
EXPECTED_LIMITS = {'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
checks = []

def sha(b):
    return hashlib.sha256(b).hexdigest()

def git(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

def ck(name, value):
    checks.append({'check':name,'pass':bool(value)})
    if not value:
        raise AssertionError(name)

def body_id(b):
    return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':git(b)}

def main():
    outer = SAVED.read_bytes()
    ck('saved original outer identity',len(outer)==22269049 and sha(outer)=='69944fd931418d64b60700f4db9cb05a88f3fcd822030e620d09a0e158885c55')
    with zipfile.ZipFile(io.BytesIO(outer)) as z:
        ck('one exact outer member',z.namelist()==['r64-five-nine-eighth-first-native-evidence.zip'])
        ck('outer CRC',z.testzip() is None)
        inner=z.read(z.namelist()[0])
    ck('exact original inner identity',len(inner)==22642476 and sha(inner)=='10e233188b84cb0352042c31158844629bf31d6c8b32c13ca48d767ffea0a37f')
    material={}
    inventory=[]
    with zipfile.ZipFile(io.BytesIO(inner)) as z:
        infos=z.infolist()
        ck('exact original member census',len(infos)==1244 and len({x.filename for x in infos})==1244)
        ck('bounded expanded archive',sum(x.file_size for x in infos)<=512*1024*1024 and max(x.file_size for x in infos)<=64*1024*1024)
        for info in infos:
            p=pathlib.PurePosixPath(info.filename)
            ck('safe regular member '+info.filename,not p.is_absolute() and '..' not in p.parts and '\\' not in info.filename and not info.is_dir() and stat.S_IFMT(info.external_attr>>16)==stat.S_IFREG)
            ck('no private transfer member '+info.filename,p.name!='TRANSFER_PRIVATE.json')
            b=z.read(info)
            ck('exact CRC and size '+info.filename,len(b)==info.file_size and zlib.crc32(b)&0xffffffff==info.CRC)
            material[info.filename]=b
            inventory.append({'path':info.filename,**body_id(b),'mode':format(info.external_attr>>16,'06o'),'crc32':format(info.CRC,'08x')})
    def j(path): return json.loads(material[path])
    em='r64-five-nine-eighth-first-native-export-manifest.json'
    export=j(em)
    ck('export member census and closure',len(export['members'])==1243 and set(export['members'])==set(material)-{em})
    ck('sealed job status',export['job_status']=='success')
    ck('honest archive omissions',export['old_import_roots_exported'] is False and export['provider_cache_exported'] is False and export['runtime_binary_archive_exported'] is False)
    for name,rec in export['members'].items():
        ck('export bytes and hash '+name,rec=={'bytes':len(material[name]),'sha256':sha(material[name])})
    ck('no current console or metadata member',not any(pathlib.PurePosixPath(n).name in {'ORIGINAL_JOB.log','ORIGINAL_METADATA.json'} and not n.startswith(BP) for n in material))

    auth_bytes=AUTH.read_bytes()
    ck('retained Git metadata has exact published identity',len(auth_bytes)==1322081 and sha(auth_bytes)=='27f2a1495630aaa60b1fc73c47adae0fb039eb889300833677b7c797adba3c57')
    auth=json.loads(auth_bytes)
    ck('retained Git metadata actual activation',auth['actual_head']['sha']==HEAD)
    tree=auth['packet_tree']
    ck('complete authenticated recursive packet tree',tree['truncated'] is False and tree['sha']=='70abce678b1455d84921fb74a2832ebeed4d29b3')
    blobs={x['path']:x for x in tree['tree'] if x['type']=='blob'}
    boot={n[len(BP):]:b for n,b in material.items() if n.startswith(BP)}
    ck('all 1053 current bootstrap bodies preserved',len(blobs)==1053 and set(boot)==set(blobs))
    for name,row in blobs.items():
        b=boot[name]
        ck('original Git bootstrap binding '+name,len(b)==row['size'] and git(b)==row['sha'] and row['mode']=='100644')
    pins=json.loads(boot['gate_pins.json'])
    ck('operative enabled schema and scope',pins['enabled'] is True and pins['schema']=='p196-r64-five-nine-eighth-native-v1' and pins['new_scope']==EXPECTED_SCOPE)
    ck('operative limits and pinned Lean version',pins['limits']==EXPECTED_LIMITS and pins['toolchain']=='leanprover/lean4:v4.19.0')
    ck('original fence and blockers',pins['native_task_fence']==4 and pins['activation_blockers']==[])
    ck('complete operative pin set',len(pins['files'])==1052 and set(pins['files'])==set(boot)-{'gate_pins.json'})
    for name,h in pins['files'].items(): ck('operative SHA256 '+name,sha(boot[name])==h)
    control=json.loads(boot['INDEPENDENT_CONTROL_REVIEW.json'])
    ck('genuine control approval bytes',boot['INDEPENDENT_CONTROL_REVIEW.json'].decode()==auth['control_review_origin']['text'] and sha(boot['INDEPENDENT_CONTROL_REVIEW.json'])=='7bbc92dd56dfe2334f150d54693fb3bcc1d722972b38051e2b41d9ca194d5d42')
    ck('genuine current control status',control['status']=='PASS_FIVE_NINE_EIGHTH_FIRST38_SOURCE_CONTROL_REVIEW_INACTIVE' and control['approved_scope']==EXPECTED_SCOPE and control['approved_limits']==EXPECTED_LIMITS)
    ck('exact immutable approval map',control['approved_immutable_input_sha256']=={k:v for k,v in pins['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'})
    for name,h in control['approved_code_sha256'].items(): ck('approved code identity '+name,sha(boot[name])==h)
    workflow=boot['WORKFLOW.yml'].decode()
    ck('exact active reviewed workflow',workflow==auth['workflow_body'] and sha(boot['WORKFLOW.yml'])==control['approved_workflow_sha256'])
    source_review=json.loads(auth['source_review_origin']['text'])
    ck('actual source authority byte match',boot['source_reviews/SIMP_REPAIR_INDEPENDENT_SOURCE_REVIEW.json'].decode()==auth['source_review_origin']['text'])
    ck('genuine full source review contract',source_review['status']=='PASS_UNCOMPILED' and source_review['original_binders']==19 and source_review['original_premises']==16 and source_review['endpoint']==END)
    target=pins['targets'][0]
    ck('single exact target',len(pins['targets'])==1 and target['module']==MOD and target['endpoints']==[END])
    source=material[NP+'lean/'+MOD.replace('.','/')+'.lean']
    audit=material[NP+'lean/Audits/'+STEM+'.lean']
    objname=NP+'objects/'+MOD.replace('.','/')+'.olean'
    obj=material[objname]
    ck('exact original source',len(source)==20353 and sha(source)=='c0875e6205c92e08a24e75e7827240308461e07403b71deef7a95d0ef46db30b' and source==boot[target['source_file']])
    ck('exact expanded original full audit',len(audit)==2197 and sha(audit)=='e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3' and audit==boot[target['audit_file']] and audit.decode()==source_review['full_audit_text'])
    ck('exact original raw object',len(obj)==1175304 and sha(obj)=='607446be338b8d0f4928b34b1b86bb91f1e2a38f625de51068424dc7167de6eb' and git(obj)=='0760b38ce10cd65b86abfef3324619c433448aee')
    run=j(NP+'evidence/run.json')
    ck('sealed exact native acceptance gate',run['status']=='passed' and run['source_commit']==HEAD and run['pins_sha256']==sha(boot['gate_pins.json']) and run['scope']==EXPECTED_SCOPE)
    ck('exact native census',run['native_processes_started']==run['native_launch_attempts']==3 and len(run['stages'])==3 and len(run['targets'])==1)
    ck('no old proof work',all(run[k]==0 for k in ['old_source_compilations','old_replays','canonical_key_updates','old_seventh_source_compilations','old_seventh_replays','old_middle_source_compilations','old_middle_replays','old_five_nine_source_compilations','old_five_nine_replays','version_probes']) and run['canonical_activation'] is False)
    ck('pinned current runtime',run['runtime']==pins['runtime'] and run['runtime']['inventory']['sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9')
    cwd='/home/runner/work/_temp/r64-five-nine-eighth-first-native/lean'
    compiler='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
    checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
    flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
    commands=[[compiler,*flags,'-o','/home/runner/work/_temp/'+objname,MOD.replace('.','/')+'.lean'],[checker,MOD],[compiler,*flags,'Audits/'+STEM+'.lean']]
    axioms=['propext','Classical.choice','Quot.sound']
    axiom_output=("'"+END+"' depends on axioms: [propext, Classical.choice, Quot.sound]\n")
    for i,s in enumerate(run['stages']):
        label=['compile','official_replay','imported_audit'][i]
        ck('original stage command '+label,s['module']==MOD and s['stage']==label and s['command']==commands[i] and s['cwd']==cwd)
        ck('original stage result '+label,s['returncode']==0 and s['status']=='passed' and 0<s['seconds']<1200 and not s.get('timeout',False))
        log=material[NP+'evidence/'+s['log']]
        ck('stage log hash '+label,sha(log)==s['log_sha256'])
        if label=='official_replay': ck('exact empty replay output',log==b'')
        else:
            text=log.decode()
            ck('exact one ordinary axiom report '+label,re.sub(r'\s+',' ',text).strip()==re.sub(r'\s+',' ',axiom_output).strip() and 'sorryAx' not in text)
    accepted=run['targets'][0]
    ck('same original object and full endpoint audit',accepted['status']=='passed' and accepted['module']==MOD and accepted['source_sha256']==sha(source) and accepted['audit_sha256']==sha(audit) and accepted['object_sha256']==sha(obj) and accepted['endpoint_axioms']=={END:axioms})
    ck('original null authority fields preserved',accepted['trace_sha256'] is None and accepted['canonical_replay_key'] is None and run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
    manifest=json.loads(boot['accepted_imports.json'])
    ck('manifest pins',sha(boot['accepted_imports.json'])==pins['closure']['sha256'] and run['accepted_import_count']==38 and len(run['accepted_import_snapshot'])==38)
    for i,pc in enumerate([s['postcheck'] for s in run['stages']]+[run['latest_postcheck']]):
        ck('sealed fail-closed original postcheck '+str(i),pc['status']=='passed' and pc['accepted_import_count']==38 and pc['actual_link_count']==38 and pc['failures']==[] and pc['mode_failures']==[])
        for key,count in [('restored_objects',38),('original35_objects',35),('original36_objects',36),('original37_objects',37)]: ck('sealed root preservation '+str(i)+' '+key,pc[key]=={'status':'passed','count':count})
        rt=pc['runtime']
        ck('sealed complete runtime guard '+str(i),rt['status']=='passed' and rt['actual_entries']==5151 and rt['declared_records']==5145 and rt['declared_regular_files']==4672 and rt['expected_records_sha256']==rt['actual_records_sha256'] and rt['missing']==rt['extra']==rt['changed']==[])
        ck('same emitted object postcheck '+str(i),pc['new_object_hashes']=={MOD.replace('.','/')+'.olean':sha(obj)})
    ck('before-native runtime passed',run['runtime_inventory_before_native']['status']=='passed' and run['runtime_inventory_before_native']['actual_entries']==5151)
    controller=boot['run_gate.py'].decode()
    ast.parse(controller)
    helper=boot['runtime_helpers.py'].decode()
    ast.parse(helper)
    ck('all physical-root failures propagate','if (result["restored_objects"]["status"] != "passed"' in controller and 'or result["original37_objects"]["status"] != "passed"):\n            result["status"] = "failed"' in controller)
    ck('runtime failure propagates','if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in controller and 'need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")' in controller)
    ck('postcheck before stage pass return','row["postcheck"] = postcheck(' in controller and controller.index('row["postcheck"] = postcheck(')<controller.index('if row["returncode"] != 0:\n                raise RuntimeError("Actual stage failure: "'))
    ck('actual native scope gate retained','need(len(record["targets"]) == 1 and len(record["stages"]) == 3' in controller and 'record["status"] = "passed"' in controller)
    ck('original resource implementation','resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)' in helper and 'resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)' in helper and 'resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)' in helper and 'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})' in helper)
    ck('original seal precedes console projection',workflow.index("with zipfile.ZipFile(out,'w'")<workflow.index('# Read-only byte projection after the original archive has been sealed.'))
    ck('console projection has explicit non-acceptance semantics',"'native_acceptance_claimed':False" in workflow and '# Projection failure never changes the sealed artifact or native acceptance.' in workflow)
    report={'schema':1,'status':'PASS_DATA_INSPECTION_ONLY_NO_ADMISSION','check_count':len(checks),'all_pass':True,'checks':checks,'archive':{'outer':body_id(outer),'inner':body_id(inner),'members':len(material),'exported_payloads':len(export['members'])},'bootstrap':{'head':HEAD,'complete_bodies':len(boot),'pins':len(pins['files']),'immutable_approvals':len(control['approved_immutable_input_sha256']),'original_tree':tree['sha']},'scope':EXPECTED_SCOPE,'limits':EXPECTED_LIMITS,'native_stages':[{'stage':s['stage'],'command':s['command'],'returncode':s['returncode'],'seconds':s['seconds'],'log_sha256':s['log_sha256']} for s in run['stages']],'selected_object':body_id(obj),'source':body_id(source),'audit':body_id(audit),'archive_member_identities':inventory,'qualifications':['The current original job log and separately captured provider metadata remain missing.','This inspection reads retained source, object, stage logs, runtime manifests and original physical-guard records as data. It does not reconstruct or freshly verify vanished runtime/import-root filesystem bytes.','Original source compilation, official same-object replay and expanded imported audit are original observed receipts, never repeated here.','No admission, canonical key, accepted-input provider or workflow is created by this proposal.'],'actions':{'original_log_requests':0,'original_artifact_requests':0,'library_materializations':0,'Lean':0,'checker':0,'controller':0,'project_helper':0,'model':0,'ref_mutations':0,'TRANSFER_PRIVATE_open':0}}
    (BASE/'ARCHIVE_DATA_INSPECTION.json').write_text(json.dumps(report,indent=2)+'\n')
    selected={'workflow':workflow,'controller_postcheck':'\n'.join(controller.splitlines()[673:699])+'\n','controller_stage_and_acceptance':'\n'.join(controller.splitlines()[756:847])+'\n','workflow_sealing_projection':'\n'.join(workflow.splitlines()[112:232])+'\n','input_identities':{k:body_id(boot[k]) for k in ['run_gate.py','WORKFLOW.yml','runtime_helpers.py','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json']}}
    (BASE/'ORIGINAL_ACCEPTANCE_CLAUSES.json').write_text(json.dumps(selected,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'checks':len(checks),'members':len(material),'bootstrap':len(boot),'object':body_id(obj)}))

if __name__=='__main__':
    try:
        main()
    except Exception as exc:
        (BASE/'DATA_INSPECTION_FAILURE.json').write_text(json.dumps({'schema':1,'status':'REVIEWER_DATA_CHECK_FAILED','error':repr(exc),'checks':checks},indent=2)+'\n')
        raise
