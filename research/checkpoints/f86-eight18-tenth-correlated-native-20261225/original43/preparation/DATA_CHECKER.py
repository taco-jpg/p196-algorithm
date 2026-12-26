"""Read packet data only. No packet module, helper, provider or native invocation."""
from pathlib import Path
import ast,hashlib,json,re
P=Path('/home/agent/uniform_eight18_gate_0001/packet')
def B(n):return (P/n).read_bytes()
def J(n):return json.loads(B(n))
def H(b):return hashlib.sha256(b).hexdigest()
def G(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
checks=[]
def C(label,v):
    checks.append({'name':label,'passed':bool(v)})
    assert v,label
pins=J('gate_pins.json');m=J('accepted_imports.json');old=J('original42/accepted_imports.json')
out=J('accepted_eight49/OUTCOME.json');run=J('accepted_eight49/run.json')
op=J('accepted_eight49/gate_pins.json');cr=J('accepted_eight49/INDEPENDENT_CONTROL_REVIEW.json')
ar=J('accepted_eight49/INDEPENDENT_ACTUAL_REVIEW.json');ex=J('accepted_eight49/export_manifest.json')
row=m['imports'][-1];oa=row['original_acceptance'];name=row['module'];endpoint=out['endpoint']
prefix='r64-eight-four-nine-next-native'
scope={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3}
code=('run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py')
C('current43 source projection',{k:v for k,v in m.items() if k not in ('enabled','purpose')}=={k:v for k,v in J('eight18_source/ACCEPTED_INPUTS43.json').items() if k not in ('enabled','purpose')})
C('ordered42 equal',m['imports'][:-1]==old['imports'])
C('provider map equal',m['providers']==old['providers'])
C('authority originals preserved',m['authority']=={**old['authority'],'historical42_authority_unchanged':True,'current_extension':'eight49_extension_authority','source_only_no_controller_claim':True})
C('disabled current gate',pins['enabled'] is False and m['enabled'] is True)
C('original admission',row==J('accepted_eight49/NEW_REUSE_RECORD.json')==J('eight18_source/ADMISSION_BINDING.json')['row'])
C('original scope',run['scope']==out['scope']==op['new_scope']==ar['scope']==scope)
C('original pins',run['pins_sha256']==H(B('accepted_eight49/gate_pins.json')))
C('original control map',cr['approved_immutable_input_sha256']=={k:v for k,v in op['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'})
C('original control code',cr['approved_code_sha256']=={k:op['files'][k] for k in code})
C('original control descriptor',op['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':H(B('accepted_eight49/INDEPENDENT_CONTROL_REVIEW.json'))})
C('original custody',ar['status']=='PASS_INDEPENDENT_ORIGINAL_EIGHT49_CUSTODY' and ar['check_count']==19822 and ar['all_checks_passed'] is True and ar['blocking_findings']==[])
C('original run authority',ar['original_run']==out['original']==oa['original'])
C('original runtime limits',run['runtime']==op['runtime']==pins['runtime'] and op['limits']==pins['limits'])
C('original42 closure pin',op['closure']=={'file':'accepted_imports.json','sha256':H(B('original42/accepted_imports.json')),'expected_import_count':42})
C('original42 runtime authority',run['original_acceptance_authority']==old['authority'])
C('original intake',run['intake_sha256']==H(B('accepted_eight49/intake.json')))
C('original42 object snapshot',run['accepted_import_snapshot']=={r['module'].replace('.','/')+'.olean':r['object']['sha256'] for r in old['imports']})
C('original43 graph',run['source_graph']=={**{r['module']:r['imports'] for r in old['imports']},name:row['imports']})
C('original target',run['targets']==[oa['original_target']] and run['targets'][0]==J('ACCEPTED43_HANDOFF.json')['original_target_record'])
C('original stage vector',[(s['module'],s['stage']) for s in run['stages']]==[(name,s) for s in ('compile','official_replay','imported_audit')])
C('original stages body',run['stages']==oa['original_stage_records'] and len(out['stages'])==3)
C('old execution zero',run['native_processes_started']==run['native_launch_attempts']==3 and run['old_source_compilations']==run['old_replays']==run['canonical_key_updates']==run['version_probes']==0)
C('original unknown runtime',run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
C('export inventory',len(ex['members'])==840 and out['archive_members']==841 and ex['job_status']=='success')
C('mode unknown retained',row['source']['original_mode'] is None and oa['original_source_mode'] is None and row['object']['original_mode']==oa['original_object_mode']==420)
for k in ('trace_provider','original_provider_replay_key','original_canonical_replay_key','original_trace_sha256'):C('null '+k,oa[k] is None)
for role,folder,suffix in [('source','lean','.lean'),('object','objects','.olean')]:
    member=prefix+'/'+folder+'/'+name.replace('.','/')+suffix;s=row[role];meta=out[role]
    C('provider '+role,s=={'kind':'repository_file','repository':'taco-jpg/p196-algorithm','commit':'d7493b9d9a69416f562034db819e02e266ce8e36','path':'research/checkpoints/f86-eight-four-nine-next-native-20261225/actual_51867739175_1/original/'+member,'bytes':meta['bytes'],'sha256':meta['sha256'],'git_blob':meta['git_blob_sha1'],'original_mode':None if role=='source' else 420})
    C('export '+role,ex['members'][member]=={'bytes':s['bytes'],'sha256':s['sha256']})
C('raw hosted original',out['object']['hosted_git_blob']==row['object']['git_blob']=='6edffc249ee3dcc08c22ceae32cd0acc81fff5e7' and out['object']['raw_full_readback_status']=='PASSED_COMPLETE_ORIGINAL_BYTES')
src=B('accepted_eight49/OuterElevenTenEightFourNineNext.lean').decode();aud=B('accepted_eight49/FullTypeAudit.lean').decode()
lit=src.split('theorem '+endpoint.rsplit('.',1)[1],1)[1].split(' := by',1)[0]
alit=aud.split('\nexample',1)[1].split(' :=',1)[0]
C('accepted literal17/14',lit==oa['literal_type']==out['full_public_type'] and alit==oa['audit_literal_type']==out['full_literal_audit_type'] and lit=='\n'+alit)
C('accepted imports',re.findall(r'^import\s+(\S+)\s*$',src,re.M)==row['imports']==op['targets'][0]['source_imports'])
C('accepted axioms',run['targets'][0]['endpoint_axioms']==out['axioms']=={endpoint:['propext','Classical.choice','Quot.sound']})
for s,summary in zip(run['stages'],out['stages']):
    label=s['stage'];b=B('accepted_eight49/'+s['log']);pc=s['postcheck'];rt=pc['runtime']
    C(label+' outcome exact projection',summary=={'stage':s['stage'],'command':s['command'],'returncode':s['returncode'],'seconds':s['seconds'],'log':{'member':prefix+'/evidence/'+s['log'],'bytes':len(b),'sha256':H(b),'git_blob_sha1':G(b)},'whole42_and5151_postcheck':'passed'})
    C(label+' success',s['status']=='passed' and s['returncode']==0)
    C(label+' exact log',H(b)==s['log_sha256'] and ex['members'][prefix+'/evidence/'+s['log']]=={'bytes':len(b),'sha256':H(b)})
    C(label+' full42',pc['status']=='passed' and pc['accepted_import_count']==pc['actual_link_count']==42 and pc['failures']==pc['mode_failures']==[] and pc['restored_objects']=={'status':'passed','count':42})
    C(label+' same object',pc['new_object_hashes']=={name.replace('.','/')+'.olean':row['object']['sha256']})
    C(label+' full5151',rt['status']=='passed' and rt['actual_entries']==5151 and rt['manifest_sha256']==H(B('runtime_manifest.json')) and rt['missing']==rt['extra']==rt['changed']==[] and rt['expected_records_sha256']==rt['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229')
C('accepted final postcheck',run['latest_postcheck']==run['stages'][-1]['postcheck'])
sr=J('eight18_source_review/INDEPENDENT_SOURCE_REVIEW.json');t=pins['targets'][0];ep=J('ENDPOINTS.json')['endpoints'][0]
txt=B(t['source_file']).decode();audit=B(t['audit_file']).decode()
lit=txt.split('theorem '+ep['endpoint'].rsplit('.',1)[1],1)[1].split(' := by',1)[0]
alit=audit.split('\nexample',1)[1].split(' :=',1)[0]
C('new literal exact',lit==alit==ep['literal_type']==ep['audit_literal_type']==J('eight18_source/PUBLIC_TYPES.json')['literal_full_type'])
C('genuine type pin',sr['public_type_shape']['full_type']=={'bytes':len(lit.encode()),'sha256':H(lit.encode()),'git_blob_sha1':G(lit.encode())})
C('new source authority',sr['candidate']['commit']==pins['new_source_commit'] and sr['endpoint']==ep['endpoint'] and sr['source']['sha256']==t['source_sha256'] and sr['audit']['sha256']==t['audit_sha256'])
for n,h in pins['files'].items():C('file '+n,H(B(n))==h)
for meta in ('BODY_BINDINGS.json','SOURCE_MANIFEST.json'):
    for r in J(meta)['rows']:
        b=B(r['path']);C(meta+' '+r['path'],len(b)==r['bytes'] and H(b)==r['sha256'] and G(b)==r['git_blob'])
for meta in ('CONTROLLER_DELTA.json','WORKFLOW_DELTA.json'):
    d=J(meta);before=B('prior/accepted_eight31/'+d['subject']).decode();after=B(d['subject']).decode();v=before
    for g in d['groups']:C('forward span '+meta+' '+g['label'],v.count(g['before'])==g['count']);v=v.replace(g['before'],g['after'])
    C('complete forward '+meta,v==after)
    for g in reversed(d['groups']):
        for pos in reversed(g['after_offsets']):C('inverse span '+meta+' '+g['label'],v[pos:pos+len(g['after'])]==g['after']);v=v[:pos]+g['before']+v[pos+len(g['after']):]
    C('complete inverse '+meta,v==before)
for n in code:ast.parse(B(n),filename=n)
C('code hashes',J('CONTROL_REVIEW_REQUIREMENTS.json')['approved_code_sha256']=={n:H(B(n)) for n in code})
C('projection workflow',J('ORIGINAL_BYTE_PROJECTION.json')['workflow']['sha256']==H(B('WORKFLOW.yml')))
result={'schema':1,'status':'AUTHOR_DATA_VERIFICATION_PASS_NOT_INDEPENDENT_REVIEW','check_count':len(checks),'all_pass':True,'checks':checks,'controller_helper_native_execution':0,'provider_acquisitions':0,'model_runs':0}
(P.parent/'ADDITIONAL_DATA_CHECKS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'all_pass':True,'packet_code_invocations':0}))
