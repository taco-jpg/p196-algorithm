import json,hashlib,pathlib,zipfile,sys
cfg=json.load(sys.stdin)
root=pathlib.Path('/tmp/p196_publication_head8_hosted01')
zp=root/'P196_NeutralHead8_Hosted01_51696376544.zip'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(zp.read_bytes())==cfg['zip_sha256'] and zp.stat().st_size==590084
with zipfile.ZipFile(zp) as z:
 names=z.namelist(); assert len(names)==147 and len(set(names))==147
 members={}
 for n in names:
  p=pathlib.PurePosixPath(n); assert not p.is_absolute() and '..' not in p.parts
  b=z.read(n); out=root/'extracted'/n;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(b)
  assert out.read_bytes()==b
  members[n]={'sha256':H(b),'bytes':len(b)}
 inp=json.loads(z.read('inputs.json'));check=json.loads(z.read('input_check.json'));rep=json.loads(z.read('verification.json'));wrap=json.loads(z.read('wrapper_receipt.json'))
 assert H(z.read('inputs.json'))==cfg['inputs_sha256']
 assert len(inp['source_closure'])==129 and inp['source_closure']==check['modules']
 source_checks={}
 for mod,pin in inp['source_closure'].items():
  b=z.read('source/'+pin['path']); assert H(b)==pin['sha256']==rep['source_modules_sha256'][mod]
  source_checks[mod]={'path':pin['path'],'sha256':H(b),'bytes':len(b)}
 target=cfg['target'];assert source_checks[target]['sha256']==cfg['source_sha256']
 assert wrap['status']=='NOT_ACCEPTED' and wrap['exit_code']==1 and wrap['objects'][target]['object_exists']==False
 assert H(z.read('verification.json'))==wrap['official_report_sha256']==cfg['report_sha256']
 assert H(z.read('verification.log'))==wrap['log_sha256']==cfg['log_sha256']
 assert rep['phases']['rules']['status']=='passed' and rep['phases']['build']['status']=='failed'
 assert 'kernel_replay' not in rep['phases'] and 'axiom_audit' not in rep['phases']
 assert not any(n.endswith('.olean') for n in names)
 assert 'Prefix8SecondStrict.lean:124:6' in z.read('verification.log').decode() and 'Prefix8SecondStrict.lean:128:6' in z.read('verification.log').decode()
 result={'schema':'p196-original-failed-artifact-intake-v1','status':'PASS_ACTUAL_BYTES_OF_FAILED_GATE_NOT_ACCEPTED','run_id':51696376544,'job_id':159806926493,'head':'43aa64f713468c32c4b523f3ea3117e2352d20b3','artifact_id':17813283447,'zip_sha256':H(zp.read_bytes()),'zip_bytes':zp.stat().st_size,'original_members':147,'all_original_and_extracted_bytes_equal':True,'source_count':129,'selected_source_sha256':source_checks[target]['sha256'],'official_report_sha256':H(z.read('verification.json')),'official_log_sha256':H(z.read('verification.log')),'original_wrapper_sha256':H(z.read('wrapper_receipt.json')),'wrapper_seconds':wrap['seconds'],'object_present':False,'replay_reached':False,'accepted_axiom_inventory':None,'failure_diagnostics':['Prefix8SecondStrict.lean:124:6 omega','Prefix8SecondStrict.lean:128:6 omega'],'failed_sorryAx_output_is_not_acceptance':True,'compilers_queries_or_controls_repeated':0}
 outputs={'ACTUAL_FAILED_ARTIFACT_INTAKE.json':json.dumps(result,ensure_ascii=False,indent=2)+'\n','MEMBER_SHA256.json':json.dumps(members,ensure_ascii=False,indent=2)+'\n','SOURCE_BINDINGS.json':json.dumps(source_checks,ensure_ascii=False,indent=2)+'\n','wrapper_receipt.json':z.read('wrapper_receipt.json').decode(),'verification.log':z.read('verification.log').decode()}
 for n,s in outputs.items():(root/n).write_text(s,encoding='utf-8')
 print(json.dumps({'receipt':result,'files':outputs},ensure_ascii=False))
