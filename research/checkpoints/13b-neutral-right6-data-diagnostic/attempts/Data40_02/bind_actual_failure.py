from pathlib import Path
import json,hashlib,zipfile
p=Path('/tmp/p196_publication_right6_data04_failure');o=p/'original';f=p/'frozen';f.mkdir(exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda q:json.loads(q.read_text())
zbytes=(p/'packet.zip').read_bytes();assert len(zbytes)==10518261 and H(zbytes)=='a8a3361f6a92009f17c642b5417fa87f71a278cbda89e1d2b4871916a5ac2390'
members={}
with zipfile.ZipFile(p/'packet.zip') as z:
 assert len(z.namelist())==len(set(z.namelist()))==180
 for n in z.namelist():
  b=z.read(n);assert (o/n).read_bytes()==b
  members[n]={'sha256':H(b),'bytes':len(b)}
spec=J(o/'inputs.json');pre=J(o/'input_check.json');rep=J(o/'verification.json');wrap=J(o/'wrapper_receipt.json')
assert H((o/'inputs.json').read_bytes())=='ef68ab18ee6a077f9bd4f7374e9caa53de956cecbae7fdeb01f28b81465e4828'
assert pre['head']==rep['source_commit']=='1984bbc38fb89f1ffc20ce30ef8261dbe92f09c6'
assert wrap['status']=='NOT_ACCEPTED' and wrap['exit_code']==1 and rep['status']=='failed'
assert rep['phases']['rules']['status']=='passed' and rep['phases']['build']['status']=='failed'
assert 'kernel_replay' not in rep['phases'] and 'axioms' not in rep['phases']
assert wrap['official_report_sha256']==H((o/'verification.json').read_bytes())=='1ec18c77865df31f3e54d013463adb88b6f443305125b6e0b199f67ec4d1205c'
assert wrap['log_sha256']==H((o/'verification.log').read_bytes())=='5b94aabd0547edfa1edac1ed7dc28cf38e719c870bdba322808e534a0510f6bf'
assert wrap['official_verifier_sha256']==spec['unchanged_policy_sha256']['tools/verify.py']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
assert wrap['virtual_memory_limit_bytes']==8589934592 and wrap['per_process_cpu_limit_seconds']==1200 and wrap['per_native_process_wall_limit_seconds']==1210
assert pre['policy_sha256']==spec['unchanged_policy_sha256']
assert pre['modules']==spec['source_closure'] and len(pre['modules'])==149
for m,pin in spec['source_closure'].items():
 b=(o/'source'/pin['path']).read_bytes()
 assert H(b)==pin['sha256']==rep['source_modules_sha256'][m]
 assert spec['file_sha256'][pin['path']]==pin['sha256']
assert len(spec['target_modules'])==len(wrap['objects'])==40
assert set(spec['target_modules'])==set(wrap['objects'])
objects={};missing=[]
for m,v in wrap['objects'].items():
 op=o/'objects'/Path(m.replace('.','/')+'.olean')
 assert v['source_sha256']==spec['source_closure'][m]['sha256']
 if v['object_exists']:
  b=op.read_bytes();assert len(b)>0 and len(b)==v['object_bytes'] and H(b)==v['object_sha256']
  objects[m]={'source_sha256':v['source_sha256'],'object_sha256':H(b),'bytes':len(b),'acceptance':'BUILT_NOT_REPLAYED_NOT_ACCEPTED'}
 else:
  assert not op.exists();missing.append(m)
assert len(objects)==20 and len(missing)==20
assert set(objects)=={'P196.NeutralNineRightWidthSix.DataSupport'}|{'P196.NeutralNineRightWidthSix.DataLiteral'+str(i).zfill(2) for i in range(19)}
assert set(missing)=={'P196.NeutralNineRightWidthSix.Data'}|{'P196.NeutralNineRightWidthSix.DataGenerated'+str(i).zfill(2) for i in range(19)}
diag=rep['phases']['build']['diagnostic_tail'];assert 'DataGenerated18.lean:67:53: unsolved goals' in diag
assert 'generatedPair 18 0' in diag and 'generatedPair 18 18' in diag
assert H((p/'raw_job.log').read_bytes())=='059ab9773f18d041078e2c30114e7ab7d228e2abdc7e87d86374a2fb09f2e427'
r={'status':'ACTUAL_FAILED_GATE_ARTIFACT_BYTES_PRESERVED_NO_ACCEPTANCE','source_commit':rep['source_commit'],'run_id':51650061566,'job_id':159653554545,'seconds':wrap['seconds'],'artifact_id':17793908062,'zip_sha256':H(zbytes),'zip_bytes':len(zbytes),'member_count':180,'members':members,'source_closure_count':149,'target_count':40,'built_unreplayed_objects':objects,'missing_target_objects':missing,'official_phases':rep['phases'],'source_inputs_sha256':H((o/'inputs.json').read_bytes()),'report_sha256':H((o/'verification.json').read_bytes()),'gate_log_sha256':H((o/'verification.log').read_bytes()),'wrapper_sha256':H((o/'wrapper_receipt.json').read_bytes()),'raw_job_sha256':H((p/'raw_job.log').read_bytes()),'observed_error_scope':'Detailed preserved tail shows DataGenerated16/17/18 rows_generated list-append association mismatch; build summary names all19 generated modules as failed. No target replay or axiom phase was reached. Failed-module sorryAx prints are unaccepted diagnostics, not accepted axioms.','later_workflow_maintenance':'SKIPPED_AFTER_BUILD_FAILURE','resources_unchanged':True,'exploratory_query_repeated':False,'compiler_or_checker_repeated_for_intake':False,'P196_verdict':'UNRESOLVED'}
b=(json.dumps(r,indent=2,ensure_ascii=False)+'\n').encode();(f/'ACTUAL_FAILURE_BYTE_INTAKE.json').write_bytes(b)
(p/'frozen'/'diagnostic_tail.txt').write_text(diag)
print(json.dumps({'status':r['status'],'intake_sha256':H(b),'members':180,'sources':149,'built_unreplayed_objects':20,'missing_targets':20,'original_diagnostic_tail_sha256':H(diag.encode())}))
