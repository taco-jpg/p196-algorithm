from pathlib import Path
import hashlib,json,zipfile,subprocess,re
D=Path('/workspace/scratch/p196_d64b_recovery_20261223/remote_progress/main_integration_recovery2/actual_intake')
C=Path('/workspace/scratch/d64b00a14a2d/main_integration')
h=lambda b:hashlib.sha256(b).hexdigest()
j=lambda n:json.loads((D/n).read_bytes())
def pin(p):
 p=Path(p);b=p.read_bytes();return {'path':str(p),'sha256':h(b),'bytes':len(b)}
expected={'validated_gate.json':'8dd4d1cdde692ccbd6a53becc2a74a676ee63ec5baf722ea8f2ba76435caef47','validation_execution.json':'2697853929e308475b2de50b9c0571ad375e4379d60042b018e0c6fb32eaf5bd','local_validation_intent.json':'2bceb7c25d4853d8bd8caffe5a5dbd9f5dadcd5cb35058765a5312543a553c1a','local_validation.log':'11836872e7df3ac8e02be7c01f60d63bb93b6ea741b4fb1f823720c9138f87e2','independent_controls_review.json':'2c671e3bed858d3632edb2e9e0af812225dc5ed94c7678caa2baa705b75f2359'}
for n,v in expected.items():assert pin(D/n)['sha256']==v,n
g=j('validated_gate.json');ex=j('validation_execution.json');intent=j('local_validation_intent.json');log=j('local_validation.log')
assert g['status']=='PASS_CHANGED_ONLY_CANONICAL_ARTIFACT' and ex['status']=='PASS' and intent['status']=='STARTED'
assert ex['validator_returncode']==0 and ex['failure'] is None and ex['validator_runs']==1
for k,v in intent.items():
 if k!='status':assert ex[k]==v,k
for k in ['archive','gate','validator','producer','validator_log','independent_controls_review']:assert pin(ex[k]['path'])==ex[k],k
for n,v in ex['input_pins'].items():assert pin(D/n)['sha256']==v,n
assert ex['limits']=={'address_space_bytes':1073741824,'cpu_seconds':300,'wall_seconds':300}
assert ex['compiler_invocations']==ex['original_queries']==ex['main_branch_mutations']==0
assert log=={'accepted_unchanged':0,'audits':140,'closure':122,'fresh':48,'gate_sha256':expected['validated_gate.json'],'selected':48,'status':g['status'],'zip_members':244}
assert g['source_commit']==ex['source_commit']=='c201c27555763dcc98af82a63d7e84dfe8ecd68a'
assert g['source_tree']=='0cfb3971e0ad2e39a5f3cafd9828e6e941462d43'
parents=['a53cf6a94867837b409ff857fa30f0b0aa97ccb8','f6292af46d19409f28e9e3510fef2086f70aa4b3','785ab108262541363e58e4515df9746785225fbf']
assert g['parents']==parents and g['baseline_commit']==parents[0]
assert (g['run_id'],g['job_id'],g['artifact_id'])==(51676435906,159741024532,17805228594)
assert (ex['canonical_run_id'],ex['canonical_job_id'],ex['canonical_artifact_id'])==(g['run_id'],g['job_id'],g['artifact_id'])
assert g['artifact_zip']=={'bytes':14954238,'sha256':'ee0ade0868705b0b28331a4a0c1f6d0aeded2822da55cb747951e4095d27769c'}
with zipfile.ZipFile(D/'original_artifact.zip') as z:
 assert len(z.namelist())==len(set(z.namelist()))==244
 data={n:z.read(n) for n in z.namelist()}
actual={n:{'bytes':len(b),'sha256':h(b)} for n,b in data.items()}
assert actual==g['member_hashes']
r=json.loads(data['source_bound_receipt.json']);v=json.loads(data['verification.json']);m=json.loads(data['integration/ci/verification_inputs.json']);ledger=json.loads(data['kernel-replay-ok.json'])
rp={x['path']:{'bytes':x['bytes'],'sha256':x['sha256']} for x in r['files']}
assert len(rp)==len(r['files'])==243 and rp=={n:x for n,x in actual.items() if n!='source_bound_receipt.json'}
for n,key in [('source_bound_receipt.json','source_bound_receipt_sha256'),('verification.json','canonical_report_sha256'),('canonical_execution.json','canonical_execution_sha256'),('integration/ci/verification_inputs.json','verification_inputs_sha256')]:assert h(data[n])==g[key],key
assert v['status']=='passed' and v['mode']=='changed' and not v['errors']
assert v['source_commit']==r['source_commit']==g['source_commit'] and v['base']==parents[0]
assert m['expected_parents']==parents and v['toolchain']==m['toolchain']=='leanprover/lean4:v4.19.0'
assert all(v['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms'])
assert r['phases']==v['phases'] and g['endpoint_audits']==r['endpoint_audits']==v['endpoint_audits']
allraw={p.relative_to(C/'lean').as_posix()[:-5].replace('/','.'):h(p.read_bytes()) for p in (C/'lean/P196').rglob('*.lean')}
assert allraw==v['source_modules_sha256'] and len(allraw)==g['all_checkout_source_count']==7048
assert len(m['source_modules'])==len(g['source_closure'])==122
for mod,row in m['source_modules'].items():
 b=data['source/'+row['path']];assert b==(C/row['path']).read_bytes()
 assert h(b)==row['sha256']==allraw[mod]==g['source_closure'][mod] and len(b)==row['bytes']
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==row['git_blob']
assert r['source_modules']==g['source_closure']
assert len(m['registries'])==len(g['endpoint_audits'])==14
for path,row in m['registries'].items():
 b=data['source/'+path];assert b==(C/path).read_bytes() and h(b)==row['sha256']
 a=g['endpoint_audits'][row['project']]
 assert set(a['requested'])==set(a['observed_axioms'])==set(row['endpoints'])
 assert all(set(xs)<=set(m['allowed_axioms']) for xs in a['observed_axioms'].values())
assert sum(len(a['requested']) for a in g['endpoint_audits'].values())==v['phases']['axioms']['endpoint_entries_checked']==140
sel=set(m['selected_modules']);replay=v['phases']['kernel_replay']
assert len(sel)==len(m['selected_modules'])==48
assert sel==set(g['selected_modules'])==set(v['requested_build_modules'])==set(g['module_objects'])==set(replay['accepted_module_keys'])
assert replay['module_count']==replay['requested_replay_count']==g['fresh_replays']==48
assert replay['accepted_unchanged_count']==replay['incomplete_count']==g['accepted_unchanged']==0 and not replay['errors']
assert g['accepted_module_keys']==replay['accepted_module_keys'] and g['module_objects']==r['module_objects']
for mod,row in g['module_objects'].items():
 assert row['canonical_replay_key']==ledger[mod]==g['accepted_module_keys'][mod]
 assert actual['lake_traces/'+mod+'.trace']==row['.trace']
 assert re.fullmatch('[0-9a-f]{64}',row['.olean']['sha256']) and row['.olean']['bytes']>0
canonical=json.loads(data['canonical_execution.json'])
assert canonical['source_commit']==g['source_commit'] and canonical['returncode']==0 and canonical['status']=='EXIT_ZERO'
assert canonical['monitor_error'] is None and canonical['resource_violation'] is None
assert canonical['limits']==m['resource_limits'] and canonical['original_queries']==canonical['exploratory_probes']==0
assert int(data['verification_exit_code.txt'])==0
clean='\n'.join(re.sub(r'^\d{4}-\d{2}-\d{2}T\S+ ','',x) for x in (D/'actual_job.log').read_text().splitlines())
footer=clean.split('D64B_MAIN_SOURCE_BOUND_RECEIPT_BEGIN\n',1)[1].split('D64B_MAIN_SOURCE_BOUND_RECEIPT_END',1)[0]
assert footer.encode()==data['source_bound_receipt.json']
head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=C,text=True).strip()
assert subprocess.check_output(['git','rev-parse','HEAD^{tree}'],cwd=C,text=True).strip()==g['source_tree']
assert subprocess.check_output(['git','rev-list','--parents','-n','1','HEAD'],cwd=C,text=True).split()[1:]==parents
assert not subprocess.check_output(['git','status','--porcelain=v1','--untracked-files=no'],cwd=C,text=True).strip()
out={'schema':'independent-main-actual-artifact-comparison-v1','status':'PASS','source_commit':g['source_commit'],'source_tree':g['source_tree'],'parents':parents,'local_checkout_head':head,'run_id':g['run_id'],'job_id':g['job_id'],'artifact_id':g['artifact_id'],'bindings':{n:pin(D/n) for n in expected},'archive':pin(D/'original_artifact.zip'),'report_sha256':h(data['verification.json']),'receipt_sha256':h(data['source_bound_receipt.json']),'member_count':244,'receipted_files':243,'raw_closure_sources':122,'all_physical_checkout_sources':7048,'selected_modules':48,'fresh_replays':48,'accepted_unchanged':0,'incomplete_replays':0,'endpoint_entries':140,'registry_projects':14,'trace_bytes_compared':48,'selected_replay_ledger_keys_compared':48,'object_bytes_independently_read':False,'object_hashes_match_receipt_and_replay_keys':True,'full_source_report_hash_map_sha256':h(json.dumps(allraw,sort_keys=True,separators=(',',':')).encode()),'read_only_git_tree_and_parent_checks':True,'owner_validator_reruns':0,'compiler_invocations':0,'original_queries':0,'main_mutations':0,'P196_status':'UNRESOLVED','qualification':'Independent direct original ZIP, all 122 raw closure bodies, all 7048 physical checkout source hashes, actual trace bytes and replay ledger. Olean bytes remain remote; source-bound collector hashes and canonical key equality were compared.','audit_source':pin(__file__)}
with (D/'independent_actual_audit.json').open('x') as f:f.write(json.dumps(out,sort_keys=True,indent=2)+'\n')
print(json.dumps(out,sort_keys=True,indent=2))
