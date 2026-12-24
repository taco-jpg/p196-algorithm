import json,pathlib,hashlib,zipfile
p=pathlib.Path('/tmp/p196_publication_right6_batch01_accepted');a=p/'artifact';out=p/'audit_prior'
H=lambda b:hashlib.sha256(b).hexdigest()
e=json.loads((out/'EXPECTED.json').read_text())
mb=(p/'FINAL_MANIFEST.json').read_bytes();m=json.loads(mb)
assert H(mb)=='070030ee74d90a5e24e17450ee0293847e106a439a23efd54967f54285cc402c'
inv=[]
with zipfile.ZipFile(p/'packet.zip') as z:
 ns=z.namelist();assert len(ns)==175==len(set(ns))
 for n in ns:
  b=z.read(n);assert (a/n).read_bytes()==b,n
  inv.append({'path':n,'sha256':H(b),'bytes':len(b)})
ziphash=H((p/'packet.zip').read_bytes());assert ziphash==m['artifact']['sha256']
api=json.loads((p/'original_evidence/artifact_api.json').read_text())
item=next(x for x in api['artifacts'] if x['id']==17798951876)
assert item['digest']=='sha256:'+ziphash and item['size_in_bytes']==(p/'packet.zip').stat().st_size
db=(a/'verification.json').read_bytes();d=json.loads(db)
wb=(a/'wrapper_receipt.json').read_bytes();w=json.loads(wb)
assert d['status'].lower() in ['pass','passed'] and not d['errors']
assert w['status']=='PASS' and w['exit_code']==0
assert H(db)==w['official_report_sha256'] and H((a/'verification.log').read_bytes())==w['log_sha256']
assert H((a/'inputs.json').read_bytes())==e['input_sha256']
for k,v in d['phases'].items():assert v['status'].lower() in ['pass','passed'] and not v.get('errors',[]),(k,v)
assert len(e['source_closure'])==m['source_closure_count']==152
assert len(list((a/'source/lean').rglob('*.lean')))==152
for mod,x in e['source_closure'].items():assert H((a/'source'/x['path']).read_bytes())==x['sha256']==d['source_modules_sha256'][mod],mod
assert set(w['objects'])==set(e['target_modules'])
for mod,x in w['objects'].items():
 b=(a/'objects'/pathlib.Path(mod.replace('.','/')+'.olean')).read_bytes()
 assert b and len(b)==x['object_bytes'] and H(b)==x['object_sha256'] and x['source_sha256']==e['source_closure'][mod]['sha256'],mod
r=d['phases']['kernel_replay'];assert r['requested_replay_count']==3 and r['incomplete_count']==0 and set(r['accepted_module_keys'])==set(e['target_modules'])
check=json.loads((a/'input_check.json').read_text());assert check['accepted_dependency_objects_checked']==40 and check['head']==e['candidate']
i=json.loads((a/'inputs.json').read_text());assert i['accepted_dependency_objects']==e['accepted_dependency_objects'] and i['unchanged_policy_sha256']==e['policy']
assert i['Data40_selected_for_reverification']==False
aud=d['endpoint_audits']['NeutralNineRightWidthSixLeafBatch01']
assert set(aud['requested'])==set(aud['observed_axioms']) and len(aud['requested'])==4
for ep,axs in aud['observed_axioms'].items():assert set(axs)<=set(d['allowed_axioms']),(ep,axs)
for n in ['000','487']:assert aud['observed_axioms']['NeutralNineRightWidthSix.chunk'+n+'_rejected']==[]
assert m['head']==e['candidate'] and m['run_id']==51661531824 and m['job_id']==159691700417
it=json.dumps(inv,indent=2)+'\n';(out/'MEMBER_HASHES.json').write_text(it)
x={'status':'PASS','manifest_sha256':H(mb),'archive_sha256':ziphash,'member_hashes_sha256':H(it.encode()),'members':175,'sources':152,'objects':w['objects'],'accepted_replay_keys':r['accepted_module_keys'],'fresh_replays':3,'axioms':aud['observed_axioms'],'seconds':w['seconds'],'report_sha256':H(db),'wrapper_sha256':H(wb),'log_sha256':w['log_sha256'],'inputs_sha256':e['input_sha256'],'accepted_Data40_cache_guard_count':40,'Data40_target_gate_repeated':False,'selected_rows':e['selected_rows'],'remaining_rejection_leaf_count':486,'whole_workflow_pass':False,'later_failure':m['later_workflow_failure'],'actions':{'download':False,'compiler':False,'checker':False,'query':False,'production':False}}
t=json.dumps(x,indent=2)+'\n';(out/'NATIVE_BYTE_CHECKS.json').write_text(t)
print(json.dumps({'status':'PASS','sha256':H(t.encode()),'members':175,'sources':152,'objects':3,'fresh_replays':3,'axioms':4,'archive_sha256':ziphash}))

