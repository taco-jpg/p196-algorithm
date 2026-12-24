from pathlib import Path
import json,hashlib,re
p=Path('/workspace/scratch/ee28969dc423/evidence/depth2_run_51668827495/snapshot')
sha=lambda b:hashlib.sha256(b).hexdigest()
read=lambda f:json.loads((p/f).read_text())
m=read('artifact_manifest.json')
for f in m['files']:
 b=(p/f['snapshot']).read_bytes()
 assert len(b)==f['bytes'] and sha(b)==f['sha256'],f['snapshot']
a=read('gate/hosted_full_gate_acceptance.json')
assert a['status']=='FULL_GATE_PASS' and a['accepted_stage_count']==13
assert a['github_run_id']=='51668827495' and a['github_sha']=='bfc88e9bc9ba9f9ea396ba096595b12a808c6e25'
assert a['controller_sha256']=='11dcd0a991f7dc26100d4d6fb007e53a3225473bdf64d38ec866999131b544f6'
assert a['host_manifest_sha256']=='165e15e70acb476f09dac25ebe0319ff09abeccb1d0e4c094e4548fae36186c1'
assert a['source_sha256']=='a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d'
assert not a['physical_return_consumer_included'] and not a['v2_source_included']
assert a['old_proofs_rebuilt']==a['old_proofs_replayed']==0
module='P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion'
assert sha((p/('new-module/'+module+'.lean.txt')).read_bytes())==a['source_sha256']
obj=(p/('new-module/'+module+'.olean')).read_bytes()
assert sha(obj)==a['object_sha256']=='d14fddbb7ae49d35f03bdd6eafc824e8d56649a69f78b4f842ea0085491c1d5c'
assert obj==(p/'gate/attempts/compile/attempt001/candidate.olean').read_bytes()
standard={'propext','Classical.choice','Quot.sound'}
audited=[];summaries=[];elapsed=0
for st,rec in a['receipts'].items():
 q=p/'gate/attempts'/st/'attempt001'
runtimes=[]
for st in ['compile','replay']+[f'audit-group{i:02d}' for i in range(11)]:
 q=p/'gate/attempts'/st/'attempt001';r=json.loads((q/'final.json').read_text());c=json.loads((q/'completion.json').read_text())
 assert sha((q/'final.json').read_bytes())==a['receipts'][st]['sha256']==c['stage_receipt']['sha256']
 assert r['status']==c['status']=='PASS' and r['returncode']==0 and not r['verification_errors']
 assert r['controller_sha256']==c['controller_sha256']==a['controller_sha256']
 assert r['source_before_sha256']==r['source_after_sha256']==a['source_sha256']
 assert r['snapshot_before_sha256']==r['snapshot_after_sha256']==a['source_sha256']
 assert r['native_processes_started']==1 and c['object_sha256']==a['object_sha256']
 assert r['limits']==c['limits']==a['limits']
 for k in ['timed_out','deadline_overrun','collection_deadline_overrun','postcheck_deadline_overrun']:assert not r[k],(st,k)
 assert c['completed_monotonic']<=c['stage_deadline_monotonic']
 assert c['validation_finished_monotonic']<=c['stage_deadline_monotonic']
 assert r['toolchain']['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
 assert r['toolchain']['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
 if st!='compile':assert r['object_before_sha256']==a['object_sha256']
 log=(q/'native.log').read_text();assert sha((q/'native.log').read_bytes())==r['log_sha256']
 assert not re.search(r'\bsorryAx\b|\berror:',log)
 blocks=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log,re.S)
 if st=='compile':assert len(blocks)==8
 elif st=='replay':assert len(blocks)==0
 else:
  audit=(q/'audit.lean.txt').read_bytes();assert sha(audit)==r['audit_source_sha256']
  assert [x[0] for x in blocks]==c['symbols']==r['symbols'];audited += [x[0] for x in blocks]
 for name,axes in blocks:
  axioms={x.strip() for x in axes.split(',') if x.strip()};assert axioms<=standard
  summaries.append({'endpoint':name,'axioms':sorted(axioms),'stage':st})
 elapsed+=r['elapsed_seconds'];runtimes.append({'stage':st,'elapsed_seconds':r['elapsed_seconds']})
assert audited==a['endpoints'] and len(audited)==len(set(audited))==31
s=(p/('new-module/'+module+'.lean.txt')).read_text()
assert not re.search(r'(?m)^\s*(?:axiom|constant)\b|\b(?:sorry|admit)\b',s)
result={'schema':'p196-root-actual-width2-acceptance-review-v1','status':'PASS_ACTUAL_RECEIPT_SOURCE_OBJECT_AND31_AUDIT_BINDING','reviewer':'researcher24/root','run':51668827495,'job':159715849823,'commit':a['github_sha'],'artifact_id':17802227615,'actual_artifact_sha256':'b27a0a72e739f5e7529b8d9362ee8ff37b684cd37f0c1a068d8f1f37c610bae2','artifact_member_hashes_verified':len(m['files']),'acceptance_sha256':sha((p/'gate/hosted_full_gate_acceptance.json').read_bytes()),'source_sha256':a['source_sha256'],'object_sha256':a['object_sha256'],'object_bytes':len(obj),'accepted_endpoints':31,'accepted_stages':13,'actual_elapsed_seconds_sum':elapsed,'stages':runtimes,'axiom_summaries':summaries,'review_native_processes_launched':0,'old_proofs_rebuilt_or_replayed':0,'scope':'No23 consecutive original Step edges on SAME bounded complete2-cell rows atphases0..22 with genuine frame high inlet. No terminal/Accept/cycle/physicalguard premise. Width2 only; no global196 result.','P196':'UNRESOLVED'}
out=p.parent/'root_actual_acceptance_review.json';out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'path':str(out),'sha256':sha(out.read_bytes()),'bytes':out.stat().st_size,'accepted31':True,'stages13':True,'elapsed_sum':elapsed}))
