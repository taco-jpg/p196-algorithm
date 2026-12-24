"""Original hosted evidence audit only; no Lean/checker/network/ref operation."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re,zipfile
root=Path(__file__).resolve().parent;e=root/'evidence';release=root.parent/'nonfull_b_eleventh_growth_release_v2/gate'
sha=lambda b:hashlib.sha256(b).hexdigest()
ziphash='1f3083c417f80f51af4e7e42e9e21f8a1a06ceaa1ff60eb0596255023c26c378'
commit='74d016bc82cc6ed3ab83adce107eb242dc5747b2'
def axioms(text):
 pat=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
 assert not pat.sub('',text).strip();out={}
 for m in pat.finditer(text):
  assert m[1] not in out;out[m[1]]=[x.strip() for x in (m[2] or '').split(',') if x.strip()]
 return out
archive=root/'artifact17803126344.zip';assert archive.stat().st_size==4073584 and sha(archive.read_bytes())==ziphash
run=json.loads((root/'run_metadata.json').read_text());jobs=json.loads((root/'jobs_metadata.json').read_text());arts=json.loads((root/'artifact_metadata.json').read_text())
assert run['id']==51670651123 and run['head_sha']==commit and run['conclusion']=='success' and run['status']=='completed'
assert len(jobs)==1 and jobs[0]['id']==159721909574 and jobs[0]['conclusion']=='success'
assert len(arts)==1 and arts[0]['id']==17803126344 and arts[0]['digest']=='sha256:'+ziphash and arts[0]['size_in_bytes']==4073584
assert arts[0]['workflow_run']['id']==run['id'] and arts[0]['workflow_run']['head_sha']==commit
rr,pr=(e/'receipt.json').read_bytes(),(e/'pins.json').read_bytes();r,p=json.loads(rr),json.loads(pr)
assert sha(pr)=='b535d5ccef450da52ebec01c08c2f4e07a53683b13047b48662cb3bee5f8caae'
assert r['workflow_commit']==commit and str(r['workflow_run'])=='51670651123' and str(r['workflow_attempt'])=='1'
assert r['status']=='ACTUAL196_DELTA_ONE_ELEVENTH_NONGROWTH_GATES_PASSED'
assert r['pins_sha256']==sha(pr) and r['runner_sha256']==sha((e/'frozen_packet/runner.py').read_bytes())
assert all(r[k]==5 for k in ['proof_module_compilations','mathematical_module_replays','imported_audit_compilations']) and r['native_processes_started']==15
assert r['all_requested_module_gates_passed'] and r['complete_certificate_verified'] and r['eleventh_nongrowth_consumer_verified']
assert not r['canonical_whole_project_pass'] and not r['p196_proved_or_disproved']
assert all(r[k]==0 for k in ['accepted_research_native_stages_repeated','dependency_replays','dependency_proof_compilations'])
assert len(p['dependencies'])==91 and len(p['accepted_research_modules'])==len(r['accepted_research_objects'])==52 and r['exact_transitive_dependency_count']==143
for row in r['accepted_research_objects']:
 pin=next(x for x in p['accepted_research_modules'] if x['module']==row['module'])
 assert row['current_native_stages']==0 and row['source_sha256']==pin['source_sha256'] and row['object_sha256']==pin['object_sha256']
for k in ['compiler_sha256','checker_sha256','checker_source_commit']:assert r['runtime_reuse'][k]==p['runtime'][k]
with zipfile.ZipFile(archive) as z:
 members=[x.filename for x in z.infolist() if not x.is_dir()];assert len(members)==len(set(members))==289
 ex=json.loads((root/'extraction_receipt.json').read_text());assert {x['path'] for x in ex['members']}==set(members)
 for item in ex['members']:
  if item['extracted']:
   b=(e/item['path']).read_bytes();assert len(b)==item['bytes'] and sha(b)==item['sha256'] and b==z.read(item['path'])
for name,h in p['prepared_files'].items():
 b=(e/'frozen_packet'/name).read_bytes();assert sha(b)==h
states={x['module']:x for x in r['modules']};steps={x['label']:x for x in r['steps']}
assert len(states)==len(r['modules'])==len(p['modules'])==5 and len(steps)==len(r['steps'])==15
accepted=[];allaxioms={};previous=None
for index,t in enumerate(p['modules']):
 m=t['module'];s=states[m];src=(e/'frozen_packet'/t['source_file']).read_bytes();op='candidate_objects/'+m.replace('.','/')+'.olean';obj=(e/op).read_bytes()
 assert len(src)==t['source_bytes'] and sha(src)==t['source_sha256']==s['source_sha256']
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',src.decode())
 assert s['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and s['same_object']
 assert all(s[k]==sha(obj) for k in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit'])
 names=[t['namespace']+'.'+x for x in re.findall(r'^theorem\s+([^\s:(]+)',src.decode(),re.M)];assert names==t['audited_endpoints']
 assert (e/'frozen_packet'/t['audit_file']).read_text()=='import '+m+'\n'+''.join('#print axioms '+x+'\n' for x in names)
 passed=[]
 for phase in ['compile','replay','imported_audit']:
  label=str(index).zfill(2)+'_'+m+'_'+phase;st=steps[label];log=(e/'logs'/(label+'.log')).read_bytes()
  assert st['status']=='PASSED' and st['exit']==0 and not st['wall_timeout'] and st['limits']==p['resource_limits'] and sha(log)==st['log_sha256']
  assert all(st.get(k) for k in ['pid','cwd','environment','requested_at_utc','started_at_utc','finished_at_utc'])
  start,finish=datetime.fromisoformat(st['started_at_utc']),datetime.fromisoformat(st['finished_at_utc']);assert start<=finish and (previous is None or previous<=start);previous=finish
  assert all(st['environment'][k]=='1' for k in ['LEAN_NUM_THREADS','KERNEL_REPLAY_JOBS','KERNEL_REPLAY_BATCH_SIZE']) and ':' not in st['environment']['LEAN_PATH']
  cmd=st['command']
  if phase=='replay':assert len(cmd)==2 and Path(cmd[0]).name=='lean4checker' and cmd[1]==m
  else:
   assert Path(cmd[0]).name=='lean' and '-j1' in cmd and '-DwarningAsError=true' in cmd and ('-o' in cmd)==(phase=='compile')
   if phase=='compile':assert cmd[-1].endswith(m.replace('.','/')+'.lean') and cmd[cmd.index('-o')+1].endswith(m.replace('.','/')+'.olean')
   else:
    found=axioms(log.decode());assert found==s['axioms'] and set(found)==set(names) and all(set(xs)<=set(p['allowed_axioms']) for xs in found.values()) and not set(found).intersection(allaxioms);allaxioms.update(found)
  passed.append(st)
 accepted.append({'module':m,'source_sha256':sha(src),'source_bytes':len(src),'source_file_in_artifact':'frozen_packet/'+t['source_file'],'object_sha256':sha(obj),'object_bytes':len(obj),'object_file_in_artifact':op,'module_status':s['status'],'same_object':True,'audited_endpoints':names,'axioms':s['axioms'],'actual_stages':passed})
assert len(allaxioms)==11
for n in ['P196Research13.BEleventhGrowthPrefix.layer_four_empty','P196Research13.BDeltaOneEleventhProfiles.eleventh_pred_lookups','P196Research13.BDeltaOneEleventhProfiles.eleventh_old_guard_lookups']:assert allaxioms[n]==[]
pin={'aggregate_status':r['status'],'artifact_id':17803126344,'expected_conclusion':'success','pins_sha256':sha(pr),'receipt_sha256':sha(rr),'run_attempt':1,'run_id':51670651123,'runner_sha256':r['runner_sha256'],'source_commit':commit,'zip_sha256':ziphash}
review={'status':'ACTUAL_FIVE_MODULE_ELEVENTH_GATES_EVIDENCE_REVIEW_PASSED','review_completed_utc':datetime.now(timezone.utc).isoformat(),'artifact_pin':pin,'zip_bytes':4073584,'original_zip_members':289,'selected_extracted_members_checked':93,'accepted_modules':accepted,'exact_imported_axioms':allaxioms,'native_stages_passed':15,'native_processes_started_by_review':0,'old_research_native_stages_repeated':0,'accepted_research_dependencies':52,'accepted_p196_dependencies':91,'public_conclusion_scope':'Under t>=111,m>=4, actual196 canonical width2*m+9, stated B prefix, carry1,next palindrome: SAME eleventh predecessor width2*m+6,carry0,prefix [2,10,14],[2,10,16],[2,13,4],[2,13,9],full join to SAME tenth predecessor. Conditional obstruction; P196 unresolved.','canonical_whole_project_pass':False,'p196_proved_or_disproved':False,'ref_mutations':0,'recovery_downloads':json.loads((root/'extraction_receipt.json').read_text())['recovery_downloads'],'original_local_audit_interruption_preserved':'interruption_recovery.json'}
(root/'evidence_review.json').write_text(json.dumps(review,indent=2)+'\n');(root/'accepted_tuples.json').write_text(json.dumps({'artifact_pin':pin,'modules':[{k:v for k,v in x.items() if k!='actual_stages'} for x in accepted]},indent=2)+'\n')
print(json.dumps({'status':review['status'],'review_sha256':sha((root/'evidence_review.json').read_bytes()),'accepted_modules':5,'endpoints':11,'native_stages_passed':15,'new_native_processes_started_by_review':0}))
