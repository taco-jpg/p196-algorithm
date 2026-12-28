from pathlib import Path
import json,hashlib,shutil,re
B=Path(__file__).resolve().parent
F=Path('/workspace/scratch/cap-normal-sixteen-eighteen-five-return-0001')
M='NormalSixteenEighteenFiveReturn'
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
prior=json.loads((F/'LEAN_VERIFICATION.json').read_text())
assert prior['status']=='FAILED' and prior['native_processes_started']==1
assert prior['stages'][0]['returncode']==1 and not prior['stages'][0]['timed_out']
assert not (F/(M+'.olean')).exists()
old=(F/(M+'.lean')).read_text()
ops=[dict(name='explicit_bounded_predecessor_quotient',before='    p = 9 ∧ (p + n) / 10 = 1 ∧ n = 1 := by omega\n',after='''    p = 9 ∧ (p + n) / 10 = 1 ∧ n = 1 := by
  have hdiv : (p + n) / 10 ≤ 1 := by
    clear he
    omega
  have remainder9 : p % 10 = 9 := by omega
  have p9 : p = 9 := by
    clear he hdiv hn
    omega
  have cut1 : (p + n) / 10 = 1 := by omega
  have n1 : n = 1 := by omega
  exact ⟨p9,cut1,n1⟩
'''),dict(name='normalize_closed_growing_sum_leftward',before='    simpa only [q369,q355,ql360,Nat.add_zero,Nat.reduceMod,qMod,Nat.add_assoc,Nat.reduceAdd] using he\n',after='    simpa only [q369,q355,ql360,Nat.add_zero,Nat.reduceMod,qMod,← Nat.add_assoc,Nat.reduceAdd] using he\n')]
now=old
for o in ops:
 assert now.count(o['before'])==1
 now=now.replace(o['before'],o['after'])
 o['before_binding']=fp(o['before']);o['after_binding']=fp(o['after'])
inverse=now
for o in reversed(ops):
 assert inverse.count(o['after'])==1
 inverse=inverse.replace(o['after'],o['before'])
assert inverse==old
for n in [M+'Audit.lean','BUILD_SOURCE.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','verify_three_stages.py']:
 assert not (B/n).exists();shutil.copyfile(F/n,B/n)
for n in ['NEW_HELPERS.lean.txt','PUBLIC_PROOF.lean.txt']:
 t=(F/n).read_text()
 for o in ops:
  if o['before'] in t:t=t.replace(o['before'],o['after'])
 assert not (B/n).exists();(B/n).write_text(t)
assert not (B/(M+'.lean')).exists();(B/(M+'.lean')).write_text(now)
pre=json.loads((F/'PREEXECUTION.json').read_text())
pre.update(source=fp(now),attempt=2,prior_actual_failure={'directory':str(F),'report':fp((F/'LEAN_VERIFICATION.json').read_bytes()),'log':fp((F/'compile.log').read_bytes()),'processes':1,'returncode':1,'timed_out':False,'seconds':prior['stages'][0]['seconds'],'child_cpu_delta':prior['stages'][0]['child_cpu_delta']},correction='Two exact proof-only replacements for the two emitted compiler errors. All statements, audit, dependencies and limits remain exact.')
(B/'PREEXECUTION.json').write_text(json.dumps(pre,indent=2)+'\n')
def spans(t):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',t))
 return {m.group(1):t[m.start():ms[i+1].start() if i+1<len(ms) else t.index('#print axioms',m.start())] for i,m in enumerate(ms)}
so=spans(old);sn=spans(now)
assert list(so)==list(sn) and len(so)==16
assert all(so[n].split(':=',1)[0]==sn[n].split(':=',1)[0] for n in so)
changed=[n for n in so if so[n]!=sn[n]]
assert changed==['eighteen_from_eight_predecessor','same_u26_nine_one_nine_eighteen_five_return']
(B/'EXACT_ATTEMPT2_REPAIR.json').write_text(json.dumps(dict(schema=1,baseline=fp(old),current=fp(now),operations=ops,all16_headers_unchanged=True,other14_complete_declarations_unchanged=True,changed_declarations=changed,audit=fp((B/(M+'Audit.lean')).read_bytes()),audit_unchanged=True,whole_parent_conclusion_unchanged=True,actual_arguments_unchanged=51,generic_arguments_unchanged=16,prior_error_lines=[253,515],prior_no_object=True),indent=2)+'\n')
print(json.dumps(dict(source=fp(now),audit=fp((B/(M+'Audit.lean')).read_bytes()),operations=2,old_actual_processes=1,new_actual_processes=0)))
