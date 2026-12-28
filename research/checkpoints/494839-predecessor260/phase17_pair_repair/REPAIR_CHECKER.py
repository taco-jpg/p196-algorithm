from pathlib import Path
import json, hashlib, re, shutil

R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_pair_profile_decidable_repair'
P=D/'packet'
B=R/'semantic_pending/phase17_pair_profile/packet'
N=R/'runtime_pending/actual_continuation/phase17_pair_profile/local_phase17_pair_profile_attempt01/source_0'

def pin(v):
    b=v if isinstance(v,bytes) else v.encode()
    return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())

def save(name,value):
    p=P/name;p.parent.mkdir(parents=True,exist_ok=True)
    text=json.dumps(value,ensure_ascii=False,indent=2)+'\n';p.write_text(text)
    return pin(text)

old=json.loads((B/'COMPLETE_API.json').read_text())
new=json.loads((P/'COMPLETE_API.json').read_text())
om={s['module']:s for s in old['whole_sources']}
nm={s['module']:s for s in new['whole_sources']}
module='P196.W20ScalarT240.Terminal17PairProfileAlgebra'
before_text=om[module]['source_text'];after_text=nm[module]['source_text']
before='    PairProfile k.val a.val c.val := by decide\n'
after='    PairProfile k.val a.val c.val := by\n  unfold PairProfile\n  decide\n'
checks=[]
def ck(name,value):checks.append(dict(name=name,pass_=bool(value)))
ck('one exact baseline region',before_text.count(before)==1)
ck('one exact successor region',after_text.count(after)==1)
ck('whole inverse forward',before_text.replace(before,after)==after_text)
ck('whole inverse reverse',after_text.replace(after,before)==before_text)
old_own={r['qualified_name']:r for r in old['own']}
for r in new['own']:
    q=old_own[r['qualified_name']]
    ck(r['qualified_name']+' exact type',r['type']==q['type'])
    if r['name']!='phase17_pair_gate':ck(r['qualified_name']+' full block exact',r['full']==q['full'])
for s in new['whole_sources']:
    if s['module']!=module:ck(s['module']+' full source exact',s['source_text']==om[s['module']]['source_text'])
ck('four selectors exact',new['prints']==old['prints'])
for pattern in [r'^import .+$',r'^set_option .+$',r'^#print axioms .+$']:
    ck('preserved header '+pattern,re.findall(pattern,before_text,re.M)==re.findall(pattern,after_text,re.M))
np=json.loads((P/'NATIVE_PROJECTION.json').read_text())
op=json.loads((B/'NATIVE_PROJECTION.json').read_text())
for key in ['scope','accepted_rows','dependency_order','complete_import_map','prints','limits']:
    ck('native boundary '+key,np[key]==op[key])
result=json.loads((N/'RESULT.json').read_text())
ck('original source identity',result['source']==pin(before_text))
ck('original source readback',pin((N/'SOURCE.lean.txt').read_bytes())==pin(before_text))
ck('original rejected without object',result['status']=='FAILURE' and result['object'] is None)
stdout=(N/'STDOUT.txt').read_text()
ck('observed Decidable diagnostic retained','failed to synthesize' in stdout and 'Decidable' in stdout)
ck('unchanged Actual remains uninvoked',nm['P196.W20ScalarT240.Terminal17PairProfileActual']['pin']==om['P196.W20ScalarT240.Terminal17PairProfileActual']['pin'])
inverse=save('INVERSE.json',dict(schema='p196-phase17-pair-decidable-inverse-v1',baseline=pin(before_text),current=pin(after_text),complete_baseline=before_text,complete_current=after_text,region=dict(before=before,after=after,baseline_char_start=before_text.index(before),current_char_start=after_text.index(after)),statement_changes=False))
diagnosis=save('DIAGNOSIS.json',dict(status='OBSERVED_NATIVE_PROOF_REPAIR_CURRENT_UNINVOKED',original_result=pin((N/'RESULT.json').read_bytes()),original_stdout=pin((N/'STDOUT.txt').read_bytes()),original_source=pin(before_text),current_source=pin(after_text),observed='Finite Decidable synthesis did not unfold the named PairProfile predicate. The definition audit is empty; the gate has rejected sorryAx. No object.',repair='Explicitly unfold PairProfile before the existing decide proof. All types, other bodies, imports, options and four selectors are exact.',actual_status='BLOCKED_NOT_INVOKED',author_native_calls=0))
for p in sorted(B.rglob('*')):
    if p.is_file():
        q=P/'history/original_author'/p.relative_to(B);q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
for name in ['SOURCE.lean.txt','RESULT.json','STDOUT.txt','STDERR.txt']:
    q=P/'history/original_native'/name;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(N/name,q)
base_report=json.loads((P/'COMPARISON.json').read_text())
shutil.copyfile(P/'COMPARISON.json',P/'BASE_SOURCE_COMPARISON.json')
all_checks=base_report['checks']+checks
report=dict(status='PASS' if all(c['pass_'] for c in all_checks) else 'FAIL',passed=sum(c['pass_'] for c in all_checks),failed=sum(not c['pass_'] for c in all_checks),checks=all_checks)
comparison=save('COMPARISON.json',report)
assert report['failed']==0,[c for c in all_checks if not c['pass_']]
shutil.copyfile(Path(__file__),P/'REPAIR_CHECKER.py')
files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in [] and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',dict(schema='p196-phase17-pair-decidable-repair-index-v1',files=files))
h=json.loads((P/'HANDOFF.json').read_text())
h.update(schema='p196-phase17-pair-decidable-repair-handoff-v1',index=index,comparison=comparison,inverse=inverse,diagnosis=diagnosis,checks=report['passed'],history=dict(original_author_index=pin((B/'INDEX.json').read_bytes()),original_native_result=pin((N/'RESULT.json').read_bytes())),qualification='Only the gate proof body is repaired. Actual source and all four public audit selectors remain exact; no current native call in the author lane.')
handoff=save('HANDOFF.json',h)
print(json.dumps(dict(handoff=handoff,index=index,api=pin((P/'COMPLETE_API.json').read_bytes()),inverse=inverse,diagnosis=diagnosis,checks=report['passed'],scope=np['scope']),indent=2))
