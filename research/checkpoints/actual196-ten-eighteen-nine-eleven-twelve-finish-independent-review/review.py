from pathlib import Path
import json,re,hashlib
P=Path('/tmp/p196-root95-m223-finish-review');R=Path('/tmp/p196-serotine659-m223-finish-arguments-repair')
d=json.loads((P/'PRIOR_REVIEW_FIELDS.json').read_text());repair=json.loads((R/'REPAIR.json').read_text());api=json.loads((R/'API_BINDINGS.json').read_text())
T=Path('/tmp/p196-root95-173-continuations-run-1/p196-root95-evidence/targets/TenEighteenNineElevenTwelveIncoming')
old=(T/'source.lean.txt').read_text();new=(R/'sources/TenEighteenNineElevenTwelveIncoming.lean.txt').read_text();audit=(R/'sources/ImportedAudit.lean.txt').read_text()
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(a,b):return all(a[k]==b[k] for k in ['bytes','sha256','git_blob'])
checks=[]
def ck(n,b):checks.append(dict(name=n,passed=bool(b)));assert b,n
ck('old complete source equals full31-check genuine',same(pin(old.encode()),d['source']) and same(pin(old.encode()),repair['old_source']))
ck('new exact candidate source9a7f72c7',same(pin(new.encode()),repair['source']) and same(pin(new.encode()),api['source']))
ck('literal full audit4b54e92e',audit==(T/'audit.lean.txt').read_text() and same(pin(audit.encode()),d['audit']))
ck('prior31-check full review retained with exact identity',d['checks_passed']==31 and d['checks_failed']==0 and repair['prior_review']==d['full_review']['commit'])
ck('exact two finish application frames',len(repair['frames'])==2)
forward=old
for i,f in enumerate(repair['frames']):
    ck('unique old frame'+str(i),forward.count(f['before'])==1);forward=forward.replace(f['before'],f['after'])
ck('whole forward reconstruction',forward==new)
back=new
for i,f in enumerate(reversed(repair['frames'])):
    ck('unique new reverse frame'+str(i),back.count(f['after'])==1);back=back.replace(f['after'],f['before'])
ck('whole reverse reconstruction',back==old)
ck('measured53-byte reduction only',len(new.encode())-len(old.encode())==-53)
ck('all imports opens options unchanged',re.findall(r'^(?:import|open|set_option) .+$',old,re.M)==re.findall(r'^(?:import|open|set_option) .+$',new,re.M))
ck('entire source through finish definition unchanged',old.split('  rcases profile with',1)[0]==new.split('  rcases profile with',1)[0])
ck('all ten complete inherited predicate bodies remain literal',api['complete_predicate_bodies']==d['complete_predicate_bodies'] and len(d['complete_predicate_bodies'])==10)
ck('all full public type bindings literal',api['raw_public_types']==d['raw_public_types'])
ck('all explicit caller bindings literal',api['argument_order']==d['argument_order'])
for full,raw in d['raw_public_types'].items():
    name=full.split('.')[-1]
    ck('actual complete222-byte source type',re.search(r'^theorem '+name+r'([\s\S]*?)\s*:=',new,re.M).group(1).rstrip()==raw and len(raw.encode())==222)
    ck('complete imported type and six callers','example'+raw+' :=' in audit and full+' '+' '.join(d['argument_order'][full]) in audit and len(d['argument_order'][full])==6)
ck('z0 implications precede exact selected term','(fun _ => deeper) (fun h => (Nat.zero_ne_one h).elim) selected' in new)
ck('z1 implications precede exact selected term','(fun h => (Nat.one_ne_zero h).elim) (fun _ => deeper) selected' in new)
ck('both applications are complete exact terms',new.count('    exact finish ')==2 and '    apply finish ' not in new)
ck('no proof placeholders or new axioms',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',re.sub(r'/-[\s\S]*?-/', '',new)))
result=json.loads((T/'RESULT.json').read_text());log=(T/'compile.stdout.log').read_text()
ck('original failed result literal',repair['original_result']==result)
ck('exact six measured compiler error sites',re.findall(r'\.lean:(\d+):\d+: error:',log)==['257','260','261','269','272','273'])
ck('actual first strict failure no object',not result['accepted'] and result['status']=='FAILED' and len(result['stages'])==1 and result['stages'][0]['returncode']==1 and result['stages'][0]['elapsed_seconds']==151.6778957819988 and result['stages'][0]['object_after'] is None)
ck('recovery sorryAx expressly rejected','sorryAx' in log and result['stages'][0]['only_permitted_axioms']==False)
for n,expected in repair['original_files'].items():ck('original evidence '+n,same(pin((T/n).read_bytes()),expected))
out=dict(schema='p196-independent-source-api-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING',reviewer='/root',source_author='/root/m193_research',reviewed_commit='83134fe3124e1273cd0a16833f2f94b79542ab02',module=d['module'],source=pin(new.encode()),audit=pin(audit.encode()),endpoints=api['endpoints'],raw_public_types=d['raw_public_types'],argument_order=d['argument_order'],complete_predicate_bodies=d['complete_predicate_bodies'],full_endpoint_count=1,explicit_caller_argument_count=6,retained_prior_review=d['full_review'],prior_checks_attributed_not_rerun=31,exact_frames=repair['frames'],original_result=pin((T/'RESULT.json').read_bytes()),original_log=pin((T/'compile.stdout.log').read_bytes()),checks=checks,checks_passed=len(checks),checks_failed=0,findings=['Explicit implication arguments bind both conditional histories and the selected same-row history in the intended order.','The exact failed apply-goal ordering is removed; all predicates, interfaces, physical-port derivations and accepted dependencies remain unchanged.','No native performance or acceptance claim is made.'],native_invocations=0,accepted_proof_repetitions=0)
(P/'COMBINED_REVIEW.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=out['status'],passed=out['checks_passed'],failed=0,report=pin((P/'COMBINED_REVIEW.json').read_bytes()))))
