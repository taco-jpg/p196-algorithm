import hashlib,json,pathlib,re
P=pathlib.Path('/tmp/p196-root95-1011-closed-review');I=json.loads((P/'INPUTS.json').read_text())
old=pathlib.Path('/tmp/p196-root95-170-continuations-inputs/OneZeroEleven.source.lean').read_text()
audit=pathlib.Path('/tmp/p196-root95-170-continuations-inputs/OneZeroEleven.audit.lean').read_text()
new,R,d=I['source'],I['repair'],I['peer']
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(p,q):return all(p[k]==q[k] for k in ['bytes','sha256','git_blob'])
checks=[]
def ck(name,b):
    checks.append(dict(name=name,passed=bool(b)));assert b,name
ck('exact old2e573261 source',same(pin(old.encode()),R['previous_source']) and same(pin(old.encode()),d['source']))
ck('exact currentf0fd7c1f source',same(pin(new.encode()),R['source']) and R['source']['git_blob']=='f0fd7c1f055251e4a0252fdcd5a5111d547d210f')
ck('exact literal auditfd3568d6',same(pin(audit.encode()),R['audit']) and same(pin(audit.encode()),d['audit']))
ck('prior distinct54-check source review',d['checks_passed']==54 and d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING')
ck('exact three deletion frames',len(R['frames'])==3)
forward=old
for i,f in enumerate(R['frames']):
    ck('unique before frame'+str(i),forward.count(f['old'])==1)
    ck('only one redundant decide deletion'+str(i),f['old'].replace('    decide\n','')==f['new'])
    forward=forward.replace(f['old'],f['new'])
ck('complete forward reconstruction',forward==new)
back=new
for i,f in enumerate(reversed(R['frames'])):
    ck('unique reverse frame'+str(i),back.count(f['new'])==1)
    back=back.replace(f['new'],f['old'])
ck('complete reverse reconstruction',back==old)
ck('exact minus33-byte delta',len(new.encode())-len(old.encode())==-33)
ck('imports namespace opens and options literal',re.findall(r'^(?:import|open|set_option) .+$',old,re.M)==re.findall(r'^(?:import|open|set_option) .+$',new,re.M))
names=[]
for ep in d['endpoints']:
    name=ep if isinstance(ep,str) else ep.get('fully_qualified_name',ep.get('name'))
    if '.' not in name:name=d['module']+'.'+name
    names.append(name);short=name.rsplit('.',1)[1]
    raw=lambda s:re.search(r'^theorem '+short+r'([\s\S]*?)\s*:=',s,re.M).group(1).rstrip()
    ck('whole public type '+short,raw(old)==raw(new)==d['raw_public_types'][name])
    ck('whole imported type '+short,'example'+raw(new)+' :=' in audit)
    ck('explicit caller order '+short,name+' '+' '.join(d['argument_order'][name]) in audit)
start=old.index('theorem actual196_one_zero_eleven_growing_history')
ck('entire two public proof bodies literal',old[start:]==new[new.index('theorem actual196_one_zero_eleven_growing_history'):])
ck('no forbidden mechanisms',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',re.sub(r'/-[\s\S]*?-/', '',new)))
target=pathlib.Path('/tmp/p196-root95-170-continuations-run-1/p196-root95-evidence/targets/OneZeroElevenGrowingHistory')
result=json.loads((target/'RESULT.json').read_text());log=(target/'compile.stdout.log').read_text()
ck('exact three measured no-goals errors',re.findall(r'\.lean:(\d+):4: error: no goals to be solved',log)==['81','85','89'] and log.count('error:')==3)
ck('original strict failure noobject no later stages',not result['accepted'] and result.get('object') is None and len(result['stages'])==1 and result['stages'][0]['returncode']==1 and result['stages'][0]['elapsed_seconds']==47.4871496020005)
ck('recovery axioms rejected','sorryAx' in log and result['status']=='FAILED')
report=dict(schema='p196-independent-source-api-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING',independent=True,reviewer='/root',source_author='/root/receiver_review',reviewed_commit='74746292835c0f2780f322ff73222349910ad024',source_author_final='74746292835c0f2780f322ff73222349910ad024',module=d['module'],source=pin(new.encode()),audit=pin(audit.encode()),endpoints=names,raw_public_types=d['raw_public_types'],argument_order=d['argument_order'],full_endpoint_count=2,explicit_caller_argument_count=14,retained_prior_review=R['previous_independent_review'],exact_frames=R['frames'],original_result=pin((target/'RESULT.json').read_bytes()),original_compile_stdout=pin((target/'compile.stdout.log').read_bytes()),checks=checks,checks_passed=sum(x['passed'] for x in checks),checks_failed=sum(not x['passed'] for x in checks),findings=['The measured errors are precisely redundant decide invocations after rw already closed each private carry goal.','Only those three tactic lines are removed; all hypotheses, two public proofs, full1880/9156-byte types,14 caller arguments and accepted169 dependency remain literal.','This source-only review makes no native acceptance claim.'],native_invocations=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
(P/'COMBINED_REVIEW.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=report['status'],passed=report['checks_passed'],failed=report['checks_failed'],report=pin((P/'COMBINED_REVIEW.json').read_bytes()))))
