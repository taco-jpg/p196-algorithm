import pathlib,json,re,hashlib
P=pathlib.Path('/tmp/p196-root95-final-qualification-reviews');I=json.loads((P/'INPUTS.json').read_text());N=json.loads((P/'SHARED_INTERFACES.json').read_text())
M=json.loads(pathlib.Path('/tmp/p196-root95-m220-169-inputs/MANIFEST.json').read_text());providers={x['module']:x for x in M['providers']}
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def decltype(text,name):return re.search(r'^(?:private )?(?:theorem|def|abbrev) '+re.escape(name)+r'([\s\S]*?)\s*:=',text,re.M).group(1).rstrip()
results={}
for key in ['M220','Low169']:
 s=I[key]['source'];a=I[key]['audit'];checks=[]
 def C(n,v,detail=''):checks.append(dict(id=n,passed=bool(v),detail=detail))
 if key=='M220':
  old=pathlib.Path('/tmp/p196-root95-m220-169-inputs/FourteenTwoSevenSixIncoming.lean').read_text();priorpath=pathlib.Path('/tmp/p196-root95-m220-repair-review/COMBINED_REVIEW.json');author='f5f2ab4cb524dcafc2a6325cc12671cad4b245fc'
  expected=old
  for n in ['forward_head_gt_ten_nongrowing','nongrowing_prefix','overflow_uncons','short_forward_nongrowing']:
   expected=re.sub(r'(?<![\w.])'+n+r'\b','Actual196FourteenSourceEighteenZeroReturn.'+n,expected)
  C('exact_five_qualifications_only',s==expected and len(s.encode())-len(old.encode())==210)
  C('current19481_source_pin',len(s.encode())==19481 and pin(s.encode())['git_blob']=='2f79f36909209f581a61723101390eea7c6f6979')
  fresh={}
  for n,entries in N['overlap_interfaces'].items():
   bodies=[]
   for e in entries:
    p=providers[e['module']];text=pathlib.Path(p['source']['path']).read_text();raw=decltype(text,n)
    assert all(pin(text.encode())[k]==p['source'][k] for k in ['bytes','sha256','git_blob'])
    assert raw==e['full_type'];bodies.append(raw)
   C('shared_complete_type_'+n,len(bodies)==2 and bodies[0]==bodies[1]);fresh[n]=entries
  local=set(re.findall(r'^(?:private )?(?:theorem|def|abbrev) (\w+)',s,re.M))
  unresolved=[n for n in fresh if n not in local and re.search(r'(?<![\w.])'+n+r'\b',s)]
  C('no_remaining_used_open_collision',not unresolved,str(unresolved))
  failed=pathlib.Path('/tmp/p196-root95-m220-169-run-1/p196-root95-evidence/targets/FourteenTwoSevenSixIncoming');fr=json.loads((failed/'RESULT.json').read_text());log=(failed/'compile.stdout.log').read_text()
  C('five_measured_primary_errors_preserved',not fr['accepted'] and fr.get('object') is None and log.count('error: ambiguous, possible interpretations')==5)
  priorCommit='8c7afc5ce318677b2f9fae1275471047f109d7f2';retained=13
  details=dict(shared_complete_interfaces=fresh,original_second_failure=dict(result=pin((failed/'RESULT.json').read_bytes()),compile_stdout=pin((failed/'compile.stdout.log').read_bytes()),seconds=fr['stages'][0]['elapsed_seconds'],custody_commit='c3636d3724e8a73a139d801c102b09965520d317'),first_whole_source_review='6ca75485bef1a77b962a4df02c3fb29db3dc330d',first_whole_source_observations=55,source_delta_bytes=210)
 else:
  old=pathlib.Path('/tmp/p196-root95-169-review/source.txt').read_text();priorpath=pathlib.Path('/tmp/p196-root95-169-review/COMBINED_REVIEW.json');author='311869ac769f21d098ed83d23ed8ed43d1a57537'
  frame='  (prefix_three actual_width_five_three)';replacement='  (actual_width_five_three)';C('exact_one_restricted_open_edit',old.count(frame)==1 and s==old.replace(frame,replacement))
  C('current34781_source_pin',len(s.encode())==34781 and pin(s.encode())['git_blob']=='4f4416bb3cf803b9402609dc8a95b76bac883282')
  C('exact_minus13_bytes',len(s.encode())-len(old.encode())==-13)
  structural=providers['P196.Actual196FourteenSourceEighteenZeroReturnStructure'];slice1=providers['P196.Actual196FourteenSourceNineReturnSlice01'];st=pathlib.Path(structural['source']['path']).read_text();sl=pathlib.Path(slice1['source']['path']).read_text()
  C('two_complete_prefix_three_types_identical',decltype(st,'prefix_three')==decltype(sl,'prefix_three'))
  C('same_four_public_proof_calls',s.count('rw [prefix_three,')==old.count('rw [prefix_three,')==4)
  C('clock_helper_retained','open Actual196FourteenSourceNineReturnSlice\n  (actual_width_five_three)' in s)
  priorCommit='1a15b0ad3308816635e456a3a694f1725f1d00d5';retained=60
  details=dict(chosen_prefix_three=dict(namespace='Actual196FourteenSourceEighteenZeroReturn',source=structural['source'],object=structural['object'],complete_type=decltype(st,'prefix_three')),historical_duplicate_prefix_three=dict(namespace='Actual196FourteenSourceNineReturnSlice',source=slice1['source'],object=slice1['object'],complete_type=decltype(sl,'prefix_three')),preventive_only=True,target_native_attempts=0,prior_frozen_target_status='NOT_RUN',source_delta_bytes=-13)
 prior=json.loads(priorpath.read_text());C('retained_exact_prior_source_review',prior['checks_passed']==retained and prior['checks_failed']==0 and pin(old.encode())==prior['source'])
 C('entire_audit_literal',pin(a.encode())==prior['audit'])
 C('no_holes_or_axiom_changes',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s+a))
 for name in prior['endpoints']:
  raw=decltype(s,name.rsplit('.',1)[1]);C('literal_full_type_'+name,raw==prior['raw_public_types'][name]);C('literal_full_caller_'+name,name+' '+' '.join(prior['argument_order'][name]) in a and 'example'+raw+' := by' in a)
 R=dict(schema='p196-distinct-name-qualification-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING' if all(x['passed'] for x in checks) else 'REVIEW_HAS_BLOCKERS',reviewer='Root95/Serotine95',reviewed_commit=author,module=prior['module'],source=pin(s.encode()),audit=pin(a.encode()),endpoints=prior['endpoints'],raw_public_types=prior['raw_public_types'],argument_order=prior['argument_order'],full_type_count=prior['full_type_count'],explicit_caller_argument_count=prior['explicit_caller_argument_count'],checks_passed=sum(x['passed'] for x in checks),checks_failed=sum(not x['passed'] for x in checks),checks=checks,retained_prior_review=dict(commit=priorCommit,pin=pin(priorpath.read_bytes()),observations=retained),details=details,public_proofs_mathematically_unchanged=True,audit_changed=False,native_acceptance=False,operations=dict(native_invocations=0,accepted_provider_rebuilds=0,accepted_provider_replays=0))
 (P/(key+'_REVIEW.json')).write_text(json.dumps(R,indent=2,ensure_ascii=False)+'\n');results[key]=R
print(json.dumps({k:{'status':v['status'],'passed':v['checks_passed'],'failed':v['checks_failed'],'failures':[c for c in v['checks'] if not c['passed']],'report':pin((P/(k+'_REVIEW.json')).read_bytes())} for k,v in results.items()}))
