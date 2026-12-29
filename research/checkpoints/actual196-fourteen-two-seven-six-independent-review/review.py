from pathlib import Path
import json,re,hashlib,itertools
P=Path('/tmp/p196-root95-m220-review');I=json.loads((P/'INPUTS.json').read_text());s=I['source'];a=I['audit']
M=json.loads(Path('/tmp/p196-root95-29128-repaired-native-inputs/MANIFEST.json').read_text());providers={r['module']:r for r in M['providers']}
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
checks=[]
def C(n,v,detail=''):checks.append(dict(id=n,passed=bool(v),detail=detail))
module='P196.Actual196NongrowthAdjacency.FourteenTwoSevenSixIncoming';name=module+'.actual196_fourteen_two_seven_six_two_step_history';short=name.rsplit('.',1)[1]
raw=re.search(r'^theorem '+short+r'([\s\S]*?)\s*:=',s,re.M).group(1).rstrip()
args=['k','W','a','b','c','d','hW','ha','hb','hc','hcanon','hprefix']
C('whole_source_pin',pin(s.encode())['git_blob']=='1208d469df6f180d7eff0bab5c13b6cb9bd38a0b' and len(s.encode())==19103)
C('whole_audit_pin',pin(a.encode())['git_blob']=='bc934c88d51ae047627a5c53399e73630e9bf557' and len(a.encode())==3041)
C('literal_namespace','namespace '+module+'\n' in s)
C('single_direct_accepted_import',re.findall(r'^import (\S+)',s,re.M)==['Lean','P196.Actual196NongrowthAdjacency.FourteenElevenSevenSixExclusion'])
C('strict_source_and_audit_options',all('set_option '+x+' false' in s and 'set_option '+x+' false' in a for x in ['autoImplicit','Elab.async']))
C('no_holes_custom_axioms_or_native_decide',not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',s+a))
C('one_public_endpoint',re.findall(r'^theorem (\w+)',s,re.M)==[short])
C('whole2071byte_type',len(raw.encode())==2071)
C('exact_full_imported_example','example'+raw+' := by' in a)
C('all_twelve_callers',name+' '+' '.join(args) in a)
C('whole_endpoint_axiom_requests','#print axioms '+name in s and '#print axioms '+name in a)
C('two_actual_predecessor_calls',s.count('ZeroGapASecondActual.previous_columns k W d hk hcanon')==2)
C('two_same_width_ng_equations',s.count('have hLW : L = W := by simpa [nextWidth,hng] using hwidth')==2)
C('actual_clock_normalization','simpa only [Nat.sub_sub,Nat.reduceAdd] using hq' in s)
C('retained_two_complete_pointwise_joins',raw.count('∀ i : Nat, i < ')==2)
C('retained_four_full_physical_vectors',raw.count('[carry (columnSum')==4)
C('retained_two_terminal_divisions','(columnSum p L 3+carry (columnSum p L) (L-4))/10 = 1-b' in raw and '(columnSum q K 3+carry (columnSum q K) (K-4))/10 = b' in raw)
C('inherited_history_uses_same_q','(k-2) K a b c q hK ha hb hc hqnorm oldPrefix' in s)
C('exception_uses_actual_M218','k W a b c d (by omega) ha hb hc hcanon hprefix' in s)
selection={
'P196.Actual196NongrowthAdjacency.FourteenElevenSevenSixExclusion':['actual196_fourteen_two_seven_six_bit_restriction'],
'P196.Actual196TwoFourteenOuterLastRows':['actual_three_ten_plus_growing_history'],
'P196.Actual196FourteenSourceEighteenZeroReturnStructure':['nongrowing_prefix','actual_width_four_positive','image_four','forward_head_gt_ten_nongrowing','short_forward_nongrowing','overflow_uncons'],
'P196.Actual196BSecondNongrowingRootOneGrowingRestriction':['growing_output_bounds'],
'P196.Direct196Overflow.ZeroGapASecondActual':['previous_columns'],
'P196.Agent104P620Witness.PrefixInverse':['NoOverflow.mem_noOverflowPred'],
'P196.Foundations.LychrelDigitSums':['carry_bounded','folded_emission_no_overflow','canonical_admissible']}
bindings={}
for mod,names in selection.items():
 r=providers[mod];text=Path(r['source']['path']).read_text()
 C(mod+'_whole_source_pin',all(pin(text.encode())[x]==r['source'][x] for x in ['bytes','sha256','git_blob']))
 interfaces={}
 for n in names:
  m=re.search(r'^theorem '+re.escape(n)+r'([\s\S]*?)\s*:=',text,re.M);C(mod+'.'+n+'_interface',m is not None)
  if m:interfaces[n]=m.group(1).rstrip()
 bindings[mod]=dict(source=r['source'],object=r['object'],acceptance=r.get('acceptance'),complete_imported_interfaces=interfaces)
text=Path(providers['P196.Actual196TwoFourteenOuterLastRows']['source']['path']).read_text();predicates={}
for n in ['ThreeTenPlusGrowingHistory','ThreeTenPlusGrowingCases']:
 m=re.search(r'^def '+n+r'[\s\S]*?(?=\n(?:theorem|def|#print|end)\b)',text,re.M);C(n+'_complete_body',m is not None);predicates[n]=m.group(0) if m else None
def inverse(row):
 states=[([],0,0)]
 for y in row:
  next_states=[]
  for xs,low,high in states:
   for x in range(19):
    for rev in range(2):
     if (x+rev)//10==high and (x+low)%10+(x+rev)%10==y:
      next_states.append((xs+[x],(x+low)//10,rev))
  states=next_states
 return [x[0] for x in states]
def low_vector(row):
 carries=[0]
 for x in row:carries.append((x+carries[-1])//10)
 return carries
cases=[]
for av,bv,cv in itertools.product(range(2),repeat=3):
 current=[14,2+9*av,7+9*bv,6+9*cv]
 p=[7,1+4*av,3+5*bv+10*av,13-10*bv-av+(4+av)*cv]
 q=[3,10+2*av,11+5*av+2*bv,6+5*bv+2*cv-av*(1-cv)]
 pl=[0,0,0,av,1-bv];ph=[0,0,av,1-bv,(av+cv)%2]
 ql=[0,0,1,1,bv];qh=[0,1,1,bv,av*(1-cv)]
 ips=inverse(current);iqs=inverse(p)
 ok=ips==[p] and iqs==[q] and low_vector(p)==pl and low_vector(q)==ql
 ok=ok and all((p[i]+pl[i])%10+(p[i]+ph[i+1])%10==current[i] and (p[i]+ph[i+1])//10==ph[i] for i in range(4))
 ok=ok and all((q[i]+ql[i])%10+(q[i]+qh[i+1])%10==p[i] and (q[i]+qh[i+1])//10==qh[i] for i in range(4))
 C('independent_inverse_and_physical_ports_'+str(av)+str(bv)+str(cv),ok)
 cases.append(dict(a=av,b=bv,c=cv,current=current,p=p,q=q,p_low=pl,p_high=ph,q_low=ql,q_high=qh,unique_p=ips,unique_q=iqs,passed=ok))
C('old_prefix_difference_zero_exactly_selector',all((av*(1-cv)==0)==(av==0 or cv==1) for av,cv in itertools.product(range(2),repeat=2)))
C('remaining_allowed_exception_3121810',next(x['q'] for x in cases if (x['a'],x['b'],x['c'])==(1,1,0))==[3,12,18,10])
C('M218_excludes_only_forbidden_bit_corner','have cone := restriction aone bzero' in s)
C('no_occurrence_or_closed_descent_claim','no closed descent is asserted' in s)
parent=providers['P196.Actual196NongrowthAdjacency.FourteenElevenSevenSixExclusion']
C('current_accepted_M218_source_object',parent['source']['git_blob']=='1476457e69868efdb1d4df5f2d24b181a48b8658' and parent['object']['git_blob']=='c7fe78633178734bc72ccb58b003275fcf8259a1')
R=dict(schema='p196-distinct-whole-source-api-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING' if all(x['passed'] for x in checks) else 'REVIEW_HAS_BLOCKERS',reviewer='Root95/Serotine95',source_author='M193/Serotine659',reviewed_commit=I['author_commit'],module=module,source=pin(s.encode()),audit=pin(a.encode()),endpoints=[name],raw_public_types={name:raw},argument_order={name:args},full_type_count=1,explicit_caller_argument_count=12,full_source_read=True,full_audit_read=True,checks_passed=sum(x['passed'] for x in checks),checks_failed=sum(not x['passed'] for x in checks),checks=checks,complete_imported_interfaces=bindings,complete_parent_predicates=predicates,independent_parameter_case_observations=cases,source_changed=False,audit_changed=False,native_acceptance=False,observed_axioms=None,findings=['Both inverse calculations concern the original NoOverflow relation; the executable predecessor list is used through its accepted membership theorem. Eight bit triples are the entire declared parameter range, not finite samples of orbit time or width.','Every first and second backward row is the SAME canonical predecessor supplied by previous_columns. Both original pointwise joins and both normalized clocks remain in the full statement.','The four carry vectors and terminal quotients match the same actual rows. Overlapping physical cuts at small widths are not replaced by independent scalar witnesses.','Fourteen-head nongrowth uses the accepted upper bound on a growing head; the next7-row is nongrowing because second1 or5 is strictly below its possible growing lower bound6.','The CP152 ThreeTenPlusGrowingHistory is imported whole only when a0 or c1 makes the exact fourth correction zero.','The a1,c0 case invokes accepted M218 on the original current row and excludes b0, leaving precisely the actual3121810 row. No stronger or completed conjecture claim follows.'],limitations='This report contains independent mathematical/source/API observations only. Strict Lean4.19 compilation, same-object kernel replay and full imported audit remain required. Accepted suppliers are not recompiled or replayed.',operations=dict(native_invocations=0,accepted_provider_builds=0,accepted_provider_replays=0))
(P/'COMBINED_REVIEW.json').write_text(json.dumps(R,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=R['status'],checks_passed=R['checks_passed'],checks_failed=R['checks_failed'],failed=[x for x in checks if not x['passed']],report=pin((P/'COMBINED_REVIEW.json').read_bytes())),indent=2))


