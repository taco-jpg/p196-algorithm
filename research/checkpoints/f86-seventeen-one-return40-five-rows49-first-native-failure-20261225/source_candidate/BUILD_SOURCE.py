from pathlib import Path
import json, re, hashlib

ROOT = Path('/workspace/scratch/audit-seventeen-one-return40-five-rows49-0001')
PACKET = ROOT / 'packet'
PACKET.mkdir(parents=True, exist_ok=True)
OLD = Path('/workspace/scratch/audit-seventeen-one-return40-six-high100-first-native-0001')
MODULE = 'SeventeenOneU26OneReturn40FiveRows49'
NAMESPACE = 'P196.Research.' + MODULE
ENDPOINT = 'same_u26_one_return40_five_rows49'
PARENT_MODULE = 'SeventeenOneU26OneReturn40SixHigh100Exclusion'
PARENT_ENDPOINT = 'same_u26_one_return40_six_high100_excluded'

def fp(b):
    if isinstance(b, str): b = b.encode()
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest(), git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), mode='100644')

def write(name, body):
    p=PACKET/name; p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(body if isinstance(body, bytes) else body.encode())

def save(name, obj):
    write(name,json.dumps(obj,indent=2,ensure_ascii=False)+'\n')

parent=(OLD/'source'/f'{PARENT_MODULE}.lean').read_text()
parent_audit=(OLD/'source'/f'{PARENT_MODULE}Audit.lean').read_text()
helper_source=(OLD/'supplier/SixHigh100SamePredecessorExclusion.lean').read_text()
header=parent[parent.index('theorem '+PARENT_ENDPOINT):parent.index(' := by',parent.index('theorem '+PARENT_ENDPOINT))]
boundary='    Q U L 40=1 →\n'
assert header.count(boundary)==1
prefix,conclusion=header.split(boundary)
prefix+=boundary
actual_args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
late_args='h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40'
assert len(actual_args.split())==50 and len(late_args.split())==12

copy_names=['row_bit','row_high','row_ng','row_grow']
copies=[]; helpers=''
for name in copy_names:
    start=helper_source.index('private theorem '+name+' ')
    end=helper_source.find('\nprivate theorem ',start+1)
    if end<0: end=helper_source.index('\ntheorem ',start+1)
    body=helper_source[start:end]
    helpers+=body+'\n'
    copies.append(dict(name=name,source='reference/CheckedSource42.lean',start=start,end=end,complete_span=body,binding=fp(body)))

scalars='''private theorem low01_high111_lower (u t r a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : (u+a)/10=1) (ht : (t+b)/10=1) (hr : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10) :
    17 ≤ u := by
  have u9 : 9 ≤ u := by omega
  have t9 : 9 ≤ t := by omega
  have r9 : 9 ≤ r := by omega
  by_cases small : u ≤ 16
  · by_cases exact9 : u=9
    · have a1 : a=1 := by omega
      have tIs9 : t=9 := by omega
      have b1 : b=1 := by omega
      have r0 : r=0 := by omega
      omega
    · have u10 : 10 ≤ u := by omega
      have t13 : t ≤ 13 := by omega
      by_cases tIs9 : t=9
      · have b1 : b=1 := by omega
        have r0 : r=0 := by omega
        omega
      · have t10 : 10 ≤ t := by omega
        have r8 : r ≤ 8 := by omega
        omega
  · omega

private theorem one_ten_predecessor_upper (z low p back u : Nat)
    (hb : back ≤ 1) (hp : p=1 ∨ p=10)
    (e : u=(z+low)%10+(p+back)%10) : u ≤ 11 := by
  have digit : (z+low)%10 < 10 := Nat.mod_lt _ (by decide)
  rcases hp with h | h
  · subst p
    have small : 1+back < 10 := by omega
    rw [Nat.mod_eq_of_lt small] at e
    omega
  · subst p
    have modulo : (10+back)%10=back := by omega
    rw [modulo] at e
    omega

'''

generic_header='''theorem same_one_ten_predecessor_high111_impossible
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hi : i+1<W) (hPi : P i=1 ∨ P i=10)
    (hUl : carry U (i+1)=0)
    (hTl : carry (nextColumns U L) (i+1)=1)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry (nextColumns U L) (L-(i+1))=1)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=1) :
    False'''
generic_proof=''' := by
  have hiL : i+1<L := by omega
  have eu := row_high U L (i+1) hU hiL
  have etHigh := row_high (nextColumns U L) L (i+1) hT hiL
  have erHigh := row_high (nextColumns (nextColumns U L) L) L (i+1) hR hiL
  have et := row_ng U L (i+1) hU hiL hcU
  have er := row_ng (nextColumns U L) L (i+1) hT hiL hcT
  simp only [Nat.add_assoc,Nat.reduceAdd,hUh] at eu
  simp only [Nat.add_assoc,Nat.reduceAdd,hTh] at etHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,hRh] at erHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,hUl,Nat.add_zero] at et
  simp only [Nat.add_assoc,Nat.reduceAdd,hTl] at er
  have ab := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have bb := row_bit (nextColumns U L) L (L-(i+2)) hT (Nat.sub_le _ _)
  have cb := row_bit (nextColumns (nextColumns U L) L) L (L-(i+2)) hR (Nat.sub_le _ _)
  have lower := low01_high111_lower
    (U (i+1)) (nextColumns U L (i+1)) (nextColumns (nextColumns U L) L (i+1))
    (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
    (carry (nextColumns (nextColumns U L) L) (L-(i+2)))
    ab bb cb eu.symm etHigh.symm erHigh.symm et er
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i+1) (by omega)] at ep
  have pb := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
  have upper := one_ten_predecessor_upper
    (P (i+1)) (carry P (i+1)) (P i) (carry P (W-(i+1))) (U (i+1)) pb hPi ep
  exact (by decide : ¬ ((17 : Nat) ≤ 11)) (lower.trans upper)

'''

five_rows='''    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      U 49≠6 ∧
      ((Q U L 48=3 ∧ carry U 50=0 ∧ carry (T U L) 50=1 ∧ carry (R U L) 50=1 ∧
        ((U 49=8 ∧ T U L 49=17 ∧ R U L 49=15 ∧ Q U L 49=10 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=18 ∧ R U L 49=17 ∧ Q U L 49=15 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1))) ∨
       (Q U L 48=12 ∧ carry U 50=1 ∧ carry (T U L) 50=0 ∧ carry (R U L) 50=0 ∧
        ((U 49=10 ∧ T U L 49=1 ∧ R U L 49=3 ∧ Q U L 49=6 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=10 ∧ T U L 49=2 ∧ R U L 49=5 ∧ Q U L 49=10 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=11 ∧ T U L 49=3 ∧ R U L 49=7 ∧ Q U L 49=15 ∧ P 49=5 ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1)))))'''

actual_header=prefix.replace('theorem '+PARENT_ENDPOINT,'theorem '+ENDPOINT,1)+'    (\n'+conclusion+'\n    ) ∧\n'+five_rows
actual_proof=''' := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := P196.Research.SeventeenOneU26OneReturn40SixHigh100Exclusion.same_u26_one_return40_six_high100_excluded
    '''+actual_args+' '+late_args+'''
  refine ⟨previous,?_⟩
  intro q4215 q4415 u4
  have no7 : U 49≠7 := (previous.2 q4215 q4415 u4).1
  have prior48 := previous.1.1.2 q4215 q4415 u4
  have current49 := previous.1.2 q4215 q4415 u4
  clear previous
  have v50 : 50 ≤ V := prior48.1
  clear prior48
  have hi : 49+1<W := by
    rw [hWV]
    exact Nat.lt_succ_of_le v50
  obtain ⟨_p13,_c499,_cl50,_bh50,_ch50,_qfuture,rows49,_ancestor49⟩ := current49
  have no6 : U 49≠6 := by
    intro u6
    rcases rows49 with ⟨_q3,ul50,tl50,_rl50,rows⟩ | ⟨_q12,_ul50,_tl50,_rl50,rows⟩
    · rcases rows with h | h | h | h
      · obtain ⟨_u6,_t14,_r10,_q1,ps,uh50,th50,rh50⟩ := h
        exact same_one_ten_predecessor_high111_impossible
          P U W L 49 hP hU hT hR hLW hGrowP hPU hcU hcT hi ps ul50 tl50 uh50 th50 rh50
      · exact (by decide : (7 : Nat)≠6) (h.1.symm.trans u6)
      · exact (by decide : (8 : Nat)≠6) (h.1.symm.trans u6)
      · exact (by decide : (8 : Nat)≠6) (h.1.symm.trans u6)
    · rcases rows with h | h | h
      · exact (by decide : (10 : Nat)≠6) (h.1.symm.trans u6)
      · exact (by decide : (10 : Nat)≠6) (h.1.symm.trans u6)
      · exact (by decide : (11 : Nat)≠6) (h.1.symm.trans u6)
  refine ⟨no6,?_⟩
  rcases rows49 with ⟨q3,ul50,tl50,rl50,rows⟩ | ⟨q12,ul50,tl50,rl50,rows⟩
  · refine Or.inl ⟨q3,ul50,tl50,rl50,?_⟩
    rcases rows with h | h | h | h
    · exact False.elim (no6 h.1)
    · exact False.elim (no7 h.1)
    · exact Or.inl h
    · exact Or.inr h
  · exact Or.inr ⟨q12,ul50,tl50,rl50,rows⟩

'''

options='''open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''
source='import '+PARENT_MODULE+'\n\nnamespace '+NAMESPACE+'\n'+options+helpers+scalars+generic_header+generic_proof+actual_header+actual_proof+'#print axioms same_one_ten_predecessor_high111_impossible\n#print axioms '+ENDPOINT+'\nend '+NAMESPACE+'\n'
generic_args='P U W L i hP hU hT hR hLW hGrowP hPU hcU hcT hi hPi hUl hTl hUh hTh hRh'
audit='import '+MODULE+'\n'+options+generic_header.replace('theorem same_one_ten_predecessor_high111_impossible','theorem literal_same_one_ten_predecessor_high111_impossible',1)+' :=\n  '+NAMESPACE+'.same_one_ten_predecessor_high111_impossible\n    '+generic_args+'\n\n'+actual_header.replace('theorem '+ENDPOINT,'theorem literal_'+ENDPOINT,1)+' :=\n  '+NAMESPACE+'.'+ENDPOINT+'\n    '+actual_args+'\n\n#print axioms literal_same_one_ten_predecessor_high111_impossible\n#print axioms literal_'+ENDPOINT+'\n'
write(MODULE+'.lean',source);write(MODULE+'Audit.lean',audit)
write('reference/ParentActual50.lean',parent);write('reference/ParentActual50Audit.lean',parent_audit);write('reference/CheckedSource42.lean',helper_source)
for name,target in [('LEAN_VERIFICATION.json','reference/PARENT_LEAN_VERIFICATION.json'),('CHECKED_PUBLICATION_COMPLETE.json','reference/PARENT_CHECKED_PUBLICATION.json'),('source_candidate/PUBLIC_TYPES.json','reference/PARENT_PUBLIC_TYPES.json'),('PRIOR_ATTEMPT_HISTORY.json','history/PRIOR_ATTEMPT_HISTORY.json')]:
    write(target,(OLD/name).read_bytes())
write('history/PARENT_TERMINAL_SCOPE.json',(OLD/'checked_packet/CURRENT_RESULT_SCOPE.json').read_bytes())
save('EXACT_PRIVATE_COPIES.json',{'schema':1,'provider_source':fp(helper_source),'copies':copies,'complete_spans_exact':all(c['complete_span'] in source for c in copies)})
save('PUBLIC_TYPES.json',{'schema':1,'module':MODULE,'source':fp(source),'literal_audit':fp(audit),'public_endpoints':[{'name':'same_one_ten_predecessor_high111_impossible','argument_count':len(generic_args.split()),'arguments':generic_args.split(),'complete_source_header':generic_header,'complete_literal_audit_header':generic_header.replace('theorem same_one_ten_predecessor_high111_impossible','theorem literal_same_one_ten_predecessor_high111_impossible',1)},{'name':ENDPOINT,'argument_count':50,'arguments':actual_args.split(),'late_conclusion_guards':12,'complete_source_header':actual_header,'complete_literal_audit_header':actual_header.replace('theorem '+ENDPOINT,'theorem literal_'+ENDPOINT,1)}],'new_actual_caller_premises':0})
save('PARENT_CONCLUSION_PRESERVATION.json',{'schema':1,'parent_source_commit':'f7e7b89cd4d241b793fcb13c85e73062b88ac351','parent_checked_commit':'2217fd6cefb44d4a8bfdce9a6ab2eb4482fcf409','parent_checked_readback':'12558372e92e8687afef170cf04fffc99bee706b','complete_parent_header':header,'complete_parent_guarded_conclusion':conclusion,'conclusion_binding':fp(conclusion),'retained_complete_parent_occurrences':actual_header.count(conclusion),'literal_complete_parent_occurrences':audit.count(conclusion),'same_50_arguments':actual_args.split(),'same_12_conclusion_guards':late_args.split(),'same_A_P_U_V_W_L':True,'new_caller_premises':0,'appended_conclusion':five_rows,'original17_consumer_constructed':False})
save('SOURCE_SCOPE.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','task':'p196-f86-u26-one-sevenrows49-column50-continuation','owner':'Root468 / bowen','execution_authority_for_this_candidate':None,'basis_claim_fence':3,'claim_phase':'Existing source research scope; no additional native authority inferred from the closed parent sequence.','new_argument':'Reflected high111 and low U/T=01 force U(i+1)>=17; SAME growing P with P(i) in {1,10} forces U(i+1)<=11. This excludes the U49=6 row, while the checked parent already excludes U49=7.','remaining_rows':5,'parent_rows_not_reenumerated':True,'generic_requires_q_future':False,'actual_history_all_original_hypotheses_retained':True,'strict_width':'49+1<W follows from retained 50<=V and W=V+1; no new caller width premise.','invariant_or_branch_closure_claimed':False,'q_value_cycle_claimed':False,'all_prior_column50_seconds':'612.2148865589926','cost_reset':False,'native_processes':0,'accepted_supplier_stage_reruns':0,'canonical_admission':False,'P196':'UNDECIDED'})

roots=Path('/workspace/scratch/root468-original-u26-one-sevenrows49-full151/supplier_evidence')
search_rows=[];matches=[]
for f in sorted(roots.glob('*/source.lean')):
    s=f.read_text();search_rows.append({'path':str(f),'binding':fp(s)})
    for m in re.finditer(r'(?m)^(?:private )?theorem\s+([A-Za-z0-9_]+)',s):
        end=s.find(':=',m.start());h=s[m.start():end]
        if end>=0 and len(h)<5500 and re.search(r'(high111|one_ten|low011|double_high)',h):matches.append({'file':str(f),'name':m.group(1),'header':h})
save('BOUNDED_DEDUPLICATION.json',{'schema':1,'status':'BOUNDED_RETAINED_INTERFACE_SEARCH_ONLY','complete_source_files':search_rows,'matched_headers':matches,'matching_exact_new_generic_interface_found':False,'scope_not_repository_wide':True,'historical_native_or_finite_suites_rerun':0,'related_distinct_interface':'The separately reported SAME P=1 / low P-next=0 / low U/T=10 / reflected101 exclusion has different required carries.'})

checks=[]
def check(name,ok):
    checks.append({'name':name,'pass':bool(ok)})
    assert ok,name
check('parent_source_exact',fp(parent)['sha256']=='7d5f2cd981c8bd028c3503ad02c6be763a6d51b0af8c56a43824b95556873a86')
check('parent_audit_exact',fp(parent_audit)['sha256']=='cfef51ba15785659914376b814aa0dc27143636d2d30a88995ff80bc4cba7d1f')
check('all_50_parameters_retained',len(actual_args.split())==50)
check('all_12_guards_retained',len(late_args.split())==12)
check('whole_parent_conclusion_source',actual_header.count(conclusion)==1)
check('whole_parent_conclusion_audit',audit.count(conclusion)==1)
check('literal_parent_header_matches_source',parent_audit[parent_audit.index('theorem literal_'+PARENT_ENDPOINT):parent_audit.index(' :=\n')].replace('theorem literal_','theorem ',1)==header)
check('generic_21_arguments',len(generic_args.split())==21)
check('new_no_caller_width',actual_header[:actual_header.index(boundary)]==prefix[:prefix.index(boundary)].replace('theorem '+PARENT_ENDPOINT,'theorem '+ENDPOINT,1))
check('four_exact_private_copies',len(copies)==4 and all(c['complete_span'] in source for c in copies))
check('one_new_generic_and_one_actual_endpoint',len(re.findall(r'(?m)^theorem ',source))==2)
check('six_private_declarations',len(re.findall(r'(?m)^private theorem ',source))==6)
check('two_literal_audit_endpoints',len(re.findall(r'(?m)^theorem literal_',audit))==2)
check('two_source_axiom_queries',len(re.findall(r'(?m)^#print axioms ',source))==2)
check('two_literal_axiom_queries',len(re.findall(r'(?m)^#print axioms ',audit))==2)
check('no_sorry_admit_axiom_native_decide',re.search(r'\b(sorry|admit|axiom|native_decide)\b',source) is None)
check('source_only_no_native_output',not list(PACKET.glob('*.olean')))
check('five_correlated_rows',sum(five_rows.count('U 49='+str(i)+' ∧ T') for i in [8,10,11])==5)
save('AUTHOR_BOUNDED_DATA.json',{'schema':1,'status':'PASS_SOURCE_STRUCTURE_ONLY','checks':checks,'total':len(checks),'passed':sum(c['pass'] for c in checks),'failed':0,'native_or_enumeration_executed':False})
write('BUILD_SOURCE.py',Path(__file__).read_bytes())
manifest=[{'path':p.relative_to(PACKET).as_posix(),**fp(p.read_bytes())} for p in sorted(PACKET.rglob('*')) if p.is_file()]
(ROOT/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'files':len(manifest),'source':fp(source),'audit':fp(audit),'checks':len(checks),'source_only':True,'root':str(ROOT)},indent=2))
