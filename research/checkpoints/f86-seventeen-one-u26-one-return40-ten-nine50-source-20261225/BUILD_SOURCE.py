from pathlib import Path
import json,hashlib,re
ROOT=Path('/workspace/scratch/audit-seventeen-one-return40-ten-nine50-0001')
PACKET=ROOT/'packet';PACKET.mkdir(parents=True,exist_ok=True)
P=Path('/workspace/scratch/audit-seventeen-one-return40-five-rows49-0001')
G=Path('/workspace/scratch/audit-three-twelve-ten-same-predecessor-return-0001')
OLD=Path('/workspace/scratch/audit-seventeen-one-return40-six-high100-first-native-0001')
PM='SeventeenOneU26OneReturn40FiveRows49';PE='same_u26_one_return40_five_rows49'
M='SeventeenOneU26OneReturn40TenNine50';E='same_u26_one_return40_ten_nine50';NS='P196.Research.'+M
GM='ThreeTwelveTenSamePredecessorReturn'
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,b):
 p=PACKET/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode())
def save(n,v):put(n,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
parent=(P/'packet'/f'{PM}.lean').read_text();paudit=(P/'packet'/f'{PM}Audit.lean').read_text()
pt=json.loads((P/'packet/PUBLIC_TYPES.json').read_text());ph=pt['public_endpoints'][1]['complete_source_header']
bd='    Q U L 40=1 →\n';prefix,conclusion=ph.split(bd);prefix+=bd
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
late='h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40'
appendix='''    (Q U L 42=15 → Q U L 44=15 → U 46=4 → Q U L 48=3 → Q U L 49=10 →
      51≤V ∧ 53≤L ∧
      U 50=4 ∧ T U L 50=9 ∧ R U L 50=9 ∧ Q U L 50=9 ∧
      carry U 51=0 ∧ carry (T U L) 51=1 ∧ carry (R U L) 51=1 ∧
      carry U (L-51)=1 ∧ carry (T U L) (L-51)=0 ∧ carry (R U L) (L-51)=0 ∧
      carry P 50=P 49/10 ∧
      ((P 50=1 ∧ carry P (W-50)=0 ∧ carry P 51=0) ∨
       (P 50=10 ∧ carry P (W-50)=1 ∧ carry P 51=1)))'''
header=prefix.replace('theorem '+PE,'theorem '+E,1)+'    (\n'+conclusion+'\n    ) ∧\n'+appendix
width='''private theorem successor_widths (V W L : Nat)
    (hW : W=V+1) (hL : L=W+1) (hi : 51<W) : 51≤V ∧ 53≤L := by
  omega

'''
proof=''' := by
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have previous := P196.Research.SeventeenOneU26OneReturn40FiveRows49.same_u26_one_return40_five_rows49
    '''+args+' '+late+'''
  refine ⟨previous,?_⟩
  intro q4215 q4415 u4 q483 q4910
  have prior48 := previous.1.1.1.2 q4215 q4415 u4
  have rows49 := (previous.2 q4215 q4415 u4).2
  clear previous
  have v50 : 50≤V := prior48.1
  have pl49 : carry P 49=0 := prior48.2.2.2.1
  clear prior48
  have hi : 49+1<W := by
    rw [hWV]
    exact Nat.lt_succ_of_le v50
  rcases rows49 with ⟨_q3,ul50,tl50,rl50,rows⟩ | ⟨q12,_ul50,_tl50,_rl50,_rows⟩
  · rcases rows with h | h
    · obtain ⟨_u8,_t17,_r15,_q10,ps,uh50,th50,rh50⟩ := h
      have head := folded_emission_overflow A V 0 hA.1 hGrowA
      rw [hAP 0 (Nat.zero_lt_succ V)] at head
      have hP0 : P 0=10 := by
        simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hGrowA,hA0,
          carry,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using head
      have current := P196.Research.ThreeTwelveTenSamePredecessorReturn.same_three_twelve_low011_high000_return
        P U W L 49 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi ps pl49
        ul50 tl50 rl50 uh50 th50 rh50
      simp only [Nat.reduceAdd] at current
      have widths := successor_widths V W L hWV hLW current.1
      exact ⟨widths.1,widths.2,current.2⟩
    · have q15 : Q U L 49=15 := h.2.2.2.1
      exact False.elim ((by decide : (15 : Nat)≠10) (q15.symm.trans q4910))
  · exact False.elim ((by decide : (3 : Nat)≠12) (q483.symm.trans q12))

'''
options='''open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''
source='import '+PM+'\nimport '+GM+'\n\nnamespace '+NS+'\n'+options+width+header+proof+'#print axioms '+E+'\nend '+NS+'\n'
audit='import '+M+'\n'+options+header.replace('theorem '+E,'theorem literal_'+E,1)+' :=\n  '+NS+'.'+E+'\n    '+args+'\n\n#print axioms literal_'+E+'\n'
put(M+'.lean',source);put(M+'Audit.lean',audit)
for n in [GM+'.lean',GM+'Audit.lean','SOURCE_ONLY_SCOPE.json','BUILD_SOURCE.py']:
 put('generic/'+n,(G/n).read_bytes())
for n in [PM+'.lean',PM+'Audit.lean','PUBLIC_TYPES.json','PARENT_CONCLUSION_PRESERVATION.json','SOURCE_SCOPE.json']:
 put('parent/'+n,(P/'packet'/n).read_bytes())
put('parent/PUBLICATION_COMPLETE.json',(P/'PUBLICATION_COMPLETE.json').read_bytes())
put('reference/CheckedSource42.lean',(OLD/'supplier/SixHigh100SamePredecessorExclusion.lean').read_bytes())
put('reference/ACTUAL50_CHECKED_PUBLICATION.json',(OLD/'CHECKED_PUBLICATION_COMPLETE.json').read_bytes())
put('reference/ACTUAL50_LEAN_VERIFICATION.json',(OLD/'LEAN_VERIFICATION.json').read_bytes())
save('PUBLIC_TYPES.json',{'schema':1,'module':M,'endpoint':NS+'.'+E,'source':fp(source),'audit':fp(audit),'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+E,'theorem literal_'+E,1),'arguments':args.split(),'argument_count':50,'existing_returned_guards':12,'new_returned_guarded_consequence':appendix,'additional_caller_premises':0})
save('PARENT_CONCLUSION_PRESERVATION.json',{'schema':1,'parent_candidate':'d00b80709804ddf1d7ca45959fca5299459dce95','parent_readback':'dbaa37860765e5fecc6c3267c94464fa3086bff5','parent_status':'SOURCE_ONLY_UNCOMPILED','complete_parent_header':ph,'complete_retained_guarded_conclusion':conclusion,'source_occurrences':header.count(conclusion),'audit_occurrences':audit.count(conclusion),'same_A_P_U_V_W_L':True,'all50_arguments':args.split(),'all12_guards':late.split(),'whole_parent_retained':True})
save('APPLICATION_BINDINGS.json',{'schema':1,'generic_public_endpoint':'P196.Research.ThreeTwelveTenSamePredecessorReturn.same_three_twelve_low011_high000_return','generic_argument_count':25,'generic_application':'P U W L 49 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi ps pl49 ul50 tl50 rl50 uh50 th50 rh50','parent_current_rows_projection':'(previous.2 q4215 q4415 u4).2','parent_current_width_projection':'previous.1.1.1.2 q4215 q4415 u4','head_derivation':'Exact checked Source42 head argument derives P0=10 internally from SAME A0=9 and growing A→P.','initial_room':'50<W derived from retained50<=V and W=V+1.','new_room':'The generic result51<W gives51<=V and53<=L; neither is a caller premise.','two_row_exclusion':'U-next2 forces SAME P-next9, then the next growing emission gives U>=9 while zero reflected U gives U<=9; the following T=18 contradicts its zero reflected carry.','terminal_exclusion':'In the U-next4 case, hypothetical terminal W=i+2 makes reflected U high1 equal carry U1, contradicting U0=1 derived from P0=10.','future_assumptions':'All actual50 future premises are retained in the parent application; the new generic transition needs only the stated SAME P/U and U/T/R carry data.','uniform_invariant_claimed':False})
save('SOURCE_SCOPE.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','task':'p196-f86-u26-one-sevenrows49-column50-continuation','owner':'Root468 / bowen','basis_fence':3,'new_execution_authority':None,'generic_dependency':{'path':'generic/'+GM+'.lean','binding':fp((G/(GM+'.lean')).read_bytes()),'status':'SOURCE_ONLY_UNCOMPILED'},'parent_dependency':{'commit':'d00b80709804ddf1d7ca45959fca5299459dce95','readback':'dbaa37860765e5fecc6c3267c94464fa3086bff5','status':'SOURCE_ONLY_UNCOMPILED'},'latest_checked_ancestor':'2217fd6cefb44d4a8bfdce9a6ab2eb4482fcf409','all_prior_column50_seconds':'612.2148865589926','new_native_processes':0,'accepted_supplier_stage_reruns':0,'finite_enumeration_reruns':0,'no_global_or_selected_branch_closure':True,'SAME_A_P_U_preserved':True,'canonical_admission':False,'P196':'UNDECIDED'})
checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
ck('exact_parent_source',fp(parent)['sha256']=='571626f95d477486e37cfe9b250efcea1f31cb712843022a7c28535662e6bce9')
ck('exact_parent_audit',fp(paudit)['sha256']=='01bdde30792ad86a064fdd8ee1e9c52b9b5766c596b0bb1ebfedfc0adc4e53dd')
ck('whole_parent_source_retained',header.count(conclusion)==1)
ck('whole_parent_literal_retained',audit.count(conclusion)==1)
ck('all50_arguments',len(args.split())==50)
ck('all12_guards',len(late.split())==12)
ck('exact25_generic_arguments',len('P U W L 49 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi ps pl49 ul50 tl50 rl50 uh50 th50 rh50'.split())==25)
ck('one_public_actual_endpoint',len(re.findall(r'(?m)^theorem ',source))==1)
ck('one_literal_endpoint',len(re.findall(r'(?m)^theorem ',audit))==1)
ck('no_forbidden_proof_terms',re.search(r'\b(sorry|admit|axiom|native_decide)\b',source) is None)
ck('source_only_no_object',not list(PACKET.glob('*.olean')))
ck('actual_header_parameter_prefix_unchanged',header[:header.index(bd)]==prefix[:prefix.index(bd)].replace('theorem '+PE,'theorem '+E,1))
save('AUTHOR_BOUNDED_DATA.json',{'schema':1,'status':'PASS_STRUCTURE_ONLY_NOT_LEAN','total':len(checks),'passed':len(checks),'failed':0,'checks':checks,'historical_or_native_suites_rerun':0})
put('BUILD_SOURCE.py',Path(__file__).read_bytes())
rows=[{'path':p.relative_to(PACKET).as_posix(),**fp(p.read_bytes())} for p in sorted(PACKET.rglob('*')) if p.is_file()]
(ROOT/'PACKET_MANIFEST.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'files':len(rows),'source':fp(source),'audit':fp(audit),'checks':len(checks),'generic':fp((G/(GM+'.lean')).read_bytes()),'native_processes':0},indent=2))
