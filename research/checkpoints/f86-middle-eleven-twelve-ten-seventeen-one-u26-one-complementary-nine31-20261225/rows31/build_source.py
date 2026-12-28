from pathlib import Path
import json,re,ast,hashlib
P=Path(__file__).resolve().parent;module='SeventeenOneU26OneComplementaryRows31';name='same_u26_one_complementary_rows31'
parent=Path('/workspace/scratch/audit-seventeen-one-u26-one-twelve-nine-entry30-0001')
s0=(parent/'SeventeenOneU26OneTwelveNineEntry30.lean').read_text()
start=s0.index('theorem same_u26_one_twelve_nine_enters_complementary30');head=s0[start:s0.index(' :\n',start)+2].replace('same_u26_one_twelve_nine_enters_complementary30',name)
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-fiftytwo-pairs-0001/SeventeenOneU26OneFiftyTwoPairs2829.lean').read_text()
call=re.search(r'same_u26_one_nine27_pairs28_29 (A P U[^\n]+)',old).group(1)
generic=Path('/workspace/scratch/audit-complementary-nine-seven-step-0001/ComplementaryNineSevenStep.lean').read_text()
helpers=generic[generic.index('private theorem row_bit'):generic.index('private theorem incoming_a_base')]
rows=[(4,9,9,9,0,1,0),(4,10,0,1,1,0,0),(4,10,0,2,1,0,1),(4,10,1,4,1,1,1),(5,11,2,5,0,0,0),(5,11,2,6,0,0,1),(5,11,3,7,0,1,0),(5,12,4,9,1,0,0),(5,12,4,10,1,0,1),(5,12,5,11,1,1,0),(6,13,6,13,0,0,0),(6,13,6,14,0,0,1),(6,13,7,15,0,1,0),(6,13,7,16,0,1,1),(6,14,8,18,1,0,1),(6,14,9,9,1,1,0),(9,9,9,9,0,1,0)]
lst='[\n'+',\n'.join('  ('+','.join(map(str,x))+')' for x in rows)+'\n]'
prefix='''import SeventeenOneU26OneTwelveNineEntry30
import ComplementaryFutureNineStep
import UniformNinePhaseTransitions

namespace P196.Research.SeventeenOneU26OneComplementaryRows31
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneFiftyTwoPairs2829
open P196.Research.SeventeenOneU26OneTwelveNineEntry30
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneU26OneNine27FutureFrame28
open P196.Research.ComplementaryFutureNineStep
open P196.Research.UniformNinePhaseTransitions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+'def ComplementaryRows17 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := '+lst+'\n\n'
scalars='''private theorem finite_rows : ∀ (u : Fin 19) (a b c : Fin 2),
    let t := (u.val+1)%10+(u.val+a.val)%10
    let r := t%10+(t+b.val)%10
    let q := (r+1)%10+(r+c.val)%10
    (u.val+a.val)/10=0 → (t+b.val)/10=1 → (r+c.val)/10=0 →
    q≠3 → q≠8 → q≠12 → q≠17 →
    (u.val,t,r,q,a.val,b.val,c.val) ∈ ComplementaryRows17 := by decide

private theorem scalar_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=0) (etb : (t+b)/10=1) (erb : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10)
    (q3 : q≠3) (q8 : q≠8) (q12 : q≠12) (q17 : q≠17) :
    (u,t,r,q,a,b,c) ∈ ComplementaryRows17 := by
  subst t r q
  exact finite_rows ⟨u,Nat.lt_succ_of_le hu⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ eu etb erb q3 q8 q12 q17

private theorem selected_q (t0 r0 q0 a0 b0 c0 t r q a b c : Nat)
    (h : ((12,t0,r0,q0,a0,b0,c0),(9,t,r,q,a,b,c)) ∈ AllowedPairs52) : q0=9 ∧ q=9 := by
  simp [AllowedPairs52,Prod.mk.injEq] at h
  omega

private theorem nine_row (t r q a b c : Nat)
    (h : (9,t,r,q,a,b,c) ∈ ComplementaryRows17) : t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=0 := by
  simpa [ComplementaryRows17,Prod.mk.injEq] using h

private theorem sixteen_tail (b y : Nat) (hb : b≤1) (hy : y=(16+b)%10) : 6≤y ∧ y≤7 := by
  have bs : b=0 ∨ b=1 := by omega
  rcases bs with rfl | rfl <;> simp only [Nat.reduceAdd,Nat.reduceMod] at hy <;> omega

private theorem middle_c (y b z : Nat) (hl : 6≤y) (hu : y≤7) (hb : b≤1)
    (hz : z=y%10+(y+b)%10) : 12≤z ∧ z≤15 := by
  rw [Nat.mod_eq_of_lt (show y<10 by omega),Nat.mod_eq_of_lt (show y+b<10 by omega)] at hz
  omega

private theorem middle_div (z : Nat) (hl : 12≤z) (hu : z≤15) : (z+1)/10=1 := by omega

'''
concl='''
    U 28=12 → U 29=9 →
    32≤V ∧ 34≤L ∧ P 30=11 ∧ A 30=7+9*carry A (V-30) ∧ carry A 31=carry A (V-30) ∧
    U 30=9 ∧ T U L 30=9 ∧ R U L 30=9 ∧ Q U L 30=9 ∧
    carry U 31=1 ∧ carry (T U L) 31=0 ∧ carry (R U L) 31=1 ∧
    (U 31,T U L 31,R U L 31,Q U L 31,
      carry U (L-32),carry (T U L) (L-32),carry (R U L) (L-32)) ∈ ComplementaryRows17 ∧
    carry (Q U L) 30=1 ∧ carry (Q U L) (L-30)=carry (Q U L) (L-29) ∧
    nextColumns (Q U L) L 30=(9+carry (Q U L) (L-29))%10 ∧
    carry (nextColumns (Q U L) L) 30=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 30=1-carry (Q U L) (L-29) ∧
    (U 31=9 →
      T U L 31=9 ∧ R U L 31=9 ∧ Q U L 31=9 ∧
      carry U (L-32)=0 ∧ carry (T U L) (L-32)=1 ∧ carry (R U L) (L-32)=0 ∧
      ((P 31=7 ∧ carry P (W-31)=0) ∨ (P 31=16 ∧ carry P (W-31)=1)) ∧
      carry A 32=carry A (V-31) ∧ A 31+7=P 31+9*carry A (V-31) ∧
      carry (Q U L) 31=1 ∧ carry (Q U L) (L-31)=carry (Q U L) (L-29) ∧
      nextColumns (Q U L) L 31=(9+carry (Q U L) (L-29))%10 ∧
      carry (nextColumns (Q U L) L) 31=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 31=1-carry (Q U L) (L-29))'''
proof=''' := by
  intro hu28 hu29
  obtain ⟨hv,hl,p29,a29,al30,p30,a30,al31,u30,t30,r30,q30,ul30,tl30,rl30,uh31,th31,rh31,pl30,ph30,pl31⟩ :=
    same_u26_one_twelve_nine_enters_complementary30 CALL hu28 hu29
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<34) hl
  have h30L : 30<L := Nat.lt_trans (by decide : 30<31) h31L
  have h29L : 29<L := Nat.lt_trans (by decide : 29<31) h31L
  have h28L : 28<L := Nat.lt_trans (by decide : 28<31) h31L
  obtain ⟨_,_,_,_,_,_,_,pairs⟩ := same_u26_one_nine27_fiftytwo_pairs28_29 CALL
  rw [hu28,hu29] at pairs
  obtain ⟨q28,q29⟩ := selected_q _ _ _ _ _ _ _ _ _ _ _ _ pairs
  have hRows27 := same_u26_one_forward27 CALL_NO27
  have q27 : Q U L 27=16 := by
    rcases hRows27.2.2 with h | h | h | h | h | h
    · exact h.2.2.2.2.2.1
    all_goals have he := h.2.2.1; rw [hU27nine] at he; contradiction
  have hRows26 := P196.Research.SeventeenOneNineNineColumn26.same_nine_nine_forward26_seven_rows
    U L hU hT hR hQ hB (Nat.le_trans (by decide : 27≤34) hl) hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26
  have q26 : Q U L 26=9 := by
    rcases hRows26 with h | h | h | h | h | h | h
    · exact h.2.2.2.1
    all_goals have he := h.1; rw [hU26] at he; contradiction
  obtain ⟨ql28,bl28,cl28⟩ := future_low28 (Q U L) L hQ hB
    (Nat.le_trans (by decide : 30≤34) hl) hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 q26 q27
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L+1)
  have hC : Admissible (L+1) C := by
    simpa only [C,B,nextWidth,hcB,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have qb28 := row_bit (Q U L) L (L-28) hQ (Nat.sub_le L 28)
  have eb28 : B 28=(16+carry (Q U L) (L-28))%10 := by
    simpa only [q28,ql28,q27,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using
      row_grow (Q U L) L 27 hQ h28L hcQ
  obtain ⟨b28low,b28high⟩ := sixteen_tail _ _ qb28 eb28
  have ql29 : carry (Q U L) 29=1 := by rw [row_low (Q U L) 28,q28,ql28]
  have bl29 : carry B 29=0 := by
    rw [row_low B 28,bl28,Nat.add_zero]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt b28high (by decide : 7<10))
  have bb29 := row_bit B (L+1) ((L+1)-29) hB (Nat.sub_le _ _)
  have ec28 : C 28=B 28%10+(B 28+carry B ((L+1)-29))%10 := by
    simpa only [bl28,Nat.add_zero] using row_ng B (L+1) 28 hB (Nat.lt.step h28L) hcB
  obtain ⟨c28low,c28high⟩ := middle_c _ _ _ b28low b28high bb29 ec28
  have cl29 : carry C 29=1 := by
    rw [row_low C 28,cl28]
    exact middle_div _ c28low c28high
  have b29 : B 29=(9+carry (Q U L) (L-29))%10 := by
    simpa only [q29,ql29,q28,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using
      row_grow (Q U L) L 28 hQ h29L hcQ
  have qb29 := row_bit (Q U L) L (L-29) hQ (Nat.sub_le L 29)
  have f29 := future_nine_step_with_polarity (Q U L) L 29 (carry (Q U L) (L-29))
    hQ hB h30L hcQ hcB hcC hsmall qb29 q29 ql29 rfl b29 bl29 (fun _ => cl29)
  obtain ⟨ql30,qh30,b30,bl30,cl30⟩ := f29.2.2.2.2 q30
  have f30 := future_nine_step_with_polarity (Q U L) L 30 (carry (Q U L) (L-29))
    hQ hB h31L hcQ hcB hcC hsmall qb29 q30 ql30 qh30 b30 bl30
    (by intro h; simpa only [h,Nat.sub_zero] using cl30)
  have ul31 : carry U 31=1 := by rw [row_low U 30,u30,ul30]
  have tl31 : carry (T U L) 31=0 := by rw [row_low (T U L) 30,t30,tl30]
  have rl31 : carry (R U L) 31=1 := by rw [row_low (R U L) 30,r30,rl30]
  have ub32 := row_bit U L (L-32) hU (Nat.sub_le L 32)
  have tb32 := row_bit (T U L) L (L-32) hT (Nat.sub_le L 32)
  have rb32 := row_bit (R U L) L (L-32) hR (Nat.sub_le L 32)
  have uh : (U 31+carry U (L-32))/10=0 := by
    simpa only [uh31] using (row_high U L 31 hU h31L).symm
  have th : (T U L 31+carry (T U L) (L-32))/10=1 := by
    simpa only [th31] using (row_high (T U L) L 31 hT h31L).symm
  have rh : (R U L 31+carry (R U L) (L-32))/10=0 := by
    simpa only [rh31] using (row_high (R U L) L 31 hR h31L).symm
  have et : T U L 31=(U 31+1)%10+(U 31+carry U (L-32))%10 := by
    simpa only [T,ul31] using row_ng U L 31 hU h31L hcU
  have er : R U L 31=T U L 31%10+(T U L 31+carry (T U L) (L-32))%10 := by
    simpa only [R,tl31,Nat.add_zero] using row_ng (T U L) L 31 hT h31L hcT
  have eq : Q U L 31=(R U L 31+1)%10+(R U L 31+carry (R U L) (L-32))%10 := by
    simpa only [Q,rl31] using row_ng (R U L) L 31 hR h31L hcR
  have rows := scalar_rows _ _ _ _ _ _ _ (hU.2.2.1 31 h31L) ub32 tb32 rb32 uh th rh et er eq
    f30.1 f30.2.1 f30.2.2.1 f30.2.2.2.1
  refine ⟨hv,hl,p30,a30,al31,u30,t30,r30,q30,ul31,tl31,rl31,rows,ql30,qh30,b30,bl30,cl30,?_⟩
  intro unine
  have rs := rows
  rw [unine] at rs
  obtain ⟨tn,rn,qn,uhn,thn,rhn⟩ := nine_row _ _ _ _ _ _ rs
  obtain ⟨qlo,qhi,bn,bln,cln⟩ := f30.2.2.2.2 qn
  obtain ⟨ports,matched⟩ := same_eleven_nine_ancestor_port A P U V W 30 7 hA hP hWV
    (Nat.lt_of_lt_of_le (by decide : 31<32) hv) hGrowA hGrowP hAP hPU
    (by decide) a30 al31 p30 unine
  have mat : carry A 32=carry A (V-31) ∧ A 31+7=P 31+9*carry A (V-31) := by
    rcases matched with h | h | h
    · exact h
    · have bad := h.1; contradiction
    · have bad := h.1; contradiction
  exact ⟨tn,rn,qn,uhn,thn,rhn,ports,mat.1,mat.2,qlo,qhi,bn,bln,cln⟩
'''.replace('CALL_NO27',call.rsplit(' ',1)[0]).replace('CALL',call)
s=prefix+scalars+head+concl+proof+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
auditconcl=concl.replace('∈ ComplementaryRows17','∈ '+lst)
a='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+head.replace('theorem '+name,'example',1)+auditconcl+' := by\n  simpa only [ComplementaryRows17] using '+name+' '+call+'\n#print axioms '+name+'\n'
P.joinpath(module+'.lean').write_text(s);P.joinpath(module+'Audit.lean').write_text(a)
r=(parent/'verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneTwelveNineEntry30'","module = '"+module+"'")
dep={}
for node in ast.parse(r).body:
 if isinstance(node,ast.Assign) and len(node.targets)==1:
  t=node.targets[0]
  if isinstance(t,ast.Name) and t.id=='dependency_objects':dep=ast.literal_eval(node.value)
  if isinstance(t,ast.Subscript) and isinstance(t.value,ast.Name) and t.value.id=='dependency_objects':dep[ast.literal_eval(t.slice)]=ast.literal_eval(node.value)
add=json.loads(Path('/workspace/scratch/root64-uniform-nine-phase-transitions/INPUT_OBJECT_BINDINGS.json').read_text())
for k,v in add.items():
 if isinstance(v,dict):v=v['sha256']
 assert k not in dep or dep[k]==v;dep[k]=v
add={str(parent/'SeventeenOneU26OneTwelveNineEntry30.olean'):'85b66dc053331019428c94f26478a4840e071e15d524f4610acdb2850e8b8845','/workspace/scratch/audit-complementary-future-nine-step-0001/ComplementaryFutureNineStep.olean':'028faa7c6e0e07464fb7a9b8a4159a6a621649e686ae73a86477744099f595f8','/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.olean':'e135c335b65541e869ee1b05a63698fb1f205b65aaae0e44b1336461c1ca62fc'};dep.update(add)
for k,v in dep.items():assert hashlib.sha256(Path(k).read_bytes()).hexdigest()==v
aa=r.index('dependency_objects = ');bb=r.index('for path, expected in dependency_objects.items():');r=r[:aa]+'dependency_objects = '+repr(dep)+'\n'+r[bb:]
aa=r.index("env['LEAN_PATH'] = ");bb=r.index("env['LD_LIBRARY_PATH']",aa)
dirs=list(dict.fromkeys(str(Path(k).parent) for k in dep))
r=r[:aa]+"env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(dirs)+", str(foundation_root), str(runtime/'lean4/lib/lean')])\n"+r[bb:]
P.joinpath('verify_three_stages.py').write_text(r)
P.joinpath('ROOT_GENERIC_API_BINDING.json').write_text(json.dumps({'schema':1,'used_theorem':'P196.Research.UniformNinePhaseTransitions.same_eleven_nine_ancestor_port','standard_run_frame_theorem_used':False,'local_source':str(Path('/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.lean')),'actual_receipt':json.loads(Path('/workspace/scratch/root64-uniform-nine-phase-transitions/LEAN_VERIFICATION.json').read_text()),'root_authorship_preserved':True,'old_stages_rerun':False},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'NEW_COMPONENT_UNCOMPILED','original_fifty_hypotheses_retained':True,'guards':['U28=12','U29=9'],'row31_count':17,'future_state':'Explicit same reflected-q polarity; conditional q=9 preservation is proved by the separate checked component.','same_nine_ancestor_port':'Reuses Root checked general P11 theorem at matched base7; its base8/base6 exceptional alternatives are impossible here.','unconditional_nine_propagation':False,'whole_branch_exclusion':False,'full_consumer_unchanged':True},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'dependencies':len(dep)}))
