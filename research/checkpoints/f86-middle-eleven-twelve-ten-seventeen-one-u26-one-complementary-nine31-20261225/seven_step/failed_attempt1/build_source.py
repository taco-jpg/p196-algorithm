from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent
module='ComplementaryNineSevenStep'
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-twelve28-sixteen29-0001/SeventeenOneU26OneTwelve28SixteenRows29.lean').read_text()
rows=old[old.index('private theorem row_bit'):old.index('private theorem one_one_one_large')]
history=Path('/workspace/scratch/root64-seventeen-one-history24/SeventeenOneHistory24.lean').read_text()
matched=history[history.index('private theorem incoming_a_base'):history.index('private theorem same_matched_A23')]
prefix='''import P196.Foundations.LychrelDigitSums

namespace P196.Research.ComplementaryNineSevenStep
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''+rows+matched
scalar='''private theorem complementary_large_nine (u t r a b c : Nat)
    (hl : 7≤u) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hu : (u+a)/10=0) (ht : (t+b)/10=1) (hr : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10) :
    u=9 ∧ t=9 ∧ r=9 ∧ a=0 ∧ b=1 ∧ c=0 := by
  have hU : u=7 ∨ u=8 ∨ u=9 := by omega
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  have hC : c=0 ∨ c=1 := by omega
  rcases hU with hU | hU | hU <;> rcases hA with hA | hA <;>
    rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst u a b c <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega

private theorem seven_growing_port (p x b : Nat)
    (hp : p≤18) (hx : x≤1) (hb : b≤1)
    (he : x=(p+b)/10) (hu : p%10+x=2) : p=2 ∨ p=11 := by
  omega

'''
header='''theorem complementary_nine_seven_step
    (A P U : Nat → Nat) (V W L i : Nat)
    (hVW : W=V+1) (hWL : L=W+1)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hi : i<V) (hAg : carry A V=1) (hPg : carry P W=1)
    (hU0 : carry U L=0) (hT0 : carry (nextColumns U L) L=0)
    (hR0 : carry (nextColumns (nextColumns U L) L) L=0)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hA0 : A 0=9) (hAi : A i=4+9*carry A (V-i))
    (hAl : carry A (i+1)=carry A (V-i)) (hPi : P i=7)
    (hUi : U i=9) (hTi : nextColumns U L i=9)
    (hRi : nextColumns (nextColumns U L) L i=9)
    (hUl : carry U i=1) (hTl : carry (nextColumns U L) i=0)
    (hRl : carry (nextColumns (nextColumns U L) L) i=1)
    (hUh : carry U (L-(i+1))=0)
    (hTh : carry (nextColumns U L) (L-(i+1))=1)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+2<V ∧ P (i+1)=11 ∧
    A (i+1)=7+9*carry A (V-(i+1)) ∧
    carry A (i+2)=carry A (V-(i+1)) ∧
    U (i+1)=9 ∧ nextColumns U L (i+1)=9 ∧
    nextColumns (nextColumns U L) L (i+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    carry U (i+1)=1 ∧ carry (nextColumns U L) (i+1)=0 ∧
    carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
    carry U (L-(i+2))=0 ∧ carry (nextColumns U L) (L-(i+2))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 ∧
    carry P (i+1)=0 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1'''
proof=''' := by
  let T := nextColumns U L
  let R := nextColumns T L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change T i=9 at hTi
  change R i=9 at hRi
  change carry T i=0 at hTl
  change carry R i=1 at hRl
  change carry T (L-(i+1))=1 at hTh
  change carry R (L-(i+1))=0 at hRh
  have ab := row_bit A V (V-i) hA (Nat.sub_le V i)
  have hiA : i+1<V := by
    by_contra h
    have hv : V=i+1 := by omega
    have hs := hA.2.2.2.1 i hi
    have hz : V-1-i=0 := by omega
    rw [hz,hA0,hAi] at hs
    omega
  have plb := row_bit P W i hP (by omega)
  have pl : carry P (i+1)=0 := by
    rw [row_low P i,hPi]
    exact Nat.div_eq_of_lt (by omega)
  have pb := row_bit P W (W-(i+1)) hP (Nat.sub_le W (i+1))
  have ep : U (i+1)=P (i+1)%10+7+carry P (W-(i+1)) := by
    have he := row_grow P W i hP (by omega) hPg
    rw [hPU (i+1) (by omega),hPi,pl,Nat.add_zero] at he
    rw [Nat.mod_eq_of_lt (show 7+carry P (W-(i+1))<10 by omega)] at he
    omega
  have ul : carry U (i+1)=1 := by rw [row_low U i,hUi,hUl]
  have tl : carry T (i+1)=0 := by rw [row_low T i,hTi,hTl]
  have rl : carry R (i+1)=1 := by rw [row_low R i,hRi,hRl]
  have ub := row_bit U L (L-(i+2)) hU (Nat.sub_le L (i+2))
  have tb := row_bit T L (L-(i+2)) hT (Nat.sub_le L (i+2))
  have rb := row_bit R L (L-(i+2)) hR (Nat.sub_le L (i+2))
  have uh := row_high U L (i+1) hU (by omega)
  have th := row_high T L (i+1) hT (by omega)
  have rh := row_high R L (i+1) hR (by omega)
  have et : T (i+1)=(U (i+1)+1)%10+(U (i+1)+carry U (L-(i+2)))%10 := by
    simpa only [ul,Nat.add_assoc] using row_ng U L (i+1) hU (by omega) hU0
  have er : R (i+1)=T (i+1)%10+(T (i+1)+carry T (L-(i+2)))%10 := by
    simpa only [tl,Nat.add_zero,Nat.add_assoc] using row_ng T L (i+1) hT (by omega) hT0
  simp only [Nat.add_assoc,hUh] at uh
  simp only [Nat.add_assoc,hTh] at th
  simp only [Nat.add_assoc,hRh] at rh
  obtain ⟨un,tn,rn,uhn,thn,rhn⟩ := complementary_large_nine
    (U (i+1)) (T (i+1)) (R (i+1))
    (carry U (L-(i+2))) (carry T (L-(i+2))) (carry R (L-(i+2)))
    (by omega) ub tb rb uh.symm th.symm rh.symm et er
  have pbn := row_bit P W (W-(i+2)) hP (Nat.sub_le W (i+2))
  have ph : carry P (W-(i+1))=(P (i+1)+carry P (W-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high P W (i+1) hP (by omega)
  have pc := seven_growing_port (P (i+1)) (carry P (W-(i+1)))
    (carry P (W-(i+2))) (hP.2.2.1 (i+1) (by omega)) pb pbn ph (by omega)
  have ag := growth_identity A V (i+1) hA hAg (by omega) hiA
  simp only [Nat.add_sub_cancel] at ag
  rw [hAP (i+1) (by omega),hAi] at ag
  have pn : P (i+1)=11 := by omega
  have ah := matched_e_step A V (i+1) 4 7 hA (by omega) hiA hAg
    (by decide) (by decide) (by simpa only [Nat.add_sub_cancel] using hAi)
    (by simpa only [Nat.add_sub_cancel] using hAl)
    (by rw [hAP (i+1) (by omega),pn])
  obtain ⟨an,aln⟩ := ah
  have abn := row_bit A V (V-(i+1)) hA (Nat.sub_le V (i+1))
  have hiAA : i+2<V := by
    by_contra h
    have hs := hA.2.2.2.1 (i+1) hiA
    have hz : V-1-(i+1)=0 := by omega
    rw [hz,hA0,an] at hs
    omega
  have qn : nextColumns R L (i+1)=9 := by
    simpa only [rl,rn,Nat.add_assoc,rhn] using row_ng R L (i+1) hR (by omega) hR0
  have phn : carry P (W-(i+1))=1 := by rw [pn] at ep; omega
  have pln : carry P (i+2)=1 := by
    simpa only [Nat.add_assoc,pn,pl] using row_low P (i+1)
  exact ⟨hiAA,pn,an,by simpa only [Nat.add_assoc] using aln,
    un,tn,rn,qn,ul,tl,rl,uhn,thn,rhn,pl,phn,pln⟩
'''
# Use core case splits, preserving the full exact statement.
proof=proof.replace('''    by_contra h
    have hv : V=i+1 := by omega''','''    by_cases h : i+1<V
    · exact h
    have hv : V=i+1 := by omega''').replace('''    by_contra h
    have hs := hA.2.2.2.1 (i+1) hiA''','''    by_cases h : i+2<V
    · exact h
    have hs := hA.2.2.2.1 (i+1) hiA''')
name='complementary_nine_seven_step'
s=prefix+scalar+header+proof+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
args='A P U V W L i hVW hWL hA hP hU hT hR hi hAg hPg hU0 hT0 hR0 hAP hPU hA0 hAi hAl hPi hUi hTi hRi hUl hTl hRl hUh hTh hRh'
a='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+header.replace('theorem '+name,'example',1)+' := by\n  exact '+name+' '+args+'\n#print axioms '+name+'\n'
P.joinpath(module+'.lean').write_text(s);P.joinpath(module+'Audit.lean').write_text(a)
r=Path('/workspace/scratch/audit-growing-nine-reflected-obstruction-0001/verify_three_stages.py').read_text().replace('GrowingNineReflectedObstruction',module);P.joinpath('verify_three_stages.py').write_text(r)
def fp(t):return {'bytes':len(t.encode()),'sha256':hashlib.sha256(t.encode()).hexdigest()}
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'NEW_COMPONENT_UNCOMPILED','scope':'Index-independent complementary U/T/R low101 and next reflected010 nine frame with SAME growing A/P and P_i=7, matched A base4.','conclusion':'The frame advances once, P_next=11 and matched A next base7; finite width grows to i+2<V.','standard_Root_frame_not_used':True,'whole_branch_exclusion':False,'full_consumer_unchanged':True,'copied_exact_helpers':{'row_helpers':fp(rows),'matched_helpers':fp(matched)}},indent=2)+'\n')
print(json.dumps({'source':fp(s),'audit':fp(a)}))
