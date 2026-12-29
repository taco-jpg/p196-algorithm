import HeadTenTransientReflectedCarries
import OneEightLow111FifteenNineRepeatLower

namespace P196.Research.OneEightLow111FifteenThirteenMatchedAdvance
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111FifteenNineRepeatLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Exact original18 inlet. Next Q13 advances through the SAME matched9
   endpoint, then a SAME matched base7..9 endpoint. Every stated row,
   carry and emission is retained. This is not an exclusion or reentry. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i≤N) : carry X i≤1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) :
    carry X (N-i)=(X i+carry X (N-(i+1)))/10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i+1)=(X i+carry X i)/10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) (hc : carry X N=0) :
    nextColumns X N i=(X i+carry X i)%10+(X i+carry X (N-(i+1)))%10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem room_after_nonhead (P : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hi : i<W) (head : P 0=10) (different : P i≠10) :
    i+1<W := by
  by_cases room : i+1<W
  · exact room
  · have reflection := hP.2.2.2.1 i hi
    have index : W-1-i=0 := by omega
    rw [index,head] at reflection
    exact False.elim (different reflection)

private theorem thirteen_scalar (u t r a b c : Nat)
    (_uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=0)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10)
    (qThirteen : r%10+(r+c)%10=13) :
    u=15 ∧ t=12 ∧ r=6 ∧ a=1 ∧ b=1 ∧ c=1 := by
  have uLower : 9≤u := by omega
  have tLower : 9≤t := by omega
  have notNine : u≠9 := by
    intro nine
    have aOne : a=1 := by omega
    have tZero : t=0 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using tEmission
    omega
  have uAtLeastTen : 10≤u := by omega
  have uLowDiv : (u+1)/10=1 := by omega
  have leftU := Nat.mod_add_div (u+1) 10
  have rightU := Nat.mod_add_div (u+a) 10
  rw [uLowDiv] at leftU
  rw [uHigh] at rightU
  have tBalance : t+20=2*u+1+a := by omega
  have tBound : t≤18 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  have rSmall : r<10 := by omega
  have rSumSmall : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rSumSmall] at qThirteen
  omega

private theorem high_triple_scalar (u t r a b c : Nat)
    (uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=1)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10) :
    16≤u := by
  have uLower : 9≤u := by omega
  have tLower : 9≤t := by omega
  have rLower : 9≤r := by omega
  have notNine : u≠9 := by
    intro nine
    have aOne : a=1 := by omega
    have tZero : t=0 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using tEmission
    omega
  have uAtLeastTen : 10≤u := by omega
  have uLowDiv : (u+1)/10=1 := by omega
  have leftU := Nat.mod_add_div (u+1) 10
  have rightU := Nat.mod_add_div (u+a) 10
  rw [uLowDiv] at leftU
  rw [uHigh] at rightU
  have tBalance : t+20=2*u+1+a := by omega
  have tBound : t≤18 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  omega

def FifteenThirteenMatchedAdvance (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  (i+1<W ∧ Matched P W (i+1) 9 ∧
    U (i+1)=15 ∧ T (i+1)=12 ∧ R (i+1)=6 ∧ Q (i+1)=13 ∧
    carry U (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
    carry U (L-(i+2))=1 ∧ carry T (L-(i+2))=1 ∧ carry R (L-(i+2))=1) ∧
  (i+2<W ∧ ∃ base, 7≤base ∧ base≤9 ∧ Matched P W (i+2) base ∧
    U (i+2)=9+base) ∧
  carry U (i+2)=1 ∧ carry T (i+2)=1 ∧ carry R (i+2)=0 ∧
  T (i+2)=(U (i+2)+1)%10+(U (i+2)+carry U (L-(i+3)))%10 ∧
  R (i+2)=(T (i+2)+1)%10+(T (i+2)+carry T (L-(i+3)))%10 ∧
  Q (i+2)=R (i+2)%10+(R (i+2)+carry R (L-(i+3)))%10

theorem same_fifteen_nine_next_thirteen_matched_advance
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineEntry P U W L i)
    (qThirteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=13) :
    FifteenThirteenMatchedAdvance P U W L i := by
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change Q j=13 at qThirteen
  change i<W ∧ Matched P W i 6 ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0 at entry
  obtain ⟨inside,matched,u15,t11,r4,ul,tl,rl,uh,th,rh⟩ := entry
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have jlU : carry U j=1 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [u15,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [t11,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlR : carry R j=0 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [r4,rl,Nat.reduceAdd,Nat.reduceDiv] using step
  have uHigh : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    change carry U (L-(i+1))=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have tHigh : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    change carry T (L-(i+1))=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=0 := by
    have step := row_high R L j hR jL
    change carry R (L-(i+1))=(R j+c)/10 at step
    rw [rh] at step
    exact step.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [jlU] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [jlT] using step
  have eq : R j%10+(R j+c)%10=13 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    rw [qThirteen,jlR,Nat.add_zero] at step
    exact step.symm
  obtain ⟨uj,tj,rj,aa,bb,cc⟩ := thirteen_scalar (U j) (T j) (R j) a b c
    (hU.2.2.1 j jL)
    (row_bit U L (L-(j+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(j+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(j+1)) hR (Nat.sub_le _ _))
    uHigh tHigh rHigh et er eq
  have phase := (same_matched_ancestor_phase_step P U W i 6 hP jInside
    hGrowP hPU (by decide) matched).2
  change (∃ base,base≤9 ∧ Matched P W j base ∧ U j=6+base) ∨
    (LowerMismatch P W j ∧ U j+1=6) ∨
    (UpperMismatch P W j ∧ U j=6+10) at phase
  have atNine : Matched P W j 9 := by
    rcases phase with ⟨base,_bounded,atMatched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · have baseNine : base=9 := by omega
      simpa only [baseNine] using atMatched
    · omega
    · omega
  change carry U (L-(j+1))=1 at aa
  change carry T (L-(j+1))=1 at bb
  change carry R (L-(j+1))=1 at cc
  let k := j+1
  have differentJ : P j≠10 := by
    have value := atNine.1
    have bit := row_bit P W (W-j) hP (Nat.sub_le _ _)
    omega
  have kInside : k<W := room_after_nonhead P W j hP jInside hP0 differentJ
  have kL : k<L := by omega
  have klU : carry U k=1 := by
    have step := row_low U j
    change carry U k=(U j+carry U j)/10 at step
    simpa only [uj,jlU,Nat.reduceAdd,Nat.reduceDiv] using step
  have klT : carry T k=1 := by
    have step := row_low T j
    change carry T k=(T j+carry T j)/10 at step
    simpa only [tj,jlT,Nat.reduceAdd,Nat.reduceDiv] using step
  have klR : carry R k=0 := by
    have step := row_low R j
    change carry R k=(R j+carry R j)/10 at step
    simpa only [rj,jlR,Nat.reduceAdd,Nat.reduceDiv] using step
  let ka := carry U (L-(k+1))
  let kb := carry T (L-(k+1))
  let kc := carry R (L-(k+1))
  have khU : (U k+ka)/10=1 := by
    have step := row_high U L k hU kL
    change carry U (L-(j+1))=(U k+ka)/10 at step
    rw [aa] at step
    exact step.symm
  have khT : (T k+kb)/10=1 := by
    have step := row_high T L k hT kL
    change carry T (L-(j+1))=(T k+kb)/10 at step
    rw [bb] at step
    exact step.symm
  have khR : (R k+kc)/10=1 := by
    have step := row_high R L k hR kL
    change carry R (L-(j+1))=(R k+kc)/10 at step
    rw [cc] at step
    exact step.symm
  have ket : T k=(U k+1)%10+(U k+ka)%10 := by
    have step := row_ng U L k hU kL hcU
    change T k=(U k+carry U k)%10+(U k+ka)%10 at step
    simpa only [klU] using step
  have ker : R k=(T k+1)%10+(T k+kb)%10 := by
    have step := row_ng T L k hT kL hcT
    change R k=(T k+carry T k)%10+(T k+kb)%10 at step
    simpa only [klT] using step
  have keq : Q k=R k%10+(R k+kc)%10 := by
    have step := row_ng R L k hR kL hcR
    change Q k=(R k+carry R k)%10+(R k+kc)%10 at step
    simpa only [klR,Nat.add_zero] using step
  have kLower : 16≤U k := high_triple_scalar (U k) (T k) (R k) ka kb kc
    (hU.2.2.1 k kL)
    (row_bit U L (L-(k+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(k+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(k+1)) hR (Nat.sub_le _ _))
    khU khT khR ket ker
  have phaseK := (same_matched_ancestor_phase_step P U W j 9 hP kInside
    hGrowP hPU (by decide) atNine).2
  change (∃ base,base≤9 ∧ Matched P W k base ∧ U k=9+base) ∨
    (LowerMismatch P W k ∧ U k+1=9) ∨
    (UpperMismatch P W k ∧ U k=9+10) at phaseK
  have kMatched : ∃ base,7≤base ∧ base≤9 ∧ Matched P W k base ∧ U k=9+base := by
    rcases phaseK with ⟨base,bounded,atMatched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · exact ⟨base,by omega,bounded,atMatched,emission⟩
    · omega
    · have bounded := hU.2.2.1 k kL
      omega
  have result :
      (j<W ∧ Matched P W j 9 ∧ U j=15 ∧ T j=12 ∧ R j=6 ∧ Q j=13 ∧
        carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
        carry U (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1) ∧
      (k<W ∧ ∃ base,7≤base ∧ base≤9 ∧ Matched P W k base ∧ U k=9+base) ∧
      carry U k=1 ∧ carry T k=1 ∧ carry R k=0 ∧
      T k=(U k+1)%10+(U k+ka)%10 ∧
      R k=(T k+1)%10+(T k+kb)%10 ∧ Q k=R k%10+(R k+kc)%10 :=
    ⟨⟨jInside,atNine,uj,tj,rj,qThirteen,jlU,jlT,jlR,aa,bb,cc⟩,
      ⟨kInside,kMatched⟩,klU,klT,klR,ket,ker,keq⟩
  simpa only [FifteenThirteenMatchedAdvance,j,k,T,R,Q,ka,kb,kc,
    Nat.add_assoc,Nat.reduceAdd] using result

#check same_fifteen_nine_next_thirteen_matched_advance
#print axioms same_fifteen_nine_next_thirteen_matched_advance

end P196.Research.OneEightLow111FifteenThirteenMatchedAdvance
