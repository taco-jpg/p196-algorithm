import OneEightLow111LowerReturn
import NineSevenNineFutureExclusion

namespace P196.Research.OneEightLow111FifteenSevenExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   The SAME matched-six U15 row cannot continue through Q=7 under the
   retained future hypotheses. The physical bridge uses accepted ancestor
   transfer and head symmetry; no failed FifteenNineRepeatLower import is used.
   NineSevenNineFutureExclusion remains a source-only dependency. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem room_after_nonhead (P : Nat → Nat) (W j : Nat)
    (hP : Admissible W P) (hj : j<W) (hhead : P 0=10) (hne : P j≠10) :
    j+1<W := by
  by_cases room : j+1<W
  · exact room
  · have terminal : W=j+1 := by omega
    have reflection := hP.2.2.2.1 j hj
    have index : W-1-j=0 := by omega
    rw [index,hhead] at reflection
    exact False.elim (hne reflection)

private theorem seven_scalar (u t r a b c : Nat)
    (_uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=0)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10)
    (qSeven : r%10+(r+c)%10=7) :
    u=15 ∧ t=11 ∧ r=3 ∧ a=0 ∧ b=0 ∧ c=1 := by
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
  rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rSumSmall] at qSeven
  omega

def MatchedSixFifteenFrame (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 6 ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0

def FifteenSevenBridge (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i+2<W ∧
    (Matched P W (i+1) 9 ∧ U (i+1)=15 ∧ T (i+1)=11 ∧ R (i+1)=3 ∧
      carry U (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
      carry U (L-(i+2))=0 ∧ carry T (L-(i+2))=0 ∧
      carry R (L-(i+2))=1) ∧
    (Matched P W (i+2) 0 ∧ U (i+2)=9 ∧ T (i+2)=9 ∧ R (i+2)=9 ∧
      Q (i+2)=9 ∧
      carry U (i+2)=1 ∧ carry T (i+2)=1 ∧ carry R (i+2)=0 ∧
      carry U (L-(i+3))=0 ∧ carry T (L-(i+3))=0 ∧
      carry R (L-(i+3))=1)

theorem same_fifteen_seven_returns_nine
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : MatchedSixFifteenFrame P U W L i)
    (qSeven : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=7) :
    FifteenSevenBridge P U W L i := by
  let j := i+1
  let k := j+1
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
  change Q j=7 at qSeven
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
  have eq : R j%10+(R j+c)%10=7 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    rw [qSeven,jlR,Nat.add_zero] at step
    exact step.symm
  obtain ⟨uj,tj,rj,aa,bb,cc⟩ := seven_scalar (U j) (T j) (R j) a b c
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
  have matchedNine : Matched P W j 9 := by
    rcases phase with ⟨base,_bound,next,emission⟩ | ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · have baseNine : base=9 := by omega
      simpa only [baseNine] using next
    · omega
    · omega
  have pBitJ := row_bit P W (W-j) hP (Nat.sub_le _ _)
  have pValueJ := matchedNine.1
  have differentJ : P j≠10 := by omega
  have kInside : k<W := room_after_nonhead P W j hP jInside hP0 differentJ
  have kL : k<L := by omega
  let d := carry U (L-(k+1))
  let e := carry T (L-(k+1))
  let f := carry R (L-(k+1))
  have dBit : d≤1 := row_bit U L (L-(k+1)) hU (Nat.sub_le _ _)
  have eBit : e≤1 := row_bit T L (L-(k+1)) hT (Nat.sub_le _ _)
  have fBit : f≤1 := row_bit R L (L-(k+1)) hR (Nat.sub_le _ _)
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
  have kHighU : (U k+d)/10=0 := by
    have step := row_high U L k hU kL
    change a=(U k+d)/10 at step
    rw [aa] at step
    exact step.symm
  have kHighT : (T k+e)/10=0 := by
    have step := row_high T L k hT kL
    change b=(T k+e)/10 at step
    rw [bb] at step
    exact step.symm
  have kHighR : (R k+f)/10=1 := by
    have step := row_high R L k hR kL
    change c=(R k+f)/10 at step
    rw [cc] at step
    exact step.symm
  have etK : T k=(U k+1)%10+(U k+d)%10 := by
    have step := row_ng U L k hU kL hcU
    change T k=(U k+carry U k)%10+(U k+d)%10 at step
    simpa only [klU] using step
  have erK : R k=(T k+1)%10+(T k+e)%10 := by
    have step := row_ng T L k hT kL hcT
    change R k=(T k+carry T k)%10+(T k+e)%10 at step
    simpa only [klT] using step
  have uSmall : U k≤9 := by omega
  have nextPhase := (same_matched_ancestor_phase_step P U W j 9 hP kInside
    hGrowP hPU (by decide) matchedNine).2
  change (∃ base,base≤9 ∧ Matched P W k base ∧ U k=9+base) ∨
    (LowerMismatch P W k ∧ U k+1=9) ∨
    (UpperMismatch P W k ∧ U k=9+10) at nextPhase
  have normal : Matched P W k 0 ∧ U k=9 := by
    rcases nextPhase with ⟨base,_bound,next,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · have baseZero : base=0 := by omega
      refine ⟨?_,by omega⟩
      simpa only [baseZero] using next
    · have uEight : U k=8 := by omega
      have modD : (8+d)%10=8+d := Nat.mod_eq_of_lt (by omega)
      have tLarge : T k=17+d := by
        rw [uEight] at etK
        simp only [Nat.reduceAdd,Nat.reduceMod,modD] at etK
        omega
      omega
    · omega
  have matchedZero := normal.1
  have uk := normal.2
  have dd : d=0 := by omega
  have tk : T k=9 := by
    simpa only [uk,dd,Nat.reduceAdd,Nat.reduceMod] using etK
  have ee : e=0 := by omega
  have rk : R k=9 := by
    simpa only [tk,ee,Nat.reduceAdd,Nat.reduceMod] using erK
  have ff : f=1 := by omega
  have qk : Q k=9 := by
    have step := row_ng R L k hR kL hcR
    change Q k=(R k+carry R k)%10+(R k+f)%10 at step
    simpa only [rk,klR,ff,Nat.reduceAdd,Nat.reduceMod] using step
  have kIndex : k=i+2 := by omega
  have jAfter : j+1=i+2 := by omega
  have kAfter : k+1=i+3 := by omega
  change i+2<W ∧
    (Matched P W (i+1) 9 ∧ U (i+1)=15 ∧ T (i+1)=11 ∧ R (i+1)=3 ∧
      carry U (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
      carry U (L-(i+2))=0 ∧ carry T (L-(i+2))=0 ∧
      carry R (L-(i+2))=1) ∧
    (Matched P W (i+2) 0 ∧ U (i+2)=9 ∧ T (i+2)=9 ∧ R (i+2)=9 ∧
      Q (i+2)=9 ∧
      carry U (i+2)=1 ∧ carry T (i+2)=1 ∧ carry R (i+2)=0 ∧
      carry U (L-(i+3))=0 ∧ carry T (L-(i+3))=0 ∧
      carry R (L-(i+3))=1)
  refine ⟨by omega,⟨matchedNine,uj,tj,rj,jlU,jlT,jlR,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [a,jAfter] using aa
  · simpa only [b,jAfter] using bb
  · simpa only [c,jAfter] using cc
  · simpa only [kIndex] using matchedZero
  · simpa only [kIndex] using uk
  · simpa only [kIndex] using tk
  · simpa only [kIndex] using rk
  · simpa only [kIndex] using qk
  · simpa only [kIndex] using klU
  · simpa only [kIndex] using klT
  · simpa only [kIndex] using klR
  · simpa only [d,kAfter] using dd
  · simpa only [e,kAfter] using ee
  · simpa only [f,kAfter] using ff

theorem same_fifteen_nine_next_not_seven
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j,j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (entry : MatchedSixFifteenFrame P U W L i)
    (qNine : nextColumns (nextColumns (nextColumns U L) L) L i=9)
    (qLow : carry (nextColumns (nextColumns (nextColumns U L) L) L) i=1)
    (bNextLow : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (i+1)=0) :
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)≠7 := by
  intro qSeven
  have physical := same_fifteen_seven_returns_nine
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qSeven
  obtain ⟨room,_first,_nextMatched,_uNine,_tNine,_rNine,qReturn,_nextPorts⟩ := physical
  exact P196.Research.NineSevenNineFutureExclusion.same_nine_seven_nine_impossible
    (nextColumns (nextColumns (nextColumns U L) L) L) L i hQ hB
    (by omega) hcQ hcB hcC hsmall qNine qLow bNextLow qSeven qReturn

#check same_fifteen_seven_returns_nine
#print axioms same_fifteen_seven_returns_nine
#check same_fifteen_nine_next_not_seven
#print axioms same_fifteen_nine_next_not_seven
end P196.Research.OneEightLow111FifteenSevenExclusion
