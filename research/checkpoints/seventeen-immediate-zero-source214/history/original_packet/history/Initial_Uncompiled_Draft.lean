import OneEightLow111SeventeenMatchedSuccessor

namespace P196.Research.OneEightLow111SeventeenImmediateZero
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.OneEightLow111SeventeenMatchedSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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

private theorem teen_residue (x : Nat) (lower : 10≤x) (upper : x<20) :
    x%10=x-10 := by
  have small : x-10<10 := by omega
  calc
    x%10=(10+(x-10))%10 := by congr 1 <;> omega
    _=(x-10)%10 := by
      simp only [Nat.add_mod,Nat.reduceMod,Nat.zero_add,Nat.mod_mod]
    _=x-10 := Nat.mod_eq_of_lt small

private theorem seven_scalar_rows (a b c t r q : Nat)
    (_ha : a≤1) (_hb : b≤1) (_hc : c≤1)
    (ht : t=(7+1)%10+(7+a)%10)
    (hr : r=(t+1)%10+(t+b)%10)
    (hq : q=r%10+(r+c)%10) :
    t=15+a ∧ r=11+2*a+b ∧ q=2+4*a+2*b+c := by
  have smallA : 7+a<10 := by omega
  have tEquation : t=8+(7+a) := by
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.mod_eq_of_lt smallA] using ht
  have tValue : t=15+a := by omega
  have modTOne := teen_residue (t+1) (by omega) (by omega)
  have modTBack := teen_residue (t+b) (by omega) (by omega)
  rw [modTOne,modTBack] at hr
  have rValue : r=11+2*a+b := by omega
  have modR := teen_residue r (by omega) (by omega)
  have modRBack := teen_residue (r+c) (by omega) (by omega)
  rw [modR,modRBack] at hq
  have qValue : q=2+4*a+2*b+c := by omega
  exact ⟨tValue,rValue,qValue⟩

private theorem small_next_three_high_impossible (u t r a b c : Nat)
    (_hu : u≤10) (_ha : a≤1) (_hb : b≤1) (_hc : c≤1)
    (_highU : (u+a)/10=1)
    (emitT : t=u%10+(u+a)%10)
    (_highT : (t+b)/10=1)
    (emitR : r=(t+1)%10+(t+b)%10)
    (_highR : (r+c)/10=1) : False := by
  have cases : u=9 ∨ u=10 := by omega
  rcases cases with uNine | uTen
  · have aOne : a=1 := by omega
    have tNine : t=9 := by
      simpa only [uNine,aOne,Nat.reduceAdd,Nat.reduceMod] using emitT
    have bOne : b=1 := by omega
    have rZero : r=0 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using emitR
    omega
  · have aSmall : a<10 := by omega
    have tValue : t=a := by
      simpa only [uTen,Nat.add_mod,Nat.reduceMod,Nat.zero_add,
        Nat.mod_eq_of_lt aSmall] using emitT
    omega

private theorem seven_q_bounds (a b c q : Nat)
    (_ha : a≤1) (_hb : b≤1) (_hc : c≤1)
    (_eq : q=2+4*a+2*b+c)
    (_notAll : ¬(a=1 ∧ b=1 ∧ c=1)) : 2≤q ∧ q≤8 := by
  omega

def MatchedZeroSevenPorts (P U : Nat → Nat) (W L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j+1<W ∧
  carry U (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=1 ∧
  a≤1 ∧ b≤1 ∧ c≤1 ∧
  T j=15+a ∧ R j=11+2*a+b ∧ Q j=2+4*a+2*b+c ∧
  2≤Q j ∧ Q j≤8 ∧ U (j+1)≤10 ∧
  ((∃ nextBase, nextBase≤9 ∧ Matched P W (j+1) nextBase ∧ U (j+1)=nextBase) ∨
   (UpperMismatch P W (j+1) ∧ U (j+1)=10)) ∧
  HeadTenPositiveFirstExit P U W j

def SeventeenImmediateZeroPorts (P U : Nat → Nat) (W L k : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := k+1
  U j=7 ∧ T k=14 ∧ R k=9 ∧ Q k=9 ∧
  carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
  carry U (L-j)=0 ∧ carry T (L-j)=1 ∧ carry R (L-j)=1 ∧
  MatchedZeroSevenPorts P U W L j

theorem same_matched_zero_seven_successor_ports
    (P U : Nat → Nat) (W L j : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hj : j<W) (matched : Matched P W j 0) (uSeven : U j=7)
    (ul : carry U j=1)
    (tl : carry (nextColumns U L) j=1)
    (rl : carry (nextColumns (nextColumns U L) L) j=0) :
    MatchedZeroSevenPorts P U W L j := by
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
  change carry T j=1 at tl
  change carry R j=0 at rl
  have pValue := matched.1
  have pBit := row_bit P W (W-j) hP (Nat.sub_le _ _)
  have nonhead : P j≠10 := by omega
  have room : j+1<W := room_after_nonhead P W j hP hj hP0 nonhead
  have atJ : j<L := by omega
  have atNext : j+1<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have emitT := row_ng U L j hU atJ hcU
  change T j=(U j+carry U j)%10+(U j+a)%10 at emitT
  have emitR := row_ng T L j hT atJ hcT
  change R j=(T j+carry T j)%10+(T j+b)%10 at emitR
  have emitQ := row_ng R L j hR atJ hcR
  change Q j=(R j+carry R j)%10+(R j+c)%10 at emitQ
  rw [uSeven,ul] at emitT
  rw [tl] at emitR
  rw [rl,Nat.add_zero] at emitQ
  obtain ⟨tValue,rValue,qValue⟩ :=
    seven_scalar_rows a b c (T j) (R j) (Q j) aBit bBit cBit emitT emitR emitQ
  have nextLowU : carry U (j+1)=0 := by
    simpa only [uSeven,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
  have nextLowT : carry T (j+1)=1 := by
    have transition := row_low T j
    rw [tl] at transition
    omega
  have nextLowR : carry R (j+1)=1 := by
    have transition := row_low R j
    rw [rl,Nat.add_zero] at transition
    omega
  have phase := P196.Research.ActualAncestorPhaseClosure.same_matched_ancestor_phase_step
    P U W j 0 hP room hGrowP hPU (by decide) matched
  have nextAlternatives :
      (∃ nextBase, nextBase≤9 ∧ Matched P W (j+1) nextBase ∧ U (j+1)=nextBase) ∨
      (UpperMismatch P W (j+1) ∧ U (j+1)=10) := by
    rcases phase.2 with ⟨nextBase,bound,nextMatched,emission⟩ |
      ⟨_nextLower,impossible⟩ | ⟨nextUpper,emission⟩
    · exact Or.inl ⟨nextBase,bound,nextMatched,by
        simpa only [Nat.zero_add] using emission⟩
    · omega
    · exact Or.inr ⟨nextUpper,by simpa only [Nat.zero_add] using emission⟩
  have nextBound : U (j+1)≤10 := by
    rcases nextAlternatives with ⟨nextBase,bound,_nextMatched,emission⟩ |
      ⟨_nextUpper,emission⟩
    · omega
    · omega
  have aAfter := row_bit U L (L-((j+1)+1)) hU (Nat.sub_le _ _)
  have bAfter := row_bit T L (L-((j+1)+1)) hT (Nat.sub_le _ _)
  have cAfter := row_bit R L (L-((j+1)+1)) hR (Nat.sub_le _ _)
  have highU := row_high U L (j+1) hU atNext
  change a=(U (j+1)+carry U (L-((j+1)+1)))/10 at highU
  have highT := row_high T L (j+1) hT atNext
  change b=(T (j+1)+carry T (L-((j+1)+1)))/10 at highT
  have highR := row_high R L (j+1) hR atNext
  change c=(R (j+1)+carry R (L-((j+1)+1)))/10 at highR
  have emitTNext := row_ng U L (j+1) hU atNext hcU
  change T (j+1)=(U (j+1)+carry U (j+1))%10+
    (U (j+1)+carry U (L-((j+1)+1)))%10 at emitTNext
  rw [nextLowU,Nat.add_zero] at emitTNext
  have emitRNext := row_ng T L (j+1) hT atNext hcT
  change R (j+1)=(T (j+1)+carry T (j+1))%10+
    (T (j+1)+carry T (L-((j+1)+1)))%10 at emitRNext
  rw [nextLowT] at emitRNext
  have notAll : ¬(a=1 ∧ b=1 ∧ c=1) := by
    intro all
    obtain ⟨aOne,bOne,cOne⟩ := all
    exact small_next_three_high_impossible
      (U (j+1)) (T (j+1)) (R (j+1))
      (carry U (L-((j+1)+1))) (carry T (L-((j+1)+1))) (carry R (L-((j+1)+1)))
      nextBound aAfter bAfter cAfter
      (Eq.trans (Eq.symm highU) aOne) emitTNext
      (Eq.trans (Eq.symm highT) bOne) emitRNext
      (Eq.trans (Eq.symm highR) cOne)
  obtain ⟨qLower,qUpper⟩ := seven_q_bounds a b c (Q j) aBit bBit cBit qValue notAll
  have returned :=
    P196.Research.HeadTenTransientPositiveReturn.same_head_ten_transient_finite_positive_exit
      P U W j hP hGrowP hPU hP0 hj (Or.inr (Or.inl matched))
  exact ⟨room,nextLowU,nextLowT,nextLowR,aBit,bBit,cBit,tValue,rValue,qValue,
    qLower,qUpper,nextBound,nextAlternatives,returned⟩

theorem same_seventeen_immediate_zero_ports
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hk : k<W) (entry : SeventeenZeroEntry P U W L k) :
    SeventeenZeroSuccessor P U W L k ∧
    (Matched P W (k+1) 0 → SeventeenImmediateZeroPorts P U W L k) := by
  have parent := same_seventeen_filtered_successor
    P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry
  refine ⟨parent,?_⟩
  intro matchedZero
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := k+1
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change Matched P W j 0 at matchedZero
  obtain ⟨_matched,u17,ul,tl,rl,rHigh,_notAll⟩ := entry
  change carry T k=0 at tl
  change carry R k=0 at rl
  change carry R (L-k)=1 at rHigh
  have atJ : j<W := parent.1
  have atJL : j<L := by omega
  have atK : k<L := by omega
  have uSeven : U j=7 := by
    rcases parent.2.2 with ⟨nextBase,_bound,nextMatched,emission⟩ |
      ⟨_tk,_rk,_qk,lower,_six,_returned⟩
    · have zeroValue := matchedZero.1
      have otherValue := nextMatched.1
      have baseZero : nextBase=0 := by omega
      change U j=7+nextBase at emission
      simpa only [baseZero,Nat.add_zero] using emission
    · have zeroValue := matchedZero.1
      have lowerValue := lower.1
      have lowerBack := lower.2.2
      omega
  have uLow : carry U j=1 := by
    simpa only [j,u17,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U k
  have aBit := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have highU := row_high U L j hU atJL
  have uBack : carry U (L-j)=0 := by
    have small : 7+carry U (L-(j+1))<10 := by omega
    simpa only [uSeven,Nat.div_eq_of_lt small] using highU
  have emitTk := row_ng U L k hU atK hcU
  change T k=(U k+carry U k)%10+(U k+carry U (L-j))%10 at emitTk
  have tCurrent : T k=14 := by
    simpa only [u17,ul,uBack,Nat.reduceAdd,Nat.reduceMod] using emitTk
  have tLow : carry T j=1 := by
    simpa only [j,tCurrent,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T k
  have emitT := row_ng U L j hU atJL hcU
  change T j=(U j+carry U j)%10+(U j+carry U (L-(j+1)))%10 at emitT
  have tValue : T j=15+carry U (L-(j+1)) := by
    have small : 7+carry U (L-(j+1))<10 := by omega
    have equation : T j=8+(7+carry U (L-(j+1))) := by
      simpa only [uSeven,uLow,Nat.reduceAdd,Nat.reduceMod,Nat.mod_eq_of_lt small] using emitT
    omega
  have bBit := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have highT := row_high T L j hT atJL
  have tBack : carry T (L-j)=1 := by omega
  have emitRk := row_ng T L k hT atK hcT
  change R k=(T k+carry T k)%10+(T k+carry T (L-j))%10 at emitRk
  have rCurrent : R k=9 := by
    simpa only [tCurrent,tl,tBack,Nat.reduceAdd,Nat.reduceMod] using emitRk
  have rLow : carry R j=0 := by
    simpa only [j,rCurrent,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R k
  have cBit := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have highR := row_high R L k hR atK
  change carry R (L-k)=(R k+carry R (L-j))/10 at highR
  have rBack : carry R (L-j)=1 := by omega
  have emitQk := row_ng R L k hR atK hcR
  change Q k=(R k+carry R k)%10+(R k+carry R (L-j))%10 at emitQk
  have qCurrent : Q k=9 := by
    simpa only [rCurrent,rl,rBack,Nat.reduceAdd,Nat.reduceMod] using emitQk
  have future := same_matched_zero_seven_successor_ports
    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
    atJ matchedZero uSeven uLow tLow rLow
  exact ⟨uSeven,tCurrent,rCurrent,qCurrent,uLow,tLow,rLow,uBack,tBack,rBack,future⟩

#check same_matched_zero_seven_successor_ports
#print axioms same_matched_zero_seven_successor_ports
#check same_seventeen_immediate_zero_ports
#print axioms same_seventeen_immediate_zero_ports
end P196.Research.OneEightLow111SeventeenImmediateZero
