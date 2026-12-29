import HeadTenTransientReflectedCarries
import OneEightLow111LowerReturn

namespace P196.Research.OneEightLow111SeventeenMatchedSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111LowerReturn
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

def SeventeenZeroEntry (P U : Nat → Nat) (W L k : Nat) : Prop :=
  Matched P W k 7 ∧ U k=17 ∧
  carry U k=0 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
  ¬(carry U (L-(k+1))=1 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1)

def SeventeenZeroSuccessor (P U : Nat → Nat) (W L k : Nat) : Prop :=
  k+1<W ∧ U (k+1)≤16 ∧
  ((∃ nextBase, nextBase≤9 ∧ Matched P W (k+1) nextBase ∧
      U (k+1)=7+nextBase) ∨
   (nextColumns U L k=14 ∧
    nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    LowerMismatch P W (k+1) ∧ U (k+1)=6 ∧
    LowerHeadTenReturn P U W (k+1)))

theorem same_seventeen_filtered_successor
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
    SeventeenZeroSuccessor P U W L k := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := k+1
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨matched,u17,ul,tl,rl,rHigh,notAll⟩ := entry
  change carry T k=0 at tl
  change carry R k=0 at rl
  change carry R (L-k)=1 at rHigh
  change ¬(carry U (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧
    carry R (L-(k+1))=1) at notAll
  have pValue := matched.1
  have pBack := row_bit P W (W-k) hP (Nat.sub_le _ _)
  have nonhead : P k≠10 := by omega
  have room : k+1<W := room_after_nonhead P W k hP hk hP0 nonhead
  have inside : j<L := by dsimp only [j]; omega
  have atK : k<L := by omega
  have uLow : carry U j=1 := by
    simpa only [j,u17,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U k
  have emitTk := row_ng U L k hU atK hcU
  change T k=(U k+carry U k)%10+
    (U k+carry U (L-(k+1)))%10 at emitTk
  have emitRk := row_ng T L k hT atK hcT
  change R k=(T k+carry T k)%10+
    (T k+carry T (L-(k+1)))%10 at emitRk
  have uAfter := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have tAfter := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have rAfter := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have highU := row_high U L j hU inside
  have highT := row_high T L j hT inside
  have highR := row_high R L j hR inside
  have nextNotSeventeen : U j≠17 := by
    intro bad
    have aOne : carry U (L-(k+1))=1 := by
      change carry U (L-j)=1
      omega
    have currentT : T k=15 := by
      simpa only [u17,ul,aOne,Nat.reduceAdd,Nat.reduceMod] using emitTk
    have tLow : carry T j=1 := by
      simpa only [j,currentT,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T k
    have emitT := row_ng U L j hU inside hcU
    change T j=(U j+carry U j)%10+
      (U j+carry U (L-(j+1)))%10 at emitT
    rw [bad,uLow] at emitT
    have modU : (17+carry U (L-(j+1)))%10=
        17+carry U (L-(j+1))-10 :=
      teen_residue _ (by omega) (by omega)
    rw [modU] at emitT
    have tEquation : T j=8+(17+carry U (L-(j+1))-10) := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using emitT
    have tRange : 15≤T j ∧ T j≤16 := by omega
    have bOne : carry T (L-(k+1))=1 := by
      change carry T (L-j)=1
      omega
    have emitR := row_ng T L j hT inside hcT
    change R j=(T j+carry T j)%10+
      (T j+carry T (L-(j+1)))%10 at emitR
    rw [tLow,teen_residue (T j+1) (by omega) (by omega),
      teen_residue (T j+carry T (L-(j+1))) (by omega) (by omega)] at emitR
    have rRange : 11≤R j ∧ R j≤14 := by omega
    have cOne : carry R (L-(k+1))=1 := by
      change carry R (L-j)=1
      omega
    exact notAll ⟨aOne,bOne,cOne⟩
  have phase := P196.Research.ActualAncestorPhaseClosure.same_matched_ancestor_phase_step
    P U W k 7 hP room hGrowP hPU (by decide) matched
  refine ⟨room,?_⟩
  rcases phase.2 with ⟨nextBase,bound,nextMatched,emission⟩ |
    ⟨nextLower,emission⟩ | ⟨_nextUpper,emission⟩
  · change U j=7+nextBase at emission
    have nextBound : U (k+1)≤16 := by
      change U j≤16
      omega
    exact ⟨nextBound,Or.inl ⟨nextBase,bound,nextMatched,emission⟩⟩
  · change U j+1=7 at emission
    have uSix : U j=6 := by omega
    have nextReflected : carry U (L-(j+1))=1 :=
      P196.Research.HeadTenTransientReflectedCarries.same_head_ten_lower_reflected_one
        P U W L j hP hU hLW hGrowP hPU hP0 room nextLower
    have aZero : carry U (L-(k+1))=0 := by
      change carry U (L-j)=0
      rw [uSix,nextReflected] at highU
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using highU
    have currentT : T k=14 := by
      simpa only [u17,ul,aZero,Nat.reduceAdd,Nat.reduceMod] using emitTk
    have emitT := row_ng U L j hU inside hcU
    change T j=(U j+carry U j)%10+
      (U j+carry U (L-(j+1)))%10 at emitT
    have nextT : T j=14 := by
      simpa only [uSix,uLow,nextReflected,Nat.reduceAdd,Nat.reduceMod] using emitT
    have bOne : carry T (L-(k+1))=1 := by
      change carry T (L-j)=1
      omega
    have currentR : R k=9 := by
      simpa only [currentT,tl,bOne,Nat.reduceAdd,Nat.reduceMod] using emitRk
    have currentRHigh := row_high R L k hR atK
    have cBit := row_bit R L (L-(k+1)) hR (Nat.sub_le _ _)
    have cOne : carry R (L-(k+1))=1 := by omega
    have emitQ := row_ng R L k hR atK hcR
    change Q k=(R k+carry R k)%10+
      (R k+carry R (L-(k+1)))%10 at emitQ
    have currentQ : Q k=9 := by
      simpa only [currentR,rl,cOne,Nat.reduceAdd,Nat.reduceMod] using emitQ
    have returned :=
      P196.Research.OneEightLow111LowerReturn.same_lower_head_ten_finite_matched_return
        P U W j hP hGrowP hPU hP0 room nextLower
    have nextBound : U (k+1)≤16 := by
      change U j≤16
      omega
    exact ⟨nextBound,Or.inr ⟨currentT,currentR,currentQ,nextLower,uSix,returned⟩⟩
  · change U j=7+10 at emission
    exact False.elim (nextNotSeventeen (by omega))

#check same_seventeen_filtered_successor
#print axioms same_seventeen_filtered_successor
end P196.Research.OneEightLow111SeventeenMatchedSuccessor
