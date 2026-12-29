import Lean
import P196.Direct196Overflow.BSixteenThirteenTripleReturn
import P196.Direct196Overflow.BSixteenThirteenEightPlusReturn

/-! SOURCE_ONLY_UNCOMPILED.
The remaining SAME R436 fifth-column correlations, using accepted return utilities. -/
namespace P196.Direct196Nongrowth.Earlier000FourThreeSixFiveFlat
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (nongrowing_prefix)
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn
  (TwoOneThirteenEarlierAt previous_two_one_thirteen_plus)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "accepted780FourThreeSixPorts" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BSixteenThirteenTripleReturn
    `Direct196Overflow.BSixteenThirteenTripleReturn.nongrowing_four_three_ports))

open Lean in
macro "accepted780FourThreeSixMode" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BSixteenThirteenTripleReturn
    `Direct196Overflow.BSixteenThirteenTripleReturn.four_three_nongrowing_mode))

open Lean in
macro "accepted780SFlatThree" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BSixteenThirteenTripleReturn
    `Direct196Overflow.BSixteenThirteenTripleReturn.actual_nongrowing_three))

open Lean in
macro "accepted780SEighteenScalar" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Actual196TwoFourteenOuterOneZeroAncestry
    `Actual196TwoFourteenOuterOneZero.nongrowing_eighteen_source))

open Lean in
macro "accepted780SInverseAt" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BSixteenThirteenEightPlusReturn
    `Direct196Overflow.BSixteenThirteenEightPlusReturn.nongrowing_inverse_at))

def FourThreeSixFiveChoices (out : List Nat) : Prop :=
  out = [4,3,6,18,11] ∨ out = [4,3,6,18,14]

def FourThreeSixFiveIncomingPorts (q : Nat → Nat) (K : Nat) (out : List Nat) : Prop :=
  wordPrefix q 3 = [2,1,13] ∧
  carry q 1 = 0 ∧ carry q (K-1) = 0 ∧
  carry q 2 = 0 ∧ carry q (K-2) = 1 ∧
  carry q 3 = 1 ∧ carry q (K-3) = 0 ∧
  carry q 4 = 0 ∧ carry q (K-4) = 1 ∧ carry q 5 = 1 ∧
  ((out = [4,3,6,18,11] ∧ wordPrefix q 5 = [2,1,13,8,15] ∧
      carry q (K-5) = 1) ∨
   (out = [4,3,6,18,14] ∧ wordPrefix q 5 = [2,1,13,8,17] ∧
      carry q (K-5) = 0))

private theorem four_three_six_eighteen_five_ports
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (hK : 5 ≤ K)
    (hZero : carry q K = 0) (hv : v = 11 ∨ v = 14)
    (hp : wordPrefix (nextColumns q K) 5 = [4,3,6,18,v]) :
    FourThreeSixFiveIncomingPorts q K (wordPrefix (nextColumns q K) 5) := by
  have hp3 : wordPrefix (nextColumns q K) 3 = [4,3,6+2*0] := by
    have h := congrArg (fun xs : List Nat => xs.take 3) hp
    exact h
  obtain ⟨hPrefix3,hl1,hf1,hl2,hf2,hl3,hf3⟩ :=
    accepted780FourThreeSixPorts q K 0 ha (by omega) (by decide) hZero hp3
  have hq0 : q 0 = 2 := congrArg (fun xs : List Nat => xs.getD 0 0) hPrefix3
  have hq1 : q 1 = 1 := congrArg (fun xs : List Nat => xs.getD 1 0) hPrefix3
  have hq2 : q 2 = 13 := congrArg (fun xs : List Nat => xs.getD 2 0) hPrefix3
  have y3 : nextColumns q K 3 = 18 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have y4 : nextColumns q K 4 = v := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hIndex : K-1-3 = K-4 := by omega
  have hReverse : SevenColumn.carry (q 3) (carry q (K-4)) = 0 := by
    have h := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
    rw [hIndex,hf3] at h
    exact h.symm
  have hEmit : 18 = SevenColumn.lowDigit (q 3) 1 +
      SevenColumn.lowDigit (q 3) (carry q (K-4)) := by
    have h := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 hZero
    rw [hIndex,hl3,y3] at h
    exact h
  have hq3Bound := ha.2.2.1 3 (by omega)
  have hBack4Bound := carry_bounded q K ha.2.2.1 (K-4) (Nat.sub_le K 4)
  obtain ⟨q3,far4,low4⟩ :=
    accepted780SEighteenScalar (q 3) 1 0 (carry q (K-4))
      (by omega) (by decide) (by omega) hReverse hEmit
  have hq3 : q 3 = 8 := by simpa using q3
  have hf4 : carry q (K-4) = 1 := by simpa using far4
  have hl4 : carry q 4 = 0 := by
    change SevenColumn.carry (q 3) (carry q 3) = 0
    rw [hl3]
    exact low4
  obtain ⟨q4,far5,low5⟩ :=
    accepted780SInverseAt q K 4 v 0 1 ha (by omega) hZero hl4 hf4 y4
      (by omega) (by omega) (by omega) (by decide)
  have hl5 : carry q 5 = 1 := by simpa using low5
  refine ⟨hPrefix3,hl1,hf1,hl2,hf2,hl3,hf3,hl4,hf4,hl5,?_⟩
  rcases hv with rfl | rfl
  · have hq4 : q 4 = 15 := by simpa using q4
    have hf5 : carry q (K-5) = 1 := by simpa using far5
    have hPrefix5 : wordPrefix q 5 = [2,1,13,8,15] := by
      change [q 0,q 1,q 2,q 3,q 4] = _
      rw [hq0,hq1,hq2,hq3,hq4]
    exact Or.inl ⟨hp,hPrefix5,hf5⟩
  · have hq4 : q 4 = 17 := by simpa using q4
    have hf5 : carry q (K-5) = 0 := by simpa using far5
    have hPrefix5 : wordPrefix q 5 = [2,1,13,8,17] := by
      change [q 0,q 1,q 2,q 3,q 4] = _
      rw [hq0,hq1,hq2,hq3,hq4]
    exact Or.inr ⟨hp,hPrefix5,hf5⟩

/-- Both remaining R436 rows retain their paired S prefix and all first-five carry ports. -/
theorem nongrowing_four_three_six_five_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 5 ≤ K)
    (hZero : carry q K = 0)
    (hp : FourThreeSixFiveChoices (wordPrefix (nextColumns q K) 5)) :
    FourThreeSixFiveIncomingPorts q K (wordPrefix (nextColumns q K) 5) := by
  rcases hp with h11 | h14
  · exact four_three_six_eighteen_five_ports q K 11 ha hK hZero (Or.inl rfl) h11
  · exact four_three_six_eighteen_five_ports q K 14 ha hK hZero (Or.inr rfl) h14

/-- The same accepted S predecessor keeps every original map/cut and its complete213 return. -/
theorem actual_four_three_six_five_flat_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : FourThreeSixFiveChoices (wordPrefix (columnSum d L) 5)) :
    ∃ e K,
      (Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
      K=L ∧ 5≤K ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      carry (columnSum e K) K=0 ∧ wordPrefix (columnSum e K) 3=[2,1,13] ∧
      carry (columnSum e K) 1=0 ∧ carry (columnSum e K) (K-1)=0 ∧
      carry (columnSum e K) 2=0 ∧ carry (columnSum e K) (K-2)=1 ∧
      carry (columnSum e K) 3=1 ∧ carry (columnSum e K) (K-3)=0 ∧
      actualState K (columnSum e K) 1=⟨0,0,0,-1,true⟩ ∧
      actualState K (columnSum e K) 2=⟨0,0,1,-1,true⟩ ∧
      actualState K (columnSum e K) 3=⟨0,1,0,-1,true⟩) ∧
      NoOverflow (wordPrefix (columnSum d L) 5) (wordPrefix (columnSum e K) 5) 0 0 ∧
      FourThreeSixFiveIncomingPorts (columnSum e K) K (wordPrefix (columnSum d L) 5) ∧
      TwoOneThirteenEarlierAt (t-1) K 0 e := by
  have hpKeep := hp
  have hp3 : wordPrefix (columnSum d L) 3 = [4,3,6] := by
    rcases hp with h11 | h14
    · exact congrArg (fun xs : List Nat => xs.take 3) h11
    · exact congrArg (fun xs : List Nat => xs.take 3) h14
  obtain ⟨e,K,hBody⟩ :=
    accepted780SFlatThree t L 4 3 6 2 1 13 0 0 0 1 1 0 d hL hd hp3
      (by
        intro q K ha hK hHead
        exact accepted780FourThreeSixMode q K 0 ha hK (by decide) hHead)
      (by
        intro q K ha hK hZero hHead
        exact accepted780FourThreeSixPorts q K 0 ha hK (by decide) hZero hHead)
  have hBodyKeep := hBody
  obtain ⟨hCan,ha,_hKL,hK,_hWidth,hMap,hZero,hHead,
    _hl1,_hf1,_hl2,_hf2,_hl3,_hf3,_hCut1,_hCut2,_hCut3⟩ := hBody
  have hImage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hMap 0 (by omega),hMap 1 (by omega),hMap 2 (by omega),
      hMap 3 (by omega),hMap 4 (by omega)]
  have hImageChoices : FourThreeSixFiveChoices
      (wordPrefix (nextColumns (columnSum e K) K) 5) := by
    rw [hImage]
    exact hpKeep
  have hPorts := nongrowing_four_three_six_five_ports (columnSum e K) K ha hK hZero hImageChoices
  have hPortsActual : FourThreeSixFiveIncomingPorts (columnSum e K) K
      (wordPrefix (columnSum d L) 5) := by simpa only [hImage] using hPorts
  have hNo := nongrowing_prefix (columnSum e K) K 5 (wordPrefix (columnSum d L) 5)
    ha hK hZero hImage
  have hOlder := previous_two_one_thirteen_plus (t-1) K 0 e (by decide) hCan hHead
  exact ⟨e,K,hBodyKeep,hNo,hPortsActual,hOlder⟩

#print axioms nongrowing_four_three_six_five_ports
#print axioms actual_four_three_six_five_flat_predecessor
end P196.Direct196Nongrowth.Earlier000FourThreeSixFiveFlat
