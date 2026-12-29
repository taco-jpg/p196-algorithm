import Lean
import P196.Direct196Overflow.BForbiddenEightTwoPair
import P196.Direct196Overflow.BSixteenThirteenEightPlusReturn

/-! SOURCE_ONLY_UNCOMPILED.
Correlated five-column flat R after the selected Q alternatives.
Existing physical inverses and actual predecessor utilities are reused. -/
namespace P196.Direct196Nongrowth.Earlier000EightSixFiveFlat
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Actual196FourteenSourceNineReturnSlice (nongrowing_prefix)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "accepted780RInverseAt" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BSixteenThirteenEightPlusReturn
    `Direct196Overflow.BSixteenThirteenEightPlusReturn.nongrowing_inverse_at))

open Lean in
macro "accepted780EighteenThirdPorts" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BSixteenThirteenEightPlusReturn
    `Direct196Overflow.BSixteenThirteenEightPlusReturn.nongrowing_eight_six_fourteen_ports))

open Lean in
macro "accepted780RFlatRelation" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BForbiddenEightTwoPair
    `Direct196Overflow.BForbiddenEightTwoPair.actual_nongrowing_relation))

open Lean in
macro "accepted780EightSixFlatMode" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BForbiddenEightTwoPair
    `Direct196Overflow.BForbiddenEightTwoPair.small_second_three_mode))

def EightSixFiveChoices (s : List Nat) : Prop :=
  s = [8,6,13,17,4] ∨ s = [8,6,13,17,9] ∨ s = [8,6,18,7,4]

def EightSixFiveIncomingPorts (q : Nat → Nat) (K : Nat) (out : List Nat) : Prop :=
  carry q 1 = 0 ∧ carry q (K-1) = 0 ∧
  carry q 2 = 0 ∧ carry q (K-2) = 0 ∧ carry q 3 = 0 ∧
  ((out = [8,6,13,17,4] ∧ wordPrefix q 5 = [4,3,6,18,11] ∧
      carry q (K-3) = 1 ∧ carry q 4 = 1 ∧ carry q (K-4) = 1 ∧
      carry q 5 = 1 ∧ carry q (K-5) = 1) ∨
   (out = [8,6,13,17,9] ∧ wordPrefix q 5 = [4,3,6,18,14] ∧
      carry q (K-3) = 1 ∧ carry q 4 = 1 ∧ carry q (K-4) = 1 ∧
      carry q 5 = 1 ∧ carry q (K-5) = 0) ∨
   (out = [8,6,18,7,4] ∧ wordPrefix q 5 = [4,3,9,3,12] ∧
      carry q (K-3) = 0 ∧ carry q 4 = 0 ∧ carry q (K-4) = 1 ∧
      carry q 5 = 1 ∧ carry q (K-5) = 0))

private theorem ninth_one_one_corner (a z : Nat)
    (ha : a ≤ 18) (hz : z ≤ 1)
    (hReverse : (a+z)/10 = 1)
    (hEmit : 9 = (a+1)%10 + (a+z)%10) :
    a = 14 ∧ z = 0 := by omega

private theorem thirteen_seventeen_five_ports
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (hK : 5 ≤ K)
    (hZero : carry q K = 0) (hv : v = 4 ∨ v = 9)
    (hp : wordPrefix (nextColumns q K) 5 = [8,6,13,17,v]) :
    EightSixFiveIncomingPorts q K (wordPrefix (nextColumns q K) 5) := by
  have y0 : nextColumns q K 0 = 8 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have y1 : nextColumns q K 1 = 6 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have y2 : nextColumns q K 2 = 13 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have y3 : nextColumns q K 3 = 17 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have y4 : nextColumns q K 4 = v := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  obtain ⟨q0,far1,low1⟩ := accepted780RInverseAt q K 0 8 0 0 ha (by omega) hZero
    rfl (by simpa only [Nat.sub_zero] using hZero) y0
    (by decide) (by decide) (by decide) (by decide)
  have hq0 : q 0 = 4 := by simpa using q0
  have hf1 : carry q (K-1) = 0 := by simpa using far1
  have hl1 : carry q 1 = 0 := by simpa using low1
  obtain ⟨q1,far2,low2⟩ := accepted780RInverseAt q K 1 6 0 0 ha (by omega) hZero
    hl1 hf1 y1 (by decide) (by decide) (by decide) (by decide)
  have hq1 : q 1 = 3 := by simpa using q1
  have hf2 : carry q (K-2) = 0 := by simpa using far2
  have hl2 : carry q 2 = 0 := by simpa using low2
  obtain ⟨q2,far3,low3⟩ := accepted780RInverseAt q K 2 13 0 0 ha (by omega) hZero
    hl2 hf2 y2 (by decide) (by decide) (by decide) (by decide)
  have hq2 : q 2 = 6 := by simpa using q2
  have hf3 : carry q (K-3) = 1 := by simpa using far3
  have hl3 : carry q 3 = 0 := by simpa using low3
  obtain ⟨q3,far4,low4⟩ := accepted780RInverseAt q K 3 17 0 1 ha (by omega) hZero
    hl3 hf3 y3 (by decide) (by decide) (by decide) (by decide)
  have hq3 : q 3 = 18 := by simpa using q3
  have hf4 : carry q (K-4) = 1 := by simpa using far4
  have hl4 : carry q 4 = 1 := by simpa using low4
  refine ⟨hl1,hf1,hl2,hf2,hl3,?_⟩
  rcases hv with hv4 | hv9
  · obtain ⟨q4,far5,low5⟩ := accepted780RInverseAt q K 4 4 1 1 ha (by omega) hZero
      hl4 hf4 (y4.trans hv4) (by decide) (by decide) (by decide) (by decide)
    have hq4 : q 4 = 11 := by simpa using q4
    have hf5 : carry q (K-5) = 1 := by simpa using far5
    have hl5 : carry q 5 = 1 := by simpa using low5
    have hprefix : wordPrefix q 5 = [4,3,6,18,11] := by
      change [q 0,q 1,q 2,q 3,q 4] = _
      rw [hq0,hq1,hq2,hq3,hq4]
    exact Or.inl ⟨by simpa only [hv4] using hp,hprefix,hf3,hl4,hf4,hl5,hf5⟩
  · have hRev : (q 4+carry q (K-5))/10 = 1 := by
      simpa only [Nat.sub_sub,Nat.reduceAdd,hf4] using
        (folded_carry_transition q K 4 (by omega) ha.2.2.2.1).2.symm
    have hEmit : 9 = (q 4+1)%10+(q 4+carry q (K-5))%10 := by
      have h := folded_emission_no_overflow q K 4 (by omega) ha.2.2.2.1 hZero
      rw [y4,hv9,hl4] at h
      simpa only [Nat.sub_sub,Nat.reduceAdd] using h
    have hq4Bound := ha.2.2.1 4 (by omega)
    have hBack5Bound := carry_bounded q K ha.2.2.1 (K-5) (Nat.sub_le K 5)
    obtain ⟨hq4,hf5⟩ := ninth_one_one_corner (q 4) (carry q (K-5))
      hq4Bound hBack5Bound hRev hEmit
    have hl5 : carry q 5 = 1 := by
      change (q 4+carry q 4)/10 = 1
      rw [hq4,hl4]
    have hprefix : wordPrefix q 5 = [4,3,6,18,14] := by
      change [q 0,q 1,q 2,q 3,q 4] = _
      rw [hq0,hq1,hq2,hq3,hq4]
    exact Or.inr (Or.inl ⟨by simpa only [hv9] using hp,hprefix,hf3,hl4,hf4,hl5,hf5⟩)

private theorem eighteen_seven_four_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 5 ≤ K)
    (hZero : carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 5 = [8,6,18,7,4]) :
    EightSixFiveIncomingPorts q K (wordPrefix (nextColumns q K) 5) := by
  have hp3 : wordPrefix (nextColumns q K) 3 = [8,6,14+4*1] := by
    have h := congrArg (fun xs : List Nat => xs.take 3) hp
    change wordPrefix (nextColumns q K) 3 = [8,6,18] at h
    exact h
  obtain ⟨hprefix3,hl1,hf1,hl2,hf2,hl3,hf3⟩ :=
    accepted780EighteenThirdPorts q K 1 ha (by omega) (by decide) hZero hp3
  have hq0 : q 0 = 4 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix3
  have hq1 : q 1 = 3 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix3
  have hq2 : q 2 = 9 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix3
  have y3 : nextColumns q K 3 = 7 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have y4 : nextColumns q K 4 = 4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  obtain ⟨q3,far4,low4⟩ := accepted780RInverseAt q K 3 7 0 0 ha (by omega) hZero
    hl3 hf3 y3 (by decide) (by decide) (by decide) (by decide)
  have hq3 : q 3 = 3 := by simpa using q3
  have hf4 : carry q (K-4) = 1 := by simpa using far4
  have hl4 : carry q 4 = 0 := by simpa using low4
  obtain ⟨q4,far5,low5⟩ := accepted780RInverseAt q K 4 4 0 1 ha (by omega) hZero
    hl4 hf4 y4 (by decide) (by decide) (by decide) (by decide)
  have hq4 : q 4 = 12 := by simpa using q4
  have hf5 : carry q (K-5) = 0 := by simpa using far5
  have hl5 : carry q 5 = 1 := by simpa using low5
  have hprefix : wordPrefix q 5 = [4,3,9,3,12] := by
    change [q 0,q 1,q 2,q 3,q 4] = _
    rw [hq0,hq1,hq2,hq3,hq4]
  exact ⟨hl1,hf1,hl2,hf2,hl3,Or.inr (Or.inr ⟨hp,hprefix,hf3,hl4,hf4,hl5,hf5⟩)⟩

/-- All three Q prefixes retain their own R prefix and every first-five carry port. -/
theorem nongrowing_eight_six_five_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 5 ≤ K)
    (hZero : carry q K = 0)
    (hp : EightSixFiveChoices (wordPrefix (nextColumns q K) 5)) :
    EightSixFiveIncomingPorts q K (wordPrefix (nextColumns q K) 5) := by
  rcases hp with h4 | h9 | h18
  · exact thirteen_seventeen_five_ports q K 4 ha hK hZero (Or.inl rfl) h4
  · exact thirteen_seventeen_five_ports q K 9 ha hK hZero (Or.inr rfl) h9
  · exact eighteen_seven_four_ports q K ha hK hZero h18

/-- The SAME actual R has unchanged width and a complete correlated five-column profile. -/
theorem actual_eight_six_five_flat_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : EightSixFiveChoices (wordPrefix (columnSum d L) 5)) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ K = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 0 ∧
      NoOverflow (wordPrefix (columnSum d L) 5) (wordPrefix (columnSum e K) 5) 0 0 ∧
      EightSixFiveIncomingPorts (columnSum e K) K (wordPrefix (columnSum d L) 5) := by
  have hpKeep := hp
  have hp2 : wordPrefix (columnSum d L) 2 = [8,6] := by
    rcases hp with h4 | h9 | h18
    · have h := congrArg (fun xs : List Nat => xs.take 2) h4
      exact h
    · have h := congrArg (fun xs : List Nat => xs.take 2) h9
      exact h
    · have h := congrArg (fun xs : List Nat => xs.take 2) h18
      exact h
  have h0 : columnSum d L 0 = 8 := congrArg (fun xs : List Nat => xs.getD 0 0) hp2
  have h1 : columnSum d L 1 = 6 := congrArg (fun xs : List Nat => xs.getD 1 0) hp2
  have hp3 : wordPrefix (columnSum d L) 3 = [8,6,columnSum d L 2] := by
    change [columnSum d L 0,columnSum d L 1,columnSum d L 2] = _
    rw [h0,h1]
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,_hno3⟩ :=
    accepted780RFlatRelation t L 8 6 (columnSum d L 2) d (by omega) hd hp3
      (accepted780EightSixFlatMode 8 6 (columnSum d L 2)
        (by decide) (by decide) (by decide))
  have ha : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hImage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  have hImageChoices : EightSixFiveChoices (wordPrefix (nextColumns (columnSum e K) K) 5) := by
    rw [hImage]
    exact hpKeep
  have hPorts := nongrowing_eight_six_five_ports (columnSum e K) K ha (by omega) ho hImageChoices
  have hPortsActual : EightSixFiveIncomingPorts (columnSum e K) K
      (wordPrefix (columnSum d L) 5) := by simpa only [hImage] using hPorts
  have hNo := nongrowing_prefix (columnSum e K) K 5 (wordPrefix (columnSum d L) 5)
    ha (by omega) ho hImage
  exact ⟨e,K,he,ha,hKL,by omega,hwidth,hcols,ho,hNo,hPortsActual⟩

#print axioms nongrowing_eight_six_five_ports
#print axioms actual_eight_six_five_flat_predecessor
end P196.Direct196Nongrowth.Earlier000EightSixFiveFlat
