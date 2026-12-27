import P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions
import P196.NeutralNineCap.EightBulkSevenThirteenPrefixExclusion
import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates

/-!
SOURCE ONLY, UNCOMPILED.
The complete original SAME-return right-anchor, parity and supplied interval
premises remain explicit. Three correlated residue-one arms are removed
using their exact actual phase-eight prefixes. Two distinct fifteen-head
arms remain, with their actual seed set and later-clock consequences.
No interval occurrence, graph census or actual-return realization is asserted.
-/
namespace NeutralNineCap.EightBulkMarginTwoResidueOneRemaining

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
open NeutralNineCap.EightBulkSevenEightPrefixExclusion
open NeutralNineCap.EightBulkSevenThirteenPrefixExclusion
open NeutralNineCap.EightBulkPostSevenPrefixRestrictions

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingRemainingSecondTraceType" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates.SecondTrace))

macro "existingRemainingActualSecondTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates.actual_second_trace))

macro "existingRemainingZeroFibers" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates.zero_second_fibers))

macro "existingRemainingFiveFibers" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates.five_second_fibers))

macro "existingRemainingEarlyTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState.EarlyTrace))

macro "existingRemainingActualEarlyTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState.actual_early_trace))

def RemainingOnePrefix (p u a b : Nat) : Prop :=
  (p=5 ∧ u=2 ∧ a=15 ∧ b=6) ∨
  (p=0 ∧ u=7 ∧ a=15 ∧ b=16)

def remainingOneEntryCodes : List Nat :=
  [7539,7847,2528,2804,2657,2933]

theorem returning_even_margin_two_residue_one_surviving_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hresidue : cell (fullRow k R 6) 10%9=1) :
    RemainingOnePrefix (cell (fullRow k R 6) 8)
      (cell (fullRow k R 6) 9%9)
      (cell (fullRow k R 8) 8) (cell (fullRow k R 8) 9) := by
  rcases returning_even_margin_two_prefix k R hk h n hn hanchor hrun heven hleading
    with ⟨d,_hd,hdres,prefix,_seed_membership⟩
  have hdone : d=1 := by omega
  rw [hdone] at prefix
  have hc := hrun 0 (by omega)
  have hd := hrun 1 (by omega)
  rcases prefix with four | ⟨_one,eight | thirteen | seventeen | six | sixteen⟩
  · omega
  · exact False.elim (returning_phase_eight_seven_eight_eighteen_pair_impossible
      k R hk h (by omega) eight.2.2.1 eight.2.2.2 hc hd)
  · exact False.elim (returning_phase_eight_seven_thirteen_eighteen_pair_impossible
      k R hk h (by omega) thirteen.2.2.1 thirteen.2.2.2 hc hd)
  · exact False.elim (returning_phase_eight_seven_seventeen_eighteen_pair_impossible
      k R hk h (by omega) seventeen.2.2.1 seventeen.2.2.2 hc hd)
  · exact Or.inl six
  · exact Or.inr sixteen

private theorem reduced_seed_fibers
    (p u a b z x y c D f g v l : Nat)
    (tr : existingRemainingSecondTraceType p z x y c D f g v)
    (hl : l=(y+1)/10) (hres : v%9=u)
    (hpref : RemainingOnePrefix p u a b) :
    (⟨p/4,1,0,z,1,c,0,g,l,f⟩ : FourEdgeState) ∈
      remainingOneEntryCodes.map decodeState := by
  have hx := tr.odd3
  have hy := tr.even4
  rcases hpref with ⟨hp,hu,_ha,_hb⟩ | ⟨hp,hu,_ha,_hb⟩
  · subst p
    subst u
    have fiber := existingRemainingFiveFibers z x y c D f g v
      tr.z_bound tr.c_bit tr.d_bit tr.f_bit tr.high3 tr.odd3
      tr.high4 tr.even4 tr.high5 tr.odd5 hres
    rcases fiber with fa | fb
    · rcases fa with ⟨rfl,rfl,rfl,rfl⟩
      have ll : l=1 := by omega
      subst l
      decide
    · rcases fb with ⟨rfl,rfl,rfl,rfl⟩
      have ll : l=1 := by omega
      subst l
      decide
  · subst p
    subst u
    have fiber := existingRemainingZeroFibers z x y c D f g v 7
      tr.z_bound tr.c_bit tr.d_bit tr.f_bit tr.high3 tr.odd3
      tr.high4 tr.even4 tr.high5 tr.odd5 (by omega) hres
    rcases fiber with ⟨_three,fa | fb | fc | fd⟩ | ⟨_seven,fa | fb | fc | fd⟩
    · omega
    · omega
    · omega
    · omega
    · rcases fa with ⟨rfl,rfl,rfl,rfl⟩
      have ll : l=0 := by omega
      subst l
      decide
    · rcases fb with ⟨rfl,rfl,rfl,rfl⟩
      have ll : l=0 := by omega
      subst l
      decide
    · rcases fc with ⟨rfl,rfl,rfl,rfl⟩
      have ll : l=0 := by omega
      subst l
      decide
    · rcases fd with ⟨rfl,rfl,rfl,rfl⟩
      have ll : l=0 := by omega
      subst l
      decide

theorem returning_even_margin_two_residue_one_surviving_seed
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hresidue : cell (fullRow k R 6) 10%9=1) :
    actualFourEdgeState k R 2 ∈ remainingOneEntryCodes.map decodeState := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have prefix := returning_even_margin_two_residue_one_surviving_profile
    k R hk h n hn hanchor hrun heven hleading hresidue
  change RemainingOnePrefix (A 6 8) (A 6 9%9) (A 8 8) (A 8 9) at prefix
  have p8 : A 6 8≤8 := by
    rcases prefix with a | b <;> omega
  have sec := existingRemainingActualSecondTrace k R hk h (by omega) p8
  have tr := existingRemainingActualEarlyTrace k R hk h (by omega)
  change existingRemainingEarlyTrace A L H at tr
  have first := returning_phase_six_small_first_cap_profile k R hk h (by omega) p8
  change A 2 8=A 6 8/4 ∧ A 3 8=10+A 6 8/4 ∧
    A 4 8=A 6 8/2 ∧ A 5 8=10+A 6 8/2 ∧
    H 3 9=(A 6 8/2)%2 ∧ H 5 9=A 6 8%2 at first
  have low2 : L 2 8=1 := tr.left_low.1
  have high2 : H 2 8=0 :=
    (returning_phase_two_six_left_ports k R hk h 2 (by decide) (by decide)).2
  have l39 : L 3 9=1 := by
    have eqn := tr.low 3 8 (by omega) (by omega)
    rw [first.2.1,tr.left_low.2.1] at eqn
    omega
  have l49 : L 4 9=0 := by
    have eqn := tr.low 4 8 (by omega) (by omega)
    rw [first.2.2.1,tr.left_low.2.2.1] at eqn
    omega
  have l59 : L 5 9=1 := by
    have eqn := tr.low 5 8 (by omega) (by omega)
    rw [first.2.2.2.1,tr.left_low.2.2.2] at eqn
    omega
  have l510 : L 5 10=(A 5 9+1)/10 := by
    simpa only [l59] using tr.low 5 9 (by omega) (by omega)
  have scalar := reduced_seed_fibers
    (A 6 8) (A 6 9%9) (A 8 8) (A 8 9)
    (A 3 9) (A 4 9) (A 5 9) (H 3 10) (H 4 10)
    (H 5 10) (H 4 9) (A 6 9) (L 5 10) sec l510 rfl prefix
  change (⟨A 2 8,L 2 8,H 2 8,A 3 9,L 3 9,H 3 10,
    L 4 9,H 4 9,L 5 10,H 5 10⟩ : FourEdgeState) ∈
      remainingOneEntryCodes.map decodeState
  rw [first.1,low2,high2,l39,l49]
  exact scalar

theorem returning_even_margin_two_residue_one_surviving_clock
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hresidue : cell (fullRow k R 6) 10%9=1) :
    (cell (fullRow k R 8) 9=6 ∧
      cell (fullRow k R 11) 8=5 ∧ cell (fullRow k R 11) 9=10 ∧
      cell (fullRow k R 13) 8=3 ∧ cell (fullRow k R 13) 9=3 ∧
      cell (fullRow k R 13) 10=9 ∧
      highAt (fullRow k R 13) (rightFrameAt 13).highIn 9=0) ∨
    (cell (fullRow k R 8) 9=16 ∧
      cell (fullRow k R 11) 8=5 ∧ cell (fullRow k R 11) 9=12 ∧
      cell (fullRow k R 13) 8=3 ∧ cell (fullRow k R 13) 9=8 ∧
      cell (fullRow k R 13) 10=11 ∧
      highAt (fullRow k R 13) (rightFrameAt 13).highIn 9=0) := by
  have prefix := returning_even_margin_two_residue_one_surviving_profile
    k R hk h n hn hanchor hrun heven hleading hresidue
  have ha : cell (fullRow k R 8) 8=15 := by
    rcases prefix with six | sixteen <;> omega
  have hb : cell (fullRow k R 8) 9=6 ∨ cell (fullRow k R 8) 9=16 := by
    rcases prefix with six | sixteen
    · exact Or.inl six.2.2.2
    · exact Or.inr sixteen.2.2.2
  exact returning_phase_eight_fifteen_prefix_late_profile k R hk h (by omega)
    ha hb (hrun 0 (by omega)) (hrun 1 (by omega))

#print axioms returning_even_margin_two_residue_one_surviving_profile
#print axioms returning_even_margin_two_residue_one_surviving_seed
#print axioms returning_even_margin_two_residue_one_surviving_clock
end NeutralNineCap.EightBulkMarginTwoResidueOneRemaining
