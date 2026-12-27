import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoCombinedExclusion
import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead

/-!
SOURCE ONLY, UNCOMPILED.
A supplied right-anchored phase-eight interval starting at cap index two
has positive normalized phase-six parameter. The same low/high scans
exclude phase-eight first coefficient sixteen. No parity assumption or
choice of residue is added. The final partition combines this fact with
the separately preserved conditional seven/fifteen exclusion.
No interval occurrence or global return obstruction is asserted.
-/
namespace NeutralNineCap.EightBulkMarginTwoHeadSixteenExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSixFirstCapRestriction
open NeutralNineCap.EightBulkRightAnchoredEighteenProfile
open NeutralNineCap.EightBulkNineIntervalExactProfile
open NeutralNineCap.EightBulkRightAnchoredMarginTwoCombinedExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingHeadSixteenEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingHeadSixteenLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
    `NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts.full_length))
macro "existingHeadSixteenFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingHeadSixteenCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingHeadSixteenHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingHeadSixteenLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingHeadSixteenHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingHeadSixteenRowSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoHead.row_six))
macro "existingHeadSixteenRowSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoHead.row_seven))
macro "existingHeadSixteenSecondNotEighteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoHead.second_cell_not_eighteen))

private theorem positive_entry_not_sixteen
    (p v d t e s q y m delta eps a b : Nat)
    (_hp : p≤9) (_hv : v≤18) (_ht : t≤1)
    (_hd0 : 0<d) (_hd8 : d≤8)
    (_e : e=(p+1)/10) (_s : s=(v+e)/10)
    (_q : q=(v+t)/10)
    (_y : y=(v+e)%10+(p+q)%10)
    (_m : m=(d+9*t+s)%10+(v+t)%10)
    (_delta : delta=(9+(p+1)%10)/10)
    (_eps : eps=(y+delta)/10)
    (_exit : 0=(m+eps)/10)
    (_a : a=(y+delta)%10+(y+m/10)%10)
    (_b : b=(m+eps)%10+m%10)
    (_bne : b≠18) : a≠16 := by
  intro sixteen
  have mle : m≤9 := by omega
  have mb : m≤8 := by
    by_contra too_large
    have m9 : m=9 := by omega
    have eps0 : eps=0 := by omega
    have b18 : b=18 := by omega
    exact _bne b18
  have mdiv : m/10=0 := by omega
  have p9 : p=9 := by
    by_contra not_nine
    have p8 : p≤8 := by omega
    have delta1 : delta=1 := by omega
    have ymod_bound : y%10<10 := Nat.mod_lt y (by decide)
    have one_mod : 1%10=1 := by decide
    have next_mod : (y+1)%10=(y%10+1)%10 := by
      simpa only [one_mod] using Nat.add_mod y 1 10
    have leading : a=(y%10+1)%10+y%10 := by omega
    by_cases edge : y%10=9
    · omega
    · have small : y%10≤8 := by omega
      omega
  have e1 : e=1 := by omega
  have delta0 : delta=0 := by omega
  have y8 : y%10=8 := by omega
  have qbit : q=0 ∨ q=1 := by omega
  have tbit : t=0 ∨ t=1 := by omega
  have alternatives : (v=8 ∧ q=0 ∧ s=0) ∨ (v=17 ∧ q=1 ∧ s=1) := by
    rcases qbit with zero | one
    · have v9 : v≤9 := by omega
      have yform : y=(v+1)%10+9 := by omega
      have v8 : v=8 := by omega
      left
      constructor
      · exact v8
      constructor
      · exact zero
      · omega
    · have v9 : 9≤v := by omega
      have yform : y=(v+1)%10 := by omega
      have v17 : v=17 := by omega
      right
      constructor
      · exact v17
      constructor
      · exact one
      · omega
  have mform : m=d+8 := by
    rcases alternatives with eight | seventeen
    · rcases eight with ⟨v8,_q0,s0⟩
      rcases tbit with zero | one <;> omega
    · rcases seventeen with ⟨v17,_q1,s1⟩
      rcases tbit with zero | one <;> omega
  omega

theorem returning_margin_two_first_cap_sixteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18) :
    cell (fullRow k R 8) 8≠16 := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have hw : 8≤(R 0).length := by omega
  have first := returning_phase_six_first_cap_restricted
    k R hk h (by omega)
  change A 6 8≤9 ∧ A 6 8≠3 ∧ A 6 8≠7 at first
  have profile := returning_right_anchored_eighteen_interval_profile
    k R hk h 2 n hn hanchor hrun
  have nine11 : cell (fullRow k R 7) (8+2+1)=9 := by
    simpa only [Nat.add_zero] using profile.1 0 (by omega)
  have nine_profile := returning_phase_eight_eighteen_interval_nine_exact_profile
    k R hk h 2 n hn (by omega) hrun nine11
  have l711 : L 7 11=0 := nine_profile.1.2.1
  change A 7 11=9 at nine11
  rcases profile.2 with ⟨d,hd0,hd8,_parity,lift⟩
  have lifted := lift 0 (by omega)
  have sync : H 6 10=L 6 11 := lifted.1
  have coefficient : A 6 10=d+9*L 6 11 := by
    simpa only [Nat.add_zero,if_pos (show 0%2=0 by decide)] using lifted.2
  have cformula : A 6 10=d+9*H 6 10 := by omega
  have port6 := returning_phase_two_six_left_ports
    k R hk h 6 (by decide) (by decide)
  have low68 : L 6 8=1 := port6.1
  have high68 : H 6 8=0 := port6.2
  have low78 : L 7 8=0 := rfl
  have a67 : A 6 7=9 := rfl
  have low_step (u j : Nat) (hj : j<8+(R 0).length) :
      L u (j+1)=(A u j+L u j)/10 :=
    existingHeadSixteenLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [existingHeadSixteenLength k R hk h]; exact hj)
  have high_step (u j : Nat) (hj : j<8+(R 0).length) :
      H u j=(A u j+H u (j+1))/10 :=
    existingHeadSixteenHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [existingHeadSixteenLength k R hk h]; exact hj)
  have high_bit (u j : Nat) : H u j≤1 :=
    existingHeadSixteenHighBound (fullRow k R u)
      (existingHeadSixteenEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingHeadSixteenFrameHigh u)
  have source_bound : A 6 9≤18 :=
    existingHeadSixteenCellBound (fullRow k R 6)
      (existingHeadSixteenEdge k R hk h 6).1 9
  have run10 : A 8 10=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have run11 : A 8 11=18 := hrun 1 (by omega)
  have run12 : A 8 12=18 := hrun 2 (by omega)
  have second_ne : A 8 9≠18 :=
    existingHeadSixteenSecondNotEighteen k R hk h (by omega) run10 run11 run12
  have e711 := existingHeadSixteenRowSeven k R hk h hw 11 (by omega) (by omega)
  change A 8 10=(A 7 11+L 7 11)%10+(A 7 11+H 7 12)%10 at e711
  rw [run10,nine11,l711] at e711
  have h712 : H 7 12=0 := by
    have bit := high_bit 7 12
    omega
  have h711 : H 7 11=0 := by
    have step := high_step 7 11 (by omega)
    rw [nine11,h712] at step
    omega
  have h710 : H 7 10=A 7 10/10 := by
    have step := high_step 7 10 (by omega)
    simpa only [h711,Nat.add_zero] using step
  have first_update := existingHeadSixteenRowSix k R hk h hw 8 (by omega) (by omega)
  change A 7 8=(A 6 8+L 6 8)%10+(A 6 7+H 6 8)%10 at first_update
  rw [low68,high68,a67] at first_update
  have first_form : A 7 8=9+(A 6 8+1)%10 := by omega
  have low69 : L 6 9=(A 6 8+1)/10 := by
    have step := low_step 6 8 (by omega)
    simpa only [low68] using step
  have low610 := low_step 6 9 (by omega)
  have high69 := high_step 6 9 (by omega)
  have y_update := existingHeadSixteenRowSix k R hk h hw 9 (by omega) (by omega)
  change A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10 at y_update
  have m_update := existingHeadSixteenRowSix k R hk h hw 10 (by omega) (by omega)
  change A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10 at m_update
  rw [cformula] at m_update
  have low79 : L 7 9=(9+(A 6 8+1)%10)/10 := by
    have step := low_step 7 8 (by omega)
    simpa only [first_form,low78,Nat.add_zero] using step
  have low710 := low_step 7 9 (by omega)
  have low711 := low_step 7 10 (by omega)
  rw [l711] at low711
  have a_update := existingHeadSixteenRowSeven k R hk h hw 9 (by omega) (by omega)
  change A 8 8=(A 7 9+L 7 9)%10+(A 7 9+H 7 10)%10 at a_update
  rw [h710] at a_update
  have b_update := existingHeadSixteenRowSeven k R hk h hw 10 (by omega) (by omega)
  change A 8 9=(A 7 10+L 7 10)%10+(A 7 10+H 7 11)%10 at b_update
  rw [h711,Nat.add_zero] at b_update
  exact positive_entry_not_sixteen
    (A 6 8) (A 6 9) d (H 6 10) (L 6 9) (L 6 10) (H 6 9)
    (A 7 9) (A 7 10) (L 7 9) (L 7 10) (A 8 8) (A 8 9)
    first.1 source_bound (high_bit 6 10) hd0 hd8
    low69 low610 high69 y_update m_update low79 low710 low711
    a_update b_update second_ne

theorem returning_margin_two_first_cap_strict_range
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18) :
    cell (fullRow k R 8) 8≤6 ∨
      (10≤cell (fullRow k R 8) 8 ∧ cell (fullRow k R 8) 8≤14) := by
  have remaining := returning_margin_two_first_cap_remaining_range
    k R hk h n hn hanchor hrun
  have not16 := returning_margin_two_first_cap_sixteen_impossible
    k R hk h n hn hanchor hrun
  rcases remaining with small | middle | sixteen
  · exact Or.inl small
  · exact Or.inr middle
  · exact False.elim (not16 sixteen)

theorem returning_right_anchored_eighteen_strict_remaining_cases
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    3≤r ∨
      (r=2 ∧
        (cell (fullRow k R 8) 8≤6 ∨
         (10≤cell (fullRow k R 8) 8 ∧ cell (fullRow k R 8) 8≤14))) := by
  have remaining := returning_right_anchored_eighteen_remaining_cases
    k R hk h r n hn hanchor hrun
  rcases remaining with large | ⟨two,_head⟩
  · exact Or.inl large
  · subst r
    exact Or.inr ⟨rfl,
      returning_margin_two_first_cap_strict_range k R hk h n hn hanchor hrun⟩

#print axioms returning_margin_two_first_cap_sixteen_impossible
#print axioms returning_margin_two_first_cap_strict_range
#print axioms returning_right_anchored_eighteen_strict_remaining_cases
end NeutralNineCap.EightBulkMarginTwoHeadSixteenExclusion
