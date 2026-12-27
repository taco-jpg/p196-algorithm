import P196.NeutralNineCap.EightBulkPhaseSixFirstCapRestriction
import P196.NeutralNineCap.EightBulkArbitraryEighteenEntry
import P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile

/-!
SOURCE ONLY, UNCOMPILED.

The SAME positive 304*k return supplies every row and scan below.
For a right-anchored phase-eight interval starting at cap index two,
normalized phase-six residue eight excludes leading phase-eight values
seven and fifteen. Consequently, for odd interval length either leading
value selects normalized residue five.

The existing four-eighteen prefix exclusion is applied directly after
reconstructing the actual R 8 prefix from its actual coefficients.
ThreeEighteenEntry is not imported. No interval occurrence, independent
phase choice, or exclusion of the remaining residue-five branch is
asserted. All pending providers remain pending native verification.
-/
namespace NeutralNineCap.EightBulkRightAnchoredMarginTwoHead

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSixFirstCapRestriction
open NeutralNineCap.EightBulkArbitraryEighteenEntry
open NeutralNineCap.EightBulkRightAnchoredEighteenProfile
open NeutralNineCap.EightBulkNineIntervalExactProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingMarginTwoEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingMarginTwoLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
    `NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts.full_length))
macro "existingMarginTwoFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingMarginTwoCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingMarginTwoHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingMarginTwoLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingMarginTwoHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

private theorem four_after_head (Q : List Nat)
    (h1 : Q.getD 1 0=18) (h2 : Q.getD 2 0=18)
    (h3 : Q.getD 3 0=18) (h4 : Q.getD 4 0=18) :
    ∃ (a : Nat) (T : List Nat), Q=[a,18,18,18,18]++T := by
  rcases Q with _ | ⟨a,Q⟩
  · change 0=18 at h1
    omega
  rcases Q with _ | ⟨b,Q⟩
  · change 0=18 at h1
    omega
  rcases Q with _ | ⟨c,Q⟩
  · change 0=18 at h2
    omega
  rcases Q with _ | ⟨d,Q⟩
  · change 0=18 at h3
    omega
  rcases Q with _ | ⟨e,T⟩
  · change 0=18 at h4
    omega
  change b=18 at h1
  change c=18 at h2
  change d=18 at h3
  change e=18 at h4
  subst b
  subst c
  subst d
  subst e
  exact ⟨a,T,rfl⟩

private theorem second_cell_not_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h10 : cell (fullRow k R 8) 10=18)
    (h11 : cell (fullRow k R 8) 11=18)
    (h12 : cell (fullRow k R 8) 12=18) :
    cell (fullRow k R 8) 9≠18 := by
  intro h9
  have htime : 8<304*k := by omega
  have row : periodicRow (304*k) R 8=R 8 := by
    simp only [periodicRow,Nat.mod_eq_of_lt htime]
  change (word 8++periodicRow (304*k) R 8).getD 9 0=18 at h9
  change (word 8++periodicRow (304*k) R 8).getD 10 0=18 at h10
  change (word 8++periodicRow (304*k) R 8).getD 11 0=18 at h11
  change (word 8++periodicRow (304*k) R 8).getD 12 0=18 at h12
  rw [row] at h9 h10 h11 h12
  change (R 8).getD 1 0=18 at h9
  change (R 8).getD 2 0=18 at h10
  change (R 8).getD 3 0=18 at h11
  change (R 8).getD 4 0=18 at h12
  exact (returning_arbitrary_eighteen_entry_prefix_impossible k R hk h hw)
    (four_after_head (R 8) h9 h10 h11 h12)

private theorem row_six
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length) (j : Nat) (hj0 : 8≤j) (hj1 : j≤10) :
    cell (fullRow k R 7) j=
      (cell (fullRow k R 6) j+
        lowAt (fullRow k R 6) (rightFrameAt 6).lowIn j)%10+
      (cell (fullRow k R 6) (j-1)+
        highAt (fullRow k R 6) (rightFrameAt 6).highIn j)%10 := by
  have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
  have parity : 6%2=0 := by decide
  have edge := right_cap_interior_step 6 j
    (fullRow k R 6) (fullRow k R 7) (existingMarginTwoEdge k R hk h 6)
    (by omega) (by rw [existingMarginTwoLength k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,existingMarginTwoLength k R hk h]; omega)
  simpa only [cell,crop,Nat.sub_zero,parity,ite_true] using edge

private theorem row_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length) (j : Nat) (hj0 : 9≤j) (hj1 : j≤11) :
    cell (fullRow k R 8) (j-1)=
      (cell (fullRow k R 7) j+
        lowAt (fullRow k R 7) (rightFrameAt 7).lowIn j)%10+
      (cell (fullRow k R 7) j+
        highAt (fullRow k R 7) (rightFrameAt 7).highIn (j+1))%10 := by
  have crop : (rightFrameAt 7).targetLeft.length=1 := rfl
  have parity : ¬7%2=0 := by decide
  have edge := right_cap_interior_step 7 j
    (fullRow k R 7) (fullRow k R 8) (existingMarginTwoEdge k R hk h 7)
    (by omega) (by rw [existingMarginTwoLength k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,existingMarginTwoLength k R hk h]; omega)
  simpa only [cell,crop,parity,ite_false] using edge


/-- An analytic local consequence. Both possible actual second
phase-six coefficients are retained; no enumeration or realizability
claim is used. -/
private theorem residue_eight_odd_head
    (p v t e s q y m delta eps a b : Nat)
    (_hp : p≤9) (_hv : v≤18) (_ht : t≤1)
    (_e : e=(p+1)/10) (_s : s=(v+e)/10)
    (_q : q=(v+t)/10)
    (_y : y=(v+e)%10+(p+q)%10)
    (_m : m=(8+9*t+s)%10+(v+t)%10)
    (_delta : delta=(9+(p+1)%10)/10)
    (_eps : eps=(y+delta)/10)
    (_exit : 0=(m+eps)/10)
    (_a : a=(y+delta)%10+(y+m/10)%10)
    (_b : b=(m+eps)%10+m%10)
    (_bne : b≠18) (_ha : a=7 ∨ a=15) :
    a=2*p+1 ∧ ((v=0 ∧ y=p) ∨ (v=9 ∧ y=p+10)) := by
  have mle : m≤9 := by omega
  have mb : m≤8 := by
    by_contra too_large
    have m9 : m=9 := by omega
    have eps0 : eps=0 := by omega
    have b18 : b=18 := by omega
    exact _bne b18
  have mdiv : m/10=0 := by omega
  have p8 : p≤8 := by
    by_contra too_large
    have p9 : p=9 := by omega
    have delta0 : delta=0 := by omega
    have twice : a=y%10+y%10 := by omega
    rcases _ha with seven | fifteen <;> omega
  have e0 : e=0 := by omega
  have delta1 : delta=1 := by omega
  have tbit : t=0 ∨ t=1 := by omega
  have alternatives : (v=0 ∧ y=p) ∨ (v=9 ∧ y=p+10) := by
    by_cases small : v≤8
    · have s0 : s=0 := by omega
      have q0 : q=0 := by omega
      have mform : m=8+v := by
        rcases tbit with zero | one <;> omega
      left
      constructor <;> omega
    · by_cases nine : v=9
      · have s0 : s=0 := by omega
        have t1 : t=1 := by omega
        have q1 : q=1 := by omega
        right
        constructor <;> omega
      · have ten : 10≤v := by omega
        have s1 : s=1 := by omega
        have q1 : q=1 := by omega
        have mform : m=v-1 := by
          rcases tbit with zero | one <;> omega
        omega
  have leading : a=2*p+1 := by
    rcases alternatives with zero | nine
    · have y0 := zero.2
      omega
    · have y9 := nine.2
      omega
  exact ⟨leading,alternatives⟩

/-- The actual normalized residue-eight arm of a supplied right-anchored
interval at cap index two excludes both indicated first phase-eight
coefficients. Every carry belongs to the same return. -/
theorem returning_margin_two_residue_eight_head_exclusion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hresidue : cell (fullRow k R 6) 10%9=8) :
    cell (fullRow k R 8) 8≠7 ∧ cell (fullRow k R 8) 8≠15 := by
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
  change A 6 10%9=8 at hresidue
  have d8 : d=8 := by omega
  have cformula : A 6 10=8+9*H 6 10 := by omega
  have port6 := returning_phase_two_six_left_ports
    k R hk h 6 (by decide) (by decide)
  have low68 : L 6 8=1 := port6.1
  have high68 : H 6 8=0 := port6.2
  have low78 : L 7 8=0 := rfl
  have a67 : A 6 7=9 := rfl
  have low_step (u j : Nat) (hj : j<8+(R 0).length) :
      L u (j+1)=(A u j+L u j)/10 :=
    existingMarginTwoLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [existingMarginTwoLength k R hk h]; exact hj)
  have high_step (u j : Nat) (hj : j<8+(R 0).length) :
      H u j=(A u j+H u (j+1))/10 :=
    existingMarginTwoHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [existingMarginTwoLength k R hk h]; exact hj)
  have high_bit (u j : Nat) : H u j≤1 :=
    existingMarginTwoHighBound (fullRow k R u)
      (existingMarginTwoEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingMarginTwoFrameHigh u)
  have source_bound : A 6 9≤18 :=
    existingMarginTwoCellBound (fullRow k R 6)
      (existingMarginTwoEdge k R hk h 6).1 9
  have run10 : A 8 10=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have run11 : A 8 11=18 := hrun 1 (by omega)
  have run12 : A 8 12=18 := hrun 2 (by omega)
  have second_ne : A 8 9≠18 :=
    second_cell_not_eighteen k R hk h (by omega) run10 run11 run12
  have e711 := row_seven k R hk h hw 11 (by omega) (by omega)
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
  have first_update := row_six k R hk h hw 8 (by omega) (by omega)
  change A 7 8=(A 6 8+L 6 8)%10+(A 6 7+H 6 8)%10 at first_update
  rw [low68,high68,a67] at first_update
  have first_form : A 7 8=9+(A 6 8+1)%10 := by omega
  have low69 : L 6 9=(A 6 8+1)/10 := by
    have step := low_step 6 8 (by omega)
    simpa only [low68] using step
  have low610 := low_step 6 9 (by omega)
  have high69 := high_step 6 9 (by omega)
  have y_update := row_six k R hk h hw 9 (by omega) (by omega)
  change A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10 at y_update
  have m_update := row_six k R hk h hw 10 (by omega) (by omega)
  change A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10 at m_update
  rw [cformula] at m_update
  have low79 : L 7 9=(9+(A 6 8+1)%10)/10 := by
    have step := low_step 7 8 (by omega)
    simpa only [first_form,low78,Nat.add_zero] using step
  have low710 := low_step 7 9 (by omega)
  have low711 := low_step 7 10 (by omega)
  rw [l711] at low711
  have a_update := row_seven k R hk h hw 9 (by omega) (by omega)
  change A 8 8=(A 7 9+L 7 9)%10+(A 7 9+H 7 10)%10 at a_update
  rw [h710] at a_update
  have b_update := row_seven k R hk h hw 10 (by omega) (by omega)
  change A 8 9=(A 7 10+L 7 10)%10+(A 7 10+H 7 11)%10 at b_update
  rw [h711,Nat.add_zero] at b_update
  have forbidden : (A 8 8=7 ∨ A 8 8=15) → False := by
    intro leading
    have result := residue_eight_odd_head
      (A 6 8) (A 6 9) (H 6 10) (L 6 9) (L 6 10) (H 6 9)
      (A 7 9) (A 7 10) (L 7 9) (L 7 10) (A 8 8) (A 8 9)
      first.1 source_bound (high_bit 6 10)
      low69 low610 high69 y_update m_update low79 low710 low711
      a_update b_update second_ne leading
    have head := result.1
    rcases leading with seven | fifteen
    · exact first.2.1 (by omega)
    · exact first.2.2 (by omega)
  exact ⟨fun seven => forbidden (Or.inl seven),
    fun fifteen => forbidden (Or.inr fifteen)⟩

/-- For odd interval length, either indicated first phase-eight value
selects normalized residue five. The residue-five branch remains open;
this result does not assert or exclude an actual occurrence. -/
theorem returning_odd_margin_two_seven_or_fifteen_selects_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hodd : n%2=1)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    cell (fullRow k R 6) 10%9=5 := by
  have residues := (returning_right_anchored_eighteen_interval_start_residue
    k R hk h 2 n hn hanchor hrun).2
  have not_even : ¬n%2=0 := by omega
  simp only [if_neg not_even] at residues
  rcases residues with eight | five
  · have excluded := returning_margin_two_residue_eight_head_exclusion
      k R hk h n hn hanchor hrun eight
    rcases hleading with seven | fifteen
    · exact False.elim (excluded.1 seven)
    · exact False.elim (excluded.2 fifteen)
  · exact five

#print axioms returning_margin_two_residue_eight_head_exclusion
#print axioms returning_odd_margin_two_seven_or_fifteen_selects_five

end NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
