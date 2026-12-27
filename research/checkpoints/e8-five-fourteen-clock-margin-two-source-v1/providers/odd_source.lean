import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
import P196.NeutralNineCap.EightBulkFullCapAlternatingExclusion

/-!
SOURCE ONLY, UNCOMPILED.
A supplied right-anchored phase-eight interval with margin two, odd
length at least three, and head seven or fifteen forces head fifteen,
second coefficient sixteen, phase-six prefix four/twelve/five and the
actual shifted FourEdge state 7393. Its exact remaining word has n+1
alternating five/four labels, then three/four, ending at the actual
RIGHT state. All scans belong to one SAME positive304*k return.
Existing accepted arithmetic and source-reviewed providers are reused.
No interval occurrence, free inlet choice, graph search, realization,
or native acceptance is asserted by this source unit.
-/
namespace NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState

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
open NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
open NeutralNineCap.EightBulkPhaseEightPredecessorTransition
open NeutralNineCap.EightBulkPhaseEightLeftBoundaryReachability
open NeutralNineCap.EightBulkLeftBoundaryCropClock
open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates
open NeutralNineCap.EightBulkFullCapAlternatingExclusion

macro "existingFiveSecondNotEighteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoHead.second_cell_not_eighteen))

macro "existingFiveRowSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoHead.row_six))

macro "existingFiveRowSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoHead.row_seven))

private theorem residue_five_odd_head
    (p v t e s q y m delta eps a b : Nat)
    (_hp : p≤9) (_p3 : p≠3) (_p7 : p≠7)
    (_hv : v≤18) (_ht : t≤1)
    (_e : e=(p+1)/10) (_s : s=(v+e)/10)
    (_q : q=(v+t)/10)
    (_y : y=(v+e)%10+(p+q)%10)
    (_m : m=(5+9*t+s)%10+(v+t)%10)
    (_delta : delta=(9+(p+1)%10)/10)
    (_eps : eps=(y+delta)/10)
    (_exit : 0=(m+eps)/10)
    (_a : a=(y+delta)%10+(y+m/10)%10)
    (_b : b=(m+eps)%10+m%10)
    (_bne : b≠18) (_ha : a=7 ∨ a=15) :
    p≤8 ∧ (v%9=1 ∨ v%9=2 ∨ v%9=3) ∧
    y=p+v%9 ∧ m=5+v%9 ∧
    a=2*(p+v%9)+1 ∧ b=10+2*(v%9) := by
  have mb : m≤8 := by
    have mle : m≤9 := by omega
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
  have v9false : v≠9 := by
    intro v9
    have s0 : s=0 := by omega
    have t1 : t=1 := by omega
    have q1 : q=1 := by omega
    have yform : y=p+10 := by omega
    have aform : a=2*p+1 := by omega
    rcases _ha with seven | fifteen
    · exact _p3 (by omega)
    · exact _p7 (by omega)
  have fiber :
      (v≤3 ∧ y=p+v ∧ m=5+v) ∨
      (10≤v ∧ v≤12 ∧ y=p+(v-9) ∧ m=5+(v-9)) := by
    by_cases small : v≤8
    · have s0 : s=0 := by omega
      have q0 : q=0 := by omega
      have mform : m=5+v := by
        rcases tbit with zero | one <;> omega
      exact Or.inl ⟨by omega,by omega,mform⟩
    · have ten : 10≤v := by omega
      have s1 : s=1 := by omega
      have q1 : q=1 := by omega
      have mform : m=v-4 := by
        rcases tbit with zero | one <;> omega
      exact Or.inr ⟨ten,by omega,by omega,by omega⟩
  have v0false : v≠0 := by
    intro v0
    have yform : y=p := by rcases fiber with small | large <;> omega
    have aform : a=2*p+1 := by omega
    rcases _ha with seven | fifteen
    · exact _p3 (by omega)
    · exact _p7 (by omega)
  have range : v%9=1 ∨ v%9=2 ∨ v%9=3 := by
    rcases fiber with small | large <;> omega
  have yform : y=p+v%9 := by
    rcases fiber with small | large <;> omega
  have mform : m=5+v%9 := by
    rcases fiber with small | large <;> omega
  have y11 : y≤11 := by omega
  have y8 : y≤8 := by
    rcases _ha with seven | fifteen <;> omega
  have eps0 : eps=0 := by omega
  exact ⟨p8,range,yform,mform,by omega,by omega⟩

private theorem actual_residue_five_head
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hresidue : cell (fullRow k R 6) 10%9=5)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    cell (fullRow k R 6) 8≤8 ∧
    (cell (fullRow k R 6) 9%9=1 ∨
      cell (fullRow k R 6) 9%9=2 ∨ cell (fullRow k R 6) 9%9=3) ∧
    cell (fullRow k R 7) 9=
      cell (fullRow k R 6) 8+cell (fullRow k R 6) 9%9 ∧
    cell (fullRow k R 7) 10=5+cell (fullRow k R 6) 9%9 ∧
    cell (fullRow k R 8) 8=
      2*(cell (fullRow k R 6) 8+cell (fullRow k R 6) 9%9)+1 ∧
    cell (fullRow k R 8) 9=10+2*(cell (fullRow k R 6) 9%9) := by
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
  change A 6 10%9=5 at hresidue
  have d5 : d=5 := by omega
  have cformula : A 6 10=5+9*H 6 10 := by omega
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
    existingFiveSecondNotEighteen k R hk h (by omega) run10 run11 run12
  have e711 := existingFiveRowSeven k R hk h hw 11 (by omega) (by omega)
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
  have first_update := existingFiveRowSix k R hk h hw 8 (by omega) (by omega)
  change A 7 8=(A 6 8+L 6 8)%10+(A 6 7+H 6 8)%10 at first_update
  rw [low68,high68,a67] at first_update
  have first_form : A 7 8=9+(A 6 8+1)%10 := by omega
  have low69 : L 6 9=(A 6 8+1)/10 := by
    have step := low_step 6 8 (by omega)
    simpa only [low68] using step
  have low610 := low_step 6 9 (by omega)
  have high69 := high_step 6 9 (by omega)
  have y_update := existingFiveRowSix k R hk h hw 9 (by omega) (by omega)
  change A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10 at y_update
  have m_update := existingFiveRowSix k R hk h hw 10 (by omega) (by omega)
  change A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10 at m_update
  rw [cformula] at m_update
  have low79 : L 7 9=(9+(A 6 8+1)%10)/10 := by
    have step := low_step 7 8 (by omega)
    simpa only [first_form,low78,Nat.add_zero] using step
  have low710 := low_step 7 9 (by omega)
  have low711 := low_step 7 10 (by omega)
  rw [l711] at low711
  have a_update := existingFiveRowSeven k R hk h hw 9 (by omega) (by omega)
  change A 8 8=(A 7 9+L 7 9)%10+(A 7 9+H 7 10)%10 at a_update
  rw [h710] at a_update
  have b_update := existingFiveRowSeven k R hk h hw 10 (by omega) (by omega)
  change A 8 9=(A 7 10+L 7 10)%10+(A 7 10+H 7 11)%10 at b_update
  rw [h711,Nat.add_zero] at b_update
  exact residue_five_odd_head
    (A 6 8) (A 6 9) (H 6 10) (L 6 9) (L 6 10) (H 6 9)
    (A 7 9) (A 7 10) (L 7 9) (L 7 10) (A 8 8) (A 8 9)
    first.1 first.2.1 first.2.2 source_bound (high_bit 6 10)
    low69 low610 high69 y_update m_update low79 low710 low711
    a_update b_update second_ne hleading


private theorem late_clock_pair
    (C : Nat → StripColumn)
    (s : ∀ i, i≤4 → PredecessorStep (C i) (C (i+1)))
    (h0 : C 0=bulkBoundaryColumn)
    (ha : (C 1).a8=7 ∨ (C 1).a8=15)
    (hb : (C 2).a8=12 ∨ (C 2).a8=14 ∨ (C 2).a8=16)
    (hc : (C 3).a8=18) (hd : (C 4).a8=18)
    (g f : Nat) (hf : f≤1)
    (hscan : g=((C 2).a11+f)/10)
    (hclock : ((C 1).a11=1 ∧ g=0) ∨
      ((C 1).a11=3 ∧ g=0) ∨ ((C 1).a11=5 ∧ g=1) ∨
      ((C 1).a11=7 ∧ g=1)) :
    ((C 1).a8=7 ∧ (C 2).a8=14) ∨
    ((C 1).a8=15 ∧ (C 2).a8=16) := by
  have s0 := s 0 (by omega)
  have s1 := s 1 (by omega)
  have s2 := s 2 (by omega)
  have s3 := s 3 (by omega)
  have s4 := s 4 (by omega)
  have h84 : (C 4).h8=1 := by
    have eqn := s4.high8
    have bit := s4.right_bounds.h8_le
    rw [hd] at eqn
    omega
  have h83 : (C 3).h8=1 := by
    have eqn := s3.high8
    rw [hc,h84] at eqn
    omega
  have h82 : (C 2).h8=1 := by
    have eqn := s2.high8
    rw [h83] at eqn
    rcases hb with twelve | fourteen | sixteen <;> omega
  have h81 : (C 1).h8=((C 1).a8+1)/10 := by
    simpa only [h82] using s1.high8
  have l81 : (C 1).l8=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low8
  have l82 : (C 2).l8=(C 1).a8/10 := by
    simpa only [l81,Nat.add_zero] using s1.low8
  have l83 : (C 3).l8=1 := by
    have eqn := s2.low8
    rw [l82] at eqn
    rcases ha with seven | fifteen <;>
      rcases hb with twelve | fourteen | sixteen <;> omega
  have l84 : (C 4).l8=1 := by
    have eqn := s3.low8
    rw [hc,l83] at eqn
    omega
  have a91 : (C 1).a9=(C 1).a8%10+((C 1).a8+1)/10 := by
    have eqn := s0.even8
    have bit := s0.right_bounds.h8_le
    simp only [h0,bulkBoundaryColumn,l81,Nat.add_zero,Nat.zero_add] at eqn
    rw [h81] at eqn bit
    omega
  have a92 : (C 2).a9=((C 2).a8+(C 1).a8/10)%10+
      ((C 1).a8+1)%10 := by
    simpa only [l82,h82] using s1.even8
  have a93 : (C 3).a9=(C 2).a8 := by
    have eqn := s2.even8
    rw [hc,l83,h83] at eqn
    rcases hb with twelve | fourteen | sixteen <;> omega
  have a94 : (C 4).a9=18 := by
    have eqn := s3.even8
    rw [hd,l84,h84,hc] at eqn
    omega
  have h94 : (C 4).h9=1 := by
    have eqn := s4.high9
    have bit := s4.right_bounds.h9_le
    rw [a94] at eqn
    omega
  have h93 : (C 3).h9=1 := by
    have eqn := s3.high9
    rw [a93,h94] at eqn
    rcases hb with twelve | fourteen | sixteen <;> omega
  have h92 : (C 2).h9=1 := by
    have eqn := s2.high9
    rw [a92,h93] at eqn
    rcases ha with seven | fifteen <;>
      rcases hb with twelve | fourteen | sixteen <;> omega
  have l91 : (C 1).l9=1 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low9
  have l92 : (C 2).l9=0 := by
    have eqn := s1.low9
    rw [a91,l91] at eqn
    rcases ha with seven | fifteen <;> omega
  have l93 : (C 3).l9=(C 2).a9/10 := by
    simpa only [l92,Nat.add_zero] using s2.low9
  have a101 : (C 1).a10=((C 1).a9+1)%10+((C 1).a9+1)%10 := by
    simpa only [l91,h92] using s1.odd9
  have a102 : (C 2).a10=(C 2).a9%10+((C 2).a9+1)%10 := by
    simpa only [l92,Nat.add_zero,h93] using s2.odd9
  have a103 : (C 3).a10=((C 2).a8+(C 2).a9/10)%10+
      ((C 2).a8+1)%10 := by
    simpa only [a93,l93,h94] using s3.odd9
  have l101 : (C 1).l10=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low10
  have l102 : (C 2).l10=1 := by
    have eqn := s1.low10
    rw [l101,a101,a91] at eqn
    rcases ha with seven | fifteen <;> omega
  have h103 : (C 3).h10=((C 3).a10+(C 4).h10)/10 := s3.high10
  have h104bit : (C 4).h10≤1 := s3.right_bounds.h10_le
  have h102 : (C 2).h10=((C 2).a10+(C 3).h10)/10 := s2.high10
  have h101 : (C 1).h10=1 := by
    have eqn := s1.high10
    have bit := s1.right_bounds.h10_le
    rw [a101,a91] at eqn
    rcases ha with seven | fifteen <;> omega
  have a111 : (C 1).a11=(C 1).a10%10+1 := by
    have eqn := s0.even10
    simpa only [h0,bulkBoundaryColumn,l101,h101,
      Nat.add_zero,Nat.zero_add] using eqn
  have a112 : (C 2).a11=((C 2).a10+1)%10+
      ((C 1).a10+(C 2).h10)%10 := by
    simpa only [l102] using s1.even10
  rcases ha with seven | fifteen
  · rcases hb with twelve | fourteen | sixteen
    · have x91 : (C 1).a9=7 := by omega
      have x92 : (C 2).a9=10 := by omega
      have x101 : (C 1).a10=16 := by omega
      have x102 : (C 2).a10=1 := by omega
      have x103 : (C 3).a10=6 := by omega
      have xh103 : (C 3).h10=0 := by omega
      have xh102 : (C 2).h10=0 := by omega
      have x111 : (C 1).a11=7 := by omega
      have x112 : (C 2).a11=8 := by omega
      rcases hclock with c1 | c3 | c5 | c7 <;> omega
    · exact Or.inl ⟨seven,fourteen⟩
    · have x91 : (C 1).a9=7 := by omega
      have x92 : (C 2).a9=14 := by omega
      have x101 : (C 1).a10=16 := by omega
      have x102 : (C 2).a10=9 := by omega
      have x103 : (C 3).a10=14 := by omega
      have xh103 : (C 3).h10=1 := by omega
      have xh102 : (C 2).h10=1 := by omega
      have x111 : (C 1).a11=7 := by omega
      have x112 : (C 2).a11=7 := by omega
      rcases hclock with c1 | c3 | c5 | c7 <;> omega
  · rcases hb with twelve | fourteen | sixteen
    · have x91 : (C 1).a9=6 := by omega
      have x92 : (C 2).a9=9 := by omega
      have x101 : (C 1).a10=14 := by omega
      have x102 : (C 2).a10=9 := by omega
      have x103 : (C 3).a10=5 := by omega
      have xh103 : (C 3).h10=0 := by omega
      have xh102 : (C 2).h10=0 := by omega
      have x111 : (C 1).a11=5 := by omega
      have x112 : (C 2).a11=4 := by omega
      rcases hclock with c1 | c3 | c5 | c7 <;> omega
    · have x91 : (C 1).a9=6 := by omega
      have x92 : (C 2).a9=11 := by omega
      have x101 : (C 1).a10=14 := by omega
      have x102 : (C 2).a10=3 := by omega
      have x103 : (C 3).a10=10 := by omega
      have xh103 : (C 3).h10=1 := by omega
      have xh102 : (C 2).h10=0 := by omega
      have x111 : (C 1).a11=5 := by omega
      have x112 : (C 2).a11=8 := by omega
      rcases hclock with c1 | c3 | c5 | c7 <;> omega
    · exact Or.inr ⟨fifteen,sixteen⟩

private theorem actual_late_clock_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hb : cell (fullRow k R 8) 9=12 ∨ cell (fullRow k R 8) 9=14 ∨
      cell (fullRow k R 8) 9=16)
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) :
    (cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=14) ∨
    (cell (fullRow k R 8) 8=15 ∧ cell (fullRow k R 8) 9=16) := by
  let C := fun i => actualStripColumn k R (7+i)
  have s (i : Nat) (hi : i≤4) : PredecessorStep (C i) (C (i+1)) := by
    have eqn := returning_adjacent_predecessor_step k R hk h (7+i)
      (by omega) (by omega)
    simpa only [C,Nat.add_assoc] using eqn
  have bulk : C 0=bulkBoundaryColumn := by
    simpa only [C,Nat.add_zero] using returning_bulk_boundary_column k R hk h
  have ports := returning_first_cap_before_crop_profile k R hk h (by omega)
  have clock := ports.2.2.2.2.2
  have next_bit : highAt (fullRow k R 11) (rightFrameAt 11).highIn 10≤1 :=
    existingMarginTwoHighBound (fullRow k R 11)
      (existingMarginTwoEdge k R hk h 11).1
      (rightFrameAt 11).highIn 10 (existingMarginTwoFrameHigh 11)
  have next_scan := existingMarginTwoHighSucc (fullRow k R 11)
    (rightFrameAt 11).highIn 9
    (by rw [existingMarginTwoLength k R hk h]; omega)
  exact late_clock_pair C s bulk ha hb hc hd
    (highAt (fullRow k R 11) (rightFrameAt 11).highIn 9)
    (highAt (fullRow k R 11) (rightFrameAt 11).highIn 10)
    next_bit next_scan clock

private structure EarlyTrace (A L H : Nat → Nat → Nat) : Prop where
  cells : ∀ u j, A u j≤18
  high_bits : ∀ u j, H u j≤1
  low : ∀ u j, 8≤j → j≤10 → L u (j+1)=(A u j+L u j)/10
  high : ∀ u j, 8≤j → j≤10 → H u j=(A u j+H u (j+1))/10
  step : ∀ u, 2≤u → u≤5 → ∀ j, 9≤j → j≤10 →
    A (u+1) j=if u%2=0 then
      (A u j+L u j)%10+(A u (j-1)+H u j)%10
    else (A u j+L u j)%10+(A u j+H u (j+1))%10
  left_low : L 2 8=1 ∧ L 3 8=0 ∧ L 4 8=1 ∧ L 5 8=0

private theorem actual_early_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length) :
    EarlyTrace
      (fun u j => cell (fullRow k R u) j)
      (fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j)
      (fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j) := by
  refine { cells := ?_, high_bits := ?_, low := ?_, high := ?_,
    step := ?_, left_low := ?_ }
  · intro u j
    exact existingMarginTwoCellBound (fullRow k R u)
      (existingMarginTwoEdge k R hk h u).1 j
  · intro u j
    exact existingMarginTwoHighBound (fullRow k R u)
      (existingMarginTwoEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingMarginTwoFrameHigh u)
  · intro u j hj0 hj1
    exact existingMarginTwoLowSucc (fullRow k R u) (rightFrameAt u).lowIn j
      (by rw [existingMarginTwoLength k R hk h]; omega)
  · intro u j hj0 hj1
    exact existingMarginTwoHighSucc (fullRow k R u) (rightFrameAt u).highIn j
      (by rw [existingMarginTwoLength k R hk h]; omega)
  · intro u hu0 hu1 j hj0 hj1
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      have alternatives : u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by omega
      rcases alternatives with rfl | rfl | rfl | rfl <;> rfl
    have edge := right_cap_interior_step u j
      (fullRow k R u) (fullRow k R (u+1))
      (existingMarginTwoEdge k R hk h u)
      (by omega) (by rw [existingMarginTwoLength k R hk h]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,existingMarginTwoLength k R hk h]; omega)
    simpa only [cell,crop,Nat.sub_zero] using edge
  · exact ⟨
      (returning_phase_two_six_left_ports k R hk h 2 (by decide) (by decide)).1,
      (returning_phase_two_six_left_ports k R hk h 3 (by decide) (by decide)).1,
      (returning_phase_two_six_left_ports k R hk h 4 (by decide) (by decide)).1,
      (returning_phase_two_six_left_ports k R hk h 5 (by decide) (by decide)).1⟩

private theorem second_one_fiber
    (z x y c d f g v : Nat)
    (_hz : z≤10) (_hc : c≤1) (_hd : d≤1) (_hf : f≤1)
    (_hzero : 0=(z+c)/10)
    (_hx : x=(z+1)%10+(z+c)%10)
    (_hg : g=(x+d)/10) (_hy : y=x%10+g)
    (_hone : 1=(y+f)/10)
    (_hv : v=(y+1)%10+(y+f)%10) (_hres : v%9=2) :
    v=2 ∧ y=10 ∧ f=1 ∧ x=9 ∧ g=1 ∧ d=1 := by
  have xb : x≤18 := by omega
  have gb : g≤1 := by omega
  have yb : y≤10 := by omega
  have yl : 9≤y := by omega
  have y10 : y=10 := by
    by_contra neq
    have y9 : y=9 := by omega
    have f1 : f=1 := by omega
    have v0 : v=0 := by omega
    omega
  have vform : v=1+f := by omega
  have v2 : v=2 := by omega
  have f1 : f=1 := by omega
  have g1 : g=1 := by omega
  have x9 : x=9 := by omega
  exact ⟨v2,y10,f1,x9,g1,by omega⟩

private theorem second_four_fiber
    (z x y c d f g v : Nat)
    (_hz : z≤11) (_hc : c≤1) (_hd : d≤1) (_hf : f≤1)
    (_hzero : 0=(z+c)/10)
    (_hx : x=(z+1)%10+(z+c)%10)
    (_hg : g=(x+d)/10) (_hy : y=x%10+2+g)
    (_hfive : 0=(y+f)/10)
    (_hv : v=(y+1)%10+(y+f)%10) (_hres : v%9=3) :
    v=12 ∧ y=5 ∧ f=1 ∧
    ((x=3 ∧ z=1 ∧ c=0 ∧ g=0) ∨
      (x=12 ∧ z=5 ∧ c=1 ∧ g=1)) := by
  have xb : x≤18 := by omega
  have gb : g≤1 := by omega
  have yl : 2≤y := by omega
  have yb : y≤9 := by omega
  have y8 : y≤8 := by
    by_contra too_large
    have y9 : y=9 := by omega
    have f0 : f=0 := by omega
    have v9 : v=9 := by omega
    omega
  have vform : v=2*y+1+f := by omega
  have v12 : v=12 := by omega
  have y5 : y=5 := by omega
  have f1 : f=1 := by omega
  have alternatives : (x=3 ∧ z=1 ∧ c=0 ∧ g=0) ∨
      (x=12 ∧ z=5 ∧ c=1 ∧ g=1) := by
    have gbit : g=0 ∨ g=1 := by omega
    rcases gbit with g0 | g1
    · have x3 : x=3 := by omega
      exact Or.inl ⟨x3,by omega,by omega,g0⟩
    · have x12 : x=12 := by omega
      exact Or.inr ⟨x12,by omega,by omega,g1⟩
  exact ⟨v12,y5,f1,alternatives⟩

private theorem small_five_preimage
    (y f a : Nat) (_hy : y≤13) (_hf : f≤1)
    (_hone : 1=(y+f)/10)
    (_ha : a=y%10+(y+f)%10) (_hres : a%9=5) :
    y=12 ∧ f=1 ∧ a=5 := by
  have yl : 9≤y := by omega
  have y12 : y=12 := by omega
  exact ⟨y12,by omega,by omega⟩

private theorem odd_zero_low_eighteen_impossible
    (z h : Nat) (_hz : z≤18) (_hh : h≤1)
    (_hone : 1=(z+h)/10)
    (_heighteen : 18=z%10+(z+h)%10) : False := by
  have rem : z%10=9 := by omega
  have z9 : z=9 := by omega
  have h0 : h=0 := by omega
  omega

private theorem early_one_conflict
    (A L H : Nat → Nat → Nat) (tr : EarlyTrace A L H)
    (ha2 : A 2 8=0) (ha3 : A 3 8=10)
    (ha4 : A 4 8=0) (ha5 : A 5 8=10)
    (hh3 : H 3 9=0) (hh5 : H 5 9=1)
    (hv : A 6 9%9=2) (ha : A 6 10%9=5) : False := by
  have ls2 := tr.low 2 8 (by omega) (by omega)
  have ls3 := tr.low 3 8 (by omega) (by omega)
  have ls4 := tr.low 4 8 (by omega) (by omega)
  have ls5 := tr.low 5 8 (by omega) (by omega)
  have ports := tr.left_low
  have l29 : L 2 9=0 := by omega
  have l39 : L 3 9=1 := by omega
  have l49 : L 4 9=0 := by omega
  have l59 : L 5 9=1 := by omega
  have e2 := tr.step 2 (by omega) (by omega) 9 (by omega) (by omega)
  have e3 := tr.step 3 (by omega) (by omega) 9 (by omega) (by omega)
  have e4 := tr.step 4 (by omega) (by omega) 9 (by omega) (by omega)
  have e5 := tr.step 5 (by omega) (by omega) 9 (by omega) (by omega)
  change A 3 9=(A 2 9+L 2 9)%10+(A 2 8+H 2 9)%10 at e2
  change A 4 9=(A 3 9+L 3 9)%10+(A 3 9+H 3 10)%10 at e3
  change A 5 9=(A 4 9+L 4 9)%10+(A 4 8+H 4 9)%10 at e4
  change A 6 9=(A 5 9+L 5 9)%10+(A 5 9+H 5 10)%10 at e5
  rw [l29,ha2,Nat.add_zero,Nat.zero_add] at e2
  rw [l39] at e3
  rw [l49,ha4,Nat.add_zero,Nat.zero_add] at e4
  rw [l59] at e5
  have hs3 := tr.high 3 9 (by omega) (by omega)
  have hs4 := tr.high 4 9 (by omega) (by omega)
  have hs5 := tr.high 5 9 (by omega) (by omega)
  rw [hh3] at hs3
  rw [hh5] at hs5
  have zbound : A 3 9≤10 := by
    have bit := tr.high_bits 2 9
    omega
  have yform : A 5 9=A 4 9%10+H 4 9 := by
    have bit := tr.high_bits 4 9
    omega
  have fiber := second_one_fiber
    (A 3 9) (A 4 9) (A 5 9)
    (H 3 10) (H 4 10) (H 5 10) (H 4 9) (A 6 9)
    zbound (tr.high_bits 3 10) (tr.high_bits 4 10) (tr.high_bits 5 10)
    hs3 e3 hs4 yform hs5 e5 hv
  have y10 : A 5 9=10 := fiber.2.1
  have h510 : H 5 10=1 := fiber.2.2.1
  have x9 : A 4 9=9 := fiber.2.2.2.1
  have h410 : H 4 10=1 := fiber.2.2.2.2.2
  have l410 : L 4 10=0 := by
    have eqn := tr.low 4 9 (by omega) (by omega)
    rw [x9,l49] at eqn
    omega
  have l510 : L 5 10=1 := by
    have eqn := tr.low 5 9 (by omega) (by omega)
    rw [y10,l59] at eqn
    omega
  have e410 := tr.step 4 (by omega) (by omega) 10 (by omega) (by omega)
  change A 5 10=(A 4 10+L 4 10)%10+(A 4 9+H 4 10)%10 at e410
  rw [l410,x9,h410,Nat.add_zero] at e410
  have ythird : A 5 10≤9 := by omega
  have hs510 := tr.high 5 10 (by omega) (by omega)
  rw [h510] at hs510
  have h511bit := tr.high_bits 5 11
  have ythird9 : A 5 10=9 := by omega
  have h511 : H 5 11=1 := by omega
  have e510 := tr.step 5 (by omega) (by omega) 10 (by omega) (by omega)
  change A 6 10=(A 5 10+L 5 10)%10+(A 5 10+H 5 11)%10 at e510
  rw [ythird9,l510,h511] at e510
  omega

private theorem early_four_forced
    (A L H : Nat → Nat → Nat) (tr : EarlyTrace A L H)
    (ha2 : A 2 8=1) (ha3 : A 3 8=11)
    (ha4 : A 4 8=2) (ha5 : A 5 8=12)
    (hh3 : H 3 9=0) (hh5 : H 5 9=0)
    (hv : A 6 9%9=3) (ha : A 6 10%9=5) :
    A 6 9=12 ∧ A 6 10=5 ∧
    A 3 9=1 ∧ L 3 9=1 ∧ H 3 10=0 ∧
    L 4 9=0 ∧ H 4 9=0 ∧ L 5 10=0 ∧ H 5 10=1 := by
  have ls2 := tr.low 2 8 (by omega) (by omega)
  have ls3 := tr.low 3 8 (by omega) (by omega)
  have ls4 := tr.low 4 8 (by omega) (by omega)
  have ls5 := tr.low 5 8 (by omega) (by omega)
  have ports := tr.left_low
  have l29 : L 2 9=0 := by omega
  have l39 : L 3 9=1 := by omega
  have l49 : L 4 9=0 := by omega
  have l59 : L 5 9=1 := by omega
  have e2 := tr.step 2 (by omega) (by omega) 9 (by omega) (by omega)
  have e3 := tr.step 3 (by omega) (by omega) 9 (by omega) (by omega)
  have e4 := tr.step 4 (by omega) (by omega) 9 (by omega) (by omega)
  have e5 := tr.step 5 (by omega) (by omega) 9 (by omega) (by omega)
  change A 3 9=(A 2 9+L 2 9)%10+(A 2 8+H 2 9)%10 at e2
  change A 4 9=(A 3 9+L 3 9)%10+(A 3 9+H 3 10)%10 at e3
  change A 5 9=(A 4 9+L 4 9)%10+(A 4 8+H 4 9)%10 at e4
  change A 6 9=(A 5 9+L 5 9)%10+(A 5 9+H 5 10)%10 at e5
  rw [l29,ha2,Nat.add_zero] at e2
  rw [l39] at e3
  rw [l49,ha4,Nat.add_zero] at e4
  rw [l59] at e5
  have hs3 := tr.high 3 9 (by omega) (by omega)
  have hs4 := tr.high 4 9 (by omega) (by omega)
  have hs5 := tr.high 5 9 (by omega) (by omega)
  rw [hh3] at hs3
  rw [hh5] at hs5
  have zbound : A 3 9≤11 := by
    have bit := tr.high_bits 2 9
    omega
  have yform : A 5 9=A 4 9%10+2+H 4 9 := by
    have bit := tr.high_bits 4 9
    omega
  have fiber := second_four_fiber
    (A 3 9) (A 4 9) (A 5 9)
    (H 3 10) (H 4 10) (H 5 10) (H 4 9) (A 6 9)
    zbound (tr.high_bits 3 10) (tr.high_bits 4 10) (tr.high_bits 5 10)
    hs3 e3 hs4 yform hs5 e5 hv
  have v12 : A 6 9=12 := fiber.1
  have y5 : A 5 9=5 := fiber.2.1
  have h510 : H 5 10=1 := fiber.2.2.1
  have alternatives := fiber.2.2.2
  have l510 : L 5 10=0 := by
    have eqn := tr.low 5 9 (by omega) (by omega)
    rw [y5,l59] at eqn
    omega
  have l410 : L 4 10=A 4 9/10 := by
    have eqn := tr.low 4 9 (by omega) (by omega)
    simpa only [l49,Nat.add_zero] using eqn
  have e410 := tr.step 4 (by omega) (by omega) 10 (by omega) (by omega)
  change A 5 10=(A 4 10+L 4 10)%10+(A 4 9+H 4 10)%10 at e410
  have ythird13 : A 5 10≤13 := by
    have bit := tr.high_bits 4 10
    rcases alternatives with low | high <;> omega
  have hs510 := tr.high 5 10 (by omega) (by omega)
  rw [h510] at hs510
  have e510 := tr.step 5 (by omega) (by omega) 10 (by omega) (by omega)
  change A 6 10=(A 5 10+L 5 10)%10+(A 5 10+H 5 11)%10 at e510
  rw [l510,Nat.add_zero] at e510
  have third := small_five_preimage (A 5 10) (H 5 11) (A 6 10)
    ythird13 (tr.high_bits 5 11) hs510 e510 ha
  have ythird12 : A 5 10=12 := third.1
  have a5 : A 6 10=5 := third.2.2
  rcases alternatives with low | high
  · exact ⟨v12,a5,low.2.1,l39,low.2.2.1,l49,low.2.2.2,l510,h510⟩
  · have x12 : A 4 9=12 := high.1
    have z5 : A 3 9=5 := high.2.1
    have h310 : H 3 10=1 := high.2.2.1
    have low410 : L 4 10=1 := by omega
    have h410 : H 4 10=1 := by
      have bit := tr.high_bits 4 10
      rw [ythird12,low410,x12] at e410
      omega
    have hs410 := tr.high 4 10 (by omega) (by omega)
    have bit411 := tr.high_bits 4 11
    have bound410 := tr.cells 4 10
    have a410 : A 4 10=18 := by
      rw [h410] at hs410
      rw [ythird12,low410,x12,h410] at e410
      omega
    have low310 : L 3 10=0 := by
      have eqn := tr.low 3 9 (by omega) (by omega)
      rw [z5,l39] at eqn
      omega
    have e310 := tr.step 3 (by omega) (by omega) 10 (by omega) (by omega)
    change A 4 10=(A 3 10+L 3 10)%10+(A 3 10+H 3 11)%10 at e310
    rw [a410,low310,Nat.add_zero] at e310
    have hs310 := tr.high 3 10 (by omega) (by omega)
    rw [h310] at hs310
    exact False.elim (odd_zero_low_eighteen_impossible
      (A 3 10) (H 3 11) (tr.cells 3 10) (tr.high_bits 3 11) hs310 e310)

/-- Coordinate order: a2,l2,h2,a3,l3,h3next,l4,h4,l5,h5. -/
def residueFiveEntryState : FourEdgeState :=
  ⟨1,1,0,1,1,0,0,0,0,1⟩

private theorem entry_decode : decodeState 7393=residueFiveEntryState := by
  rfl

private theorem actual_residue_five_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hresidue : cell (fullRow k R 6) 10%9=5)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    cell (fullRow k R 8) 8=15 ∧ cell (fullRow k R 8) 9=16 ∧
    cell (fullRow k R 6) 8=4 ∧ cell (fullRow k R 6) 9=12 ∧
    cell (fullRow k R 6) 10=5 ∧
    actualFourEdgeState k R 2=residueFiveEntryState := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have hw : 8≤(R 0).length := by omega
  have residue_data := actual_residue_five_head k R hk h n hn hanchor hrun
    hresidue hleading
  change A 6 8≤8 ∧ (A 6 9%9=1 ∨ A 6 9%9=2 ∨ A 6 9%9=3) ∧
    A 7 9=A 6 8+A 6 9%9 ∧ A 7 10=5+A 6 9%9 ∧
    A 8 8=2*(A 6 8+A 6 9%9)+1 ∧ A 8 9=10+2*(A 6 9%9)
    at residue_data
  rcases residue_data with ⟨small,vr,_yform,_mform,head_form,second_form⟩
  have second_cases : A 8 9=12 ∨ A 8 9=14 ∨ A 8 9=16 := by omega
  have run10 : A 8 10=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have run11 : A 8 11=18 := hrun 1 (by omega)
  have late := actual_late_clock_pair k R hk h hw hleading second_cases
    run10 run11
  change (A 8 8=7 ∧ A 8 9=14) ∨ (A 8 8=15 ∧ A 8 9=16) at late
  have first_profile := returning_phase_six_small_first_cap_profile
    k R hk h (by omega) small
  change A 2 8=A 6 8/4 ∧ A 3 8=10+A 6 8/4 ∧
    A 4 8=A 6 8/2 ∧ A 5 8=10+A 6 8/2 ∧
    H 3 9=(A 6 8/2)%2 ∧ H 5 9=A 6 8%2 at first_profile
  have trace : EarlyTrace A L H := actual_early_trace k R hk h hw
  change A 6 10%9=5 at hresidue
  rcases late with seven | fifteen
  · have v2 : A 6 9%9=2 := by omega
    have p1 : A 6 8=1 := by omega
    have a2 : A 2 8=0 := by omega
    have a3 : A 3 8=10 := by omega
    have a4 : A 4 8=0 := by omega
    have a5 : A 5 8=10 := by omega
    have h3 : H 3 9=0 := by omega
    have h5 : H 5 9=1 := by omega
    exact False.elim
      (early_one_conflict A L H trace a2 a3 a4 a5 h3 h5 v2 hresidue)
  · have v3 : A 6 9%9=3 := by omega
    have p4 : A 6 8=4 := by omega
    have a2 : A 2 8=1 := by omega
    have a3 : A 3 8=11 := by omega
    have a4 : A 4 8=2 := by omega
    have a5 : A 5 8=12 := by omega
    have h3 : H 3 9=0 := by omega
    have h5 : H 5 9=0 := by omega
    have forced := early_four_forced A L H trace a2 a3 a4 a5 h3 h5 v3 hresidue
    rcases forced with ⟨v12,a610,a39,l39,h310,l49,h49,l510,h510⟩
    have port2 := returning_phase_two_six_left_ports
      k R hk h 2 (by decide) (by decide)
    have l28 : L 2 8=1 := port2.1
    have h28 : H 2 8=0 := port2.2
    have state : actualFourEdgeState k R 2=residueFiveEntryState := by
      change FourEdgeState.mk (A 2 8) (L 2 8) (H 2 8)
        (A 3 9) (L 3 9) (H 3 10) (L 4 9) (H 4 9)
        (L 5 10) (H 5 10)=FourEdgeState.mk 1 1 0 1 1 0 0 0 0 1
      rw [a2,l28,h28,a39,l39,h310,l49,h49,l510,h510]
    exact ⟨fifteen.1,fifteen.2,p4,v12,a610,state⟩

/-- A supplied odd, right-anchored margin-two interval has one actual
prefix and one shifted FourEdge state. No local-state realization is
asserted in the reverse direction. -/
theorem returning_odd_margin_two_forced_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hodd : n%2=1)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    cell (fullRow k R 8) 8=15 ∧ cell (fullRow k R 8) 9=16 ∧
    cell (fullRow k R 6) 8=4 ∧ cell (fullRow k R 6) 9=12 ∧
    cell (fullRow k R 6) 10=5 ∧
    actualFourEdgeState k R 2=residueFiveEntryState := by
  have residue := returning_odd_margin_two_seven_or_fifteen_selects_five
    k R hk h n hn hanchor hrun hodd hleading
  exact actual_residue_five_prefix k R hk h n hn hanchor hrun residue hleading

macro "existingFiveAnchorCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile
    `NeutralNineCap.EightBulkRightAnchoredEighteenProfile.cell_le))

macro "existingFiveAnchorLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile
    `NeutralNineCap.EightBulkRightAnchoredEighteenProfile.low_le))

macro "existingFiveAnchorHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile
    `NeutralNineCap.EightBulkRightAnchoredEighteenProfile.high_six_le))

macro "existingFiveAnchorLowStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile
    `NeutralNineCap.EightBulkRightAnchoredEighteenProfile.low_step))

macro "existingFiveAnchorHighStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile
    `NeutralNineCap.EightBulkRightAnchoredEighteenProfile.high_step))

macro "existingFiveAnchorHighEnd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile
    `NeutralNineCap.EightBulkRightAnchoredEighteenProfile.high_end))

macro "existingFiveAnchorRowSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile
    `NeutralNineCap.EightBulkRightAnchoredEighteenProfile.row_six))

macro "existingFiveAnchorLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredEighteenProfile
    `NeutralNineCap.EightBulkRightAnchoredEighteenProfile.six_last_fiber))

private theorem final_two_residues
    (U V W p q r t B C : Nat)
    (_hUbound : U≤18) (_hVbound : V≤18)
    (_hp : p≤1) (_hq : q≤1) (_hr : r≤1) (_ht : t≤1)
    (_qeq : q=(V+t)/10) (_req : r=(V+p)/10)
    (_teq : t=(W+1)/10) (_last : W=4 ∨ W=13)
    (_sync : (U+q)/10=p) (_normalized : U=4+9*p)
    (_B : B=(V+p)%10+(U+q)%10)
    (_C : C=(W+r)%10+(V+t)%10)
    (_arms : (B=2 ∧ C=5) ∨ (B=7 ∧ C=7)) :
    V%9=3 ∧ W%9=4 := by
  have wrem : (W+r)%10+t=4+r := by
    rcases _last with four | thirteen <;> omega
  have vmod := Nat.mod_add_div (V+t) 10
  have clinear : C+10*q=4+V+r := by omega
  have vnot9 : V≠9 := by
    intro v9
    have tbit : t=0 ∨ t=1 := by omega
    rcases tbit with zero | one <;>
      rcases _arms with small | large <;> omega
  have rq : r=q := by
    by_cases small : V≤8
    · have r0 : r=0 := by omega
      have q0 : q=0 := by omega
      omega
    · have ten : 10≤V := by omega
      have r1 : r=1 := by omega
      have q1 : q=1 := by omega
      omega
  have vlow := Nat.mod_add_div (V+p) 10
  have umod := Nat.mod_add_div (U+q) 10
  have blinear : B+9*q=4+V := by omega
  have equal_outputs : B=C := by omega
  have C7 : C=7 := by rcases _arms with small | large <;> omega
  have vf : V=3+9*q := by omega
  constructor
  · omega
  · rcases _last with four | thirteen <;> omega

private theorem actual_final_two_residues
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hodd : n%2=1)
    (hresidue : cell (fullRow k R 6) 10%9=5) :
    cell (fullRow k R 6) (6+(R 0).length)%9=3 ∧
    cell (fullRow k R 6) (7+(R 0).length)%9=4 := by
  have profile := returning_right_anchored_eighteen_interval_profile
    k R hk h 2 n hn hanchor hrun
  rcases profile.2 with ⟨d,hd0,hd8,_parity,lift⟩
  have zero := lift 0 (by omega)
  have zero_value :
      cell (fullRow k R 6) 10=d+
        9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 11 := by
    simpa only [Nat.add_zero,if_pos (show 0%2=0 by decide)] using zero.2
  have d5 : d=5 := by omega
  have not_even : ¬n%2=0 := by omega
  have source_index : 8+2+n=4+(R 0).length+1 := by omega
  have exit_index : 8+2+n+1=4+(R 0).length+2 := by omega
  have endpoint :
      rightHigh k R 6 1=rightLow k R 6 2 ∧
      rightCell k R 6 1=4+9*rightLow k R 6 2 := by
    have at_end := lift n (by omega)
    constructor
    · simpa only [rightHigh,rightLow,source_index,exit_index] using at_end.1
    · simpa only [rightCell,rightLow,source_index,exit_index,
        d5,if_neg not_even] using at_end.2
  have last_run : rightCell k R 8 0=18 := by
    have value := hrun (n-1) (by omega)
    have index : 8+2+(n-1)=4+(R 0).length := by omega
    simpa only [rightCell,Nat.add_zero,index] using value
  have terminal := returning_fourth_last_eighteen_terminal_profile
    k R hk h (by omega) last_run
  have arms :
      (rightCell k R 7 2=2 ∧ rightCell k R 7 3=5) ∨
      (rightCell k R 7 2=7 ∧ rightCell k R 7 3=7) := by
    rcases terminal.2.2.2.2 with small | large
    · exact Or.inl ⟨small.1,small.2.1⟩
    · exact Or.inr ⟨large.1,large.2.1⟩
  have reverse3 : rightHigh k R 6 3=(rightCell k R 6 3+1)/10 := by
    have end_bit : rightHigh k R 6 4=1 := existingFiveAnchorHighEnd k R hk h 6
    have step := existingFiveAnchorHighStep k R hk h 6 3 (by omega)
    change rightHigh k R 6 3=(rightCell k R 6 3+rightHigh k R 6 4)/10 at step
    simpa only [end_bit] using step
  have source_sync :
      (rightCell k R 6 1+rightHigh k R 6 2)/10=rightLow k R 6 2 := by
    have step := existingFiveAnchorHighStep k R hk h 6 1 (by omega)
    change rightHigh k R 6 1=(rightCell k R 6 1+rightHigh k R 6 2)/10 at step
    rw [← step]
    exact endpoint.1
  have result := final_two_residues
    (rightCell k R 6 1) (rightCell k R 6 2) (rightCell k R 6 3)
    (rightLow k R 6 2) (rightHigh k R 6 2)
    (rightLow k R 6 3) (rightHigh k R 6 3)
    (rightCell k R 7 2) (rightCell k R 7 3)
    (existingFiveAnchorCellBound k R hk h 6 1)
    (existingFiveAnchorCellBound k R hk h 6 2)
    (existingFiveAnchorLowBound k R hk h 6 2)
    (existingFiveAnchorHighBound k R hk h 2)
    (existingFiveAnchorLowBound k R hk h 6 3)
    (existingFiveAnchorHighBound k R hk h 3)
    (existingFiveAnchorHighStep k R hk h 6 2 (by omega))
    (existingFiveAnchorLowStep k R hk h 6 2 (by omega))
    reverse3 (existingFiveAnchorLast k R hk h (by omega))
    source_sync endpoint.2
    (existingFiveAnchorRowSix k R hk h 1 (by omega))
    (existingFiveAnchorRowSix k R hk h 2 (by omega)) arms
  have index2 : 4+(R 0).length+2=6+(R 0).length := by omega
  have index3 : 4+(R 0).length+3=7+(R 0).length := by omega
  simpa only [rightCell,index2,index3] using result

/-- The state at cap index two, followed by the actual states to its right. -/
def marginTwoState (k : Nat) (R : Nat → List Nat) (i : Nat) : FourEdgeState :=
  actualFourEdgeState k R (2+i)

/-- Exact SAME-history word supplied to the separate finite certificate.
The alternating part has n+1 edges, followed by labels three and four.
The final state is at the actual complete-cap boundary, not a freely
chosen terminal port. -/
theorem returning_odd_margin_two_terminal_word
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hodd : n%2=1)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    marginTwoState k R 0=decodeState 7393 ∧
    (∀ i, i≤n+3 → FourEdgeBounded (marginTwoState k R i)) ∧
    (∀ i, i<n+1 →
      FourEdgeStep (marginTwoState k R i) (marginTwoState k R (i+1))
        (if i%2=0 then 5 else 4)) ∧
    FourEdgeStep (marginTwoState k R (n+1)) (marginTwoState k R (n+2)) 3 ∧
    FourEdgeStep (marginTwoState k R (n+2)) (marginTwoState k R (n+3)) 4 ∧
    terminalState (marginTwoState k R (n+3)) := by
  have prefix_data := returning_odd_margin_two_forced_prefix
    k R hk h n hn hanchor hrun hodd hleading
  have initial : marginTwoState k R 0=decodeState 7393 := by
    exact (prefix_data.2.2.2.2.2).trans entry_decode.symm
  have residue : cell (fullRow k R 6) 10%9=5 := by
    rw [prefix_data.2.2.2.2.1]
  have suffix := actual_final_two_residues
    k R hk h n hn hanchor hrun hodd residue
  have profile := returning_right_anchored_eighteen_interval_profile
    k R hk h 2 n hn hanchor hrun
  rcases profile.2 with ⟨d,hd0,hd8,_parity,lift⟩
  have zero := lift 0 (by omega)
  have zero_value :
      cell (fullRow k R 6) 10=d+
        9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 11 := by
    simpa only [Nat.add_zero,if_pos (show 0%2=0 by decide)] using zero.2
  have d5 : d=5 := by omega
  have labels (i : Nat) (hi : i≤n) :
      cell (fullRow k R 6) (8+2+i)%9=(if i%2=0 then 5 else 4) := by
    have value := (lift i hi).2
    rw [d5] at value
    by_cases parity : i%2=0
    · simp only [if_pos parity] at value ⊢
      omega
    · simp only [if_neg parity] at value ⊢
      omega
  have path := returning_phase_six_four_edge_steps k R hk h 2 (n+3) (by omega)
  refine ⟨initial,path.1,?_,?_,?_,?_⟩
  · intro i hi
    have edge := path.2 i (by omega)
    rw [labels i (by omega)] at edge
    exact edge
  · have edge := path.2 (n+1) (by omega)
    have index : 8+2+(n+1)=6+(R 0).length := by omega
    have next_index : n+1+1=n+2 := by omega
    simpa only [marginTwoState,index,next_index,suffix.1] using edge
  · have edge := path.2 (n+2) (by omega)
    have index : 8+2+(n+2)=7+(R 0).length := by omega
    have next_index : n+2+1=n+3 := by omega
    simpa only [marginTwoState,index,next_index,suffix.2] using edge
  · have index : 2+(n+3)=(R 0).length := by omega
    simpa only [marginTwoState,index] using
      returning_four_edge_right_terminal k R hk h (by omega)

end NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState

#print axioms NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState.returning_odd_margin_two_forced_prefix
#print axioms NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState.returning_odd_margin_two_terminal_word
