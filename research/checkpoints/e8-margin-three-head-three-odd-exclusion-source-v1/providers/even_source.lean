import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState

/-!
SOURCE ONLY, UNCOMPILED.
The supplied phase-eight interval has left margin two and even length.
All row coefficients and carry ports below belong to one SAME positive
304*k return. The two possible normalized phase-six residues are one
and four. Their actual entry states and final label words are retained
explicitly; no interval occurrence or physical realization is asserted.
The older odd-length source is imported unchanged. No finite search,
compiler invocation or accepted-proof replay belongs to this unit.
-/
namespace NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts
open NeutralNineCap.EightBulkPhaseSixFirstCapRestriction
open NeutralNineCap.EightBulkRightAnchoredMarginTwoHead
open NeutralNineCap.EightBulkRightAnchoredEighteenProfile
open NeutralNineCap.EightBulkNineIntervalExactProfile
open NeutralNineCap.EightBulkPhaseEightPredecessorTransition
open NeutralNineCap.EightBulkPhaseEightLeftBoundaryReachability
open NeutralNineCap.EightBulkLeftBoundaryCropClock
open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates
open NeutralNineCap.EightBulkFullCapAlternatingExclusion
open NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingEvenTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState.EarlyTrace))
macro "existingEvenActualTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState.actual_early_trace))
macro "existingEvenSecondOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState.second_one_fiber))
macro "existingEvenLatePair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
    `NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState.actual_late_clock_pair))


private theorem even_head_normal_form
    (d p v t e s q y m delta eps a b : Nat)
    (_hd : d=1 ∨ d=4)
    (_hp : p≤9) (_p3 : p≠3) (_p7 : p≠7)
    (_hv : v≤18) (_ht : t≤1)
    (_e : e=(p+1)/10) (_s : s=(v+e)/10)
    (_q : q=(v+t)/10)
    (_y : y=(v+e)%10+(p+q)%10)
    (_m : m=(d+9*t+s)%10+(v+t)%10)
    (_delta : delta=(9+(p+1)%10)/10)
    (_eps : eps=(y+delta)/10)
    (_exit : 0=(m+eps)/10)
    (_a : a=(y+delta)%10+(y+m/10)%10)
    (_b : b=(m+eps)%10+m%10)
    (_bne : b≠18) (_ha : a=7 ∨ a=15) :
    p≤8 ∧ 1≤v%9 ∧ d+v%9≤8 ∧
    y=p+v%9 ∧ m=d+v%9 ∧ b=2*(d+v%9)+eps ∧
      ((y=3 ∧ a=7 ∧ eps=0) ∨
       (y=7 ∧ a=15 ∧ eps=0) ∨
       (d=1 ∧ y=13 ∧ a=7 ∧ eps=1)) := by
  have mb : m≤8 := by
    have mle : m≤9 := by omega
    by_contra too_large
    have m9 : m=9 := by omega
    have eps0 : eps=0 := by omega
    exact _bne (by omega)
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
    have t1 : t=1 := by
      rcases _hd with one | four <;>
        rcases tbit with zero | onebit <;> omega
    have q1 : q=1 := by omega
    have yform : y=p+10 := by omega
    have aform : a=2*p+1 := by omega
    rcases _ha with seven | fifteen
    · exact _p3 (by omega)
    · exact _p7 (by omega)
  have fiber :
      (v≤8 ∧ y=p+v ∧ m=d+v) ∨
      (10≤v ∧ v≤17 ∧ y=p+(v-9) ∧ m=d+(v-9)) := by
    by_cases small : v≤8
    · have s0 : s=0 := by omega
      have q0 : q=0 := by omega
      have mform : m=d+v := by
        rcases _hd with one | four <;>
          rcases tbit with zero | onebit <;> omega
      exact Or.inl ⟨small,by omega,mform⟩
    · have ten : 10≤v := by omega
      have s1 : s=1 := by omega
      have q1 : q=1 := by omega
      have mform : m=d+(v-9) := by
        rcases _hd with one | four <;>
          rcases tbit with zero | onebit <;> omega
      exact Or.inr ⟨ten,by omega,by omega,mform⟩
  have v0false : v≠0 := by
    intro v0
    have yform : y=p := by rcases fiber with small | large <;> omega
    have aform : a=2*p+1 := by omega
    rcases _ha with seven | fifteen
    · exact _p3 (by omega)
    · exact _p7 (by omega)
  have positive : 1≤v%9 := by
    rcases fiber with small | large <;> omega
  have yform : y=p+v%9 := by
    rcases fiber with small | large <;> omega
  have mform : m=d+v%9 := by
    rcases fiber with small | large <;> omega
  have y15 : y≤15 := by
    rcases _hd with one | four <;> omega
  have arms :
      (y=3 ∧ a=7 ∧ eps=0) ∨
      (y=7 ∧ a=15 ∧ eps=0) ∨
      (d=1 ∧ y=13 ∧ a=7 ∧ eps=1) := by
    rcases _hd with one | four <;>
      rcases _ha with seven | fifteen <;> omega
  have epsbit : eps≤1 := by omega
  exact ⟨p8,positive,by omega,yform,mform,by omega,arms⟩


private theorem actual_even_head_normal_form
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (d : Nat) (hd : d=1 ∨ d=4)
    (hresidue : cell (fullRow k R 6) 10%9=d)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    cell (fullRow k R 6) 8≤8 ∧
    1≤cell (fullRow k R 6) 9%9 ∧ d+cell (fullRow k R 6) 9%9≤8 ∧
    cell (fullRow k R 7) 9=cell (fullRow k R 6) 8+cell (fullRow k R 6) 9%9 ∧
    cell (fullRow k R 7) 10=d+cell (fullRow k R 6) 9%9 ∧
    cell (fullRow k R 8) 9=2*(d+cell (fullRow k R 6) 9%9)+
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 10 ∧
    ((cell (fullRow k R 7) 9=3 ∧ cell (fullRow k R 8) 8=7 ∧
        lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 10=0) ∨
     (cell (fullRow k R 7) 9=7 ∧ cell (fullRow k R 8) 8=15 ∧
        lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 10=0) ∨
     (d=1 ∧ cell (fullRow k R 7) 9=13 ∧ cell (fullRow k R 8) 8=7 ∧
        lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 10=1)) := by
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
  rcases profile.2 with ⟨eProfile,hd0,hd8,_parity,lift⟩
  have lifted := lift 0 (by omega)
  have sync : H 6 10=L 6 11 := lifted.1
  have coefficient : A 6 10=eProfile+9*L 6 11 := by
    simpa only [Nat.add_zero,if_pos (show 0%2=0 by decide)] using lifted.2
  change A 6 10%9=d at hresidue
  have deq : eProfile=d := by rcases hd with one | four <;> omega
  have cformula : A 6 10=d+9*H 6 10 := by omega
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
  exact even_head_normal_form
    d (A 6 8) (A 6 9) (H 6 10) (L 6 9) (L 6 10) (H 6 9)
    (A 7 9) (A 7 10) (L 7 9) (L 7 10) (A 8 8) (A 8 9)
    hd first.1 first.2.1 first.2.2 source_bound (high_bit 6 10)
    low69 low610 high69 y_update m_update low79 low710 low711
    a_update b_update second_ne hleading

private theorem late_small_impossible
    (C : Nat → StripColumn)
    (s : ∀ i, i≤4 → PredecessorStep (C i) (C (i+1)))
    (h0 : C 0=bulkBoundaryColumn)
    (ha : (C 1).a8=7 ∨ (C 1).a8=15)
    (hbad : (C 2).a8=10 ∨
      ((C 1).a8=15 ∧ ((C 2).a8=4 ∨ (C 2).a8=8)))
    (hc : (C 3).a8=18) (hd : (C 4).a8=18)
    (g f : Nat) (hf : f≤1)
    (hscan : g=((C 2).a11+f)/10)
    (hclock : ((C 1).a11=1 ∧ g=0) ∨
      ((C 1).a11=3 ∧ g=0) ∨ ((C 1).a11=5 ∧ g=1) ∨
      ((C 1).a11=7 ∧ g=1)) : False := by
  have s0 := s 0 (by omega)
  have s1 := s 1 (by omega)
  have s2 := s 2 (by omega)
  have s3 := s 3 (by omega)
  have s4 := s 4 (by omega)
  have bit82 : (C 2).h8≤1 := s1.right_bounds.h8_le
  have h84 : (C 4).h8=1 := by
    have eqn := s4.high8
    have bit := s4.right_bounds.h8_le
    rw [hd] at eqn
    omega
  have h83 : (C 3).h8=1 := by
    have eqn := s3.high8
    rw [hc,h84] at eqn
    omega
  have h82 : (C 2).h8=((C 2).a8+1)/10 := by
    simpa only [h83] using s2.high8
  have h81 : (C 1).h8=((C 1).a8+(C 2).h8)/10 := s1.high8
  have l81 : (C 1).l8=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low8
  have l82 : (C 2).l8=(C 1).a8/10 := by
    simpa only [l81,Nat.add_zero] using s1.low8
  have l83 : (C 3).l8=((C 2).a8+(C 1).a8/10)/10 := by
    simpa only [l82] using s2.low8
  have l84 : (C 4).l8=1 := by
    have eqn := s3.low8
    have bit := s2.right_bounds.l8_le
    rw [hc] at eqn
    omega
  have a91 : (C 1).a9=(C 1).a8%10+(C 1).h8 := by
    have eqn := s0.even8
    have bit := s0.right_bounds.h8_le
    simp only [h0,bulkBoundaryColumn,l81,Nat.add_zero,Nat.zero_add] at eqn
    omega
  have a92 : (C 2).a9=((C 2).a8+(C 1).a8/10)%10+
      ((C 1).a8+(C 2).h8)%10 := by
    simpa only [l82] using s1.even8
  have a93 : (C 3).a9=(18+(C 3).l8)%10+((C 2).a8+1)%10 := by
    simpa only [hc,h83] using s2.even8
  have a94 : (C 4).a9=18 := by
    have eqn := s3.even8
    rw [hd,hc,l84,h84] at eqn
    omega
  have h94 : (C 4).h9=1 := by
    have eqn := s4.high9
    have bit := s4.right_bounds.h9_le
    rw [a94] at eqn
    omega
  have h93 : (C 3).h9=1 := by
    have eqn := s3.high9
    rw [h94,a93,l83] at eqn
    rcases hbad with ten | ⟨fifteen,four | eight⟩
    · rcases ha with seven | fifteen <;> omega
    · omega
    · omega
  have h92 : (C 2).h9=((C 2).a9+1)/10 := by
    simpa only [h93] using s2.high9
  have l91 : (C 1).l9=1 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low9
  have l92 : (C 2).l9=0 := by
    have eqn := s1.low9
    have bit := s0.right_bounds.h8_le
    rw [a91,l91] at eqn
    rcases ha with seven | fifteen
    · have hh : (C 1).h8=0 := by omega
      omega
    · have hh : (C 1).h8=1 := by
        have next := s1.right_bounds.h8_le
        omega
      omega
  have l93 : (C 3).l9=(C 2).a9/10 := by
    simpa only [l92,Nat.add_zero] using s2.low9
  have a101 : (C 1).a10=((C 1).a9+1)%10+
      ((C 1).a9+(C 2).h9)%10 := by
    simpa only [l91] using s1.odd9
  have a102 : (C 2).a10=(C 2).a9%10+((C 2).a9+1)%10 := by
    simpa only [l92,Nat.add_zero,h93] using s2.odd9
  have a103 : (C 3).a10=((C 3).a9+(C 2).a9/10)%10+
      ((C 3).a9+1)%10 := by
    simpa only [l93,h94] using s3.odd9
  have l101 : (C 1).l10=0 := by
    simpa only [h0,bulkBoundaryColumn] using s0.low10
  have l102 : (C 2).l10=1 := by
    have eqn := s1.low10
    rw [l101,a101,a91,h92,a92,h81,h82] at eqn
    rcases hbad with ten | ⟨fifteen,four | eight⟩
    · rcases ha with seven | fifteen <;> omega
    · omega
    · omega
  have h103 : (C 3).h10=((C 3).a10+(C 4).h10)/10 := s3.high10
  have h104bit : (C 4).h10≤1 := s3.right_bounds.h10_le
  have h102 : (C 2).h10=((C 2).a10+(C 3).h10)/10 := s2.high10
  have h101 : (C 1).h10=1 := by
    have eqn := s1.high10
    have bit := s1.right_bounds.h10_le
    rw [a101,a91,h92,a92,h81,h82] at eqn
    rcases hbad with ten | ⟨fifteen,four | eight⟩
    · rcases ha with seven | fifteen <;> omega
    · omega
    · omega
  have a111 : (C 1).a11=(C 1).a10%10+1 := by
    simpa only [h0,bulkBoundaryColumn,l101,h101,
      Nat.add_zero,Nat.zero_add] using s0.even10
  have a112 : (C 2).a11=((C 2).a10+1)%10+
      ((C 1).a10+(C 2).h10)%10 := by
    simpa only [l102] using s1.even10
  rcases hbad with ten | ⟨fifteen,four | eight⟩
  · have hh82 : (C 2).h8=1 := by omega
    rcases ha with seven | fifteen
    · have x91 : (C 1).a9=7 := by omega
      have x92 : (C 2).a9=8 := by omega
      have xh92 : (C 2).h9=0 := by omega
      have x101 : (C 1).a10=15 := by omega
      have x111 : (C 1).a11=6 := by omega
      rcases hclock with c1 | c3 | c5 | c7 <;> omega
    · have x91 : (C 1).a9=6 := by omega
      have x92 : (C 2).a9=7 := by omega
      have xh92 : (C 2).h9=0 := by omega
      have x101 : (C 1).a10=13 := by omega
      have x111 : (C 1).a11=4 := by omega
      rcases hclock with c1 | c3 | c5 | c7 <;> omega
  · have hh82 : (C 2).h8=0 := by omega
    have x91 : (C 1).a9=6 := by omega
    have x92 : (C 2).a9=10 := by omega
    have x93 : (C 3).a9=13 := by omega
    have xh92 : (C 2).h9=1 := by omega
    have x101 : (C 1).a10=14 := by omega
    have x102 : (C 2).a10=1 := by omega
    have x103 : (C 3).a10=8 := by omega
    have xh103 : (C 3).h10=0 := by omega
    have xh102 : (C 2).h10=0 := by omega
    have x111 : (C 1).a11=5 := by omega
    have x112 : (C 2).a11=6 := by omega
    rcases hclock with c1 | c3 | c5 | c7 <;> omega
  · have hh82 : (C 2).h8=0 := by omega
    have x91 : (C 1).a9=6 := by omega
    have x92 : (C 2).a9=14 := by omega
    have x93 : (C 3).a9=17 := by omega
    have xh92 : (C 2).h9=1 := by omega
    have x101 : (C 1).a10=14 := by omega
    have x102 : (C 2).a10=9 := by omega
    have x103 : (C 3).a10=16 := by omega
    have xh103 : (C 3).h10=1 := by omega
    have xh102 : (C 2).h10=1 := by omega
    have x111 : (C 1).a11=5 := by omega
    have x112 : (C 2).a11=5 := by omega
    rcases hclock with c1 | c3 | c5 | c7 <;> omega


private theorem actual_late_small_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hbad : cell (fullRow k R 8) 9=10 ∨
      (cell (fullRow k R 8) 8=15 ∧
        (cell (fullRow k R 8) 9=4 ∨ cell (fullRow k R 8) 9=8)))
    (hc : cell (fullRow k R 8) 10=18)
    (hd : cell (fullRow k R 8) 11=18) : False := by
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
  exact late_small_impossible C s bulk ha hbad hc hd
    (highAt (fullRow k R 11) (rightFrameAt 11).highIn 9)
    (highAt (fullRow k R 11) (rightFrameAt 11).highIn 10)
    next_bit next_scan clock

private theorem even_prefix_candidates
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (d : Nat) (hd : d=1 ∨ d=4)
    (hresidue : cell (fullRow k R 6) 10%9=d)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    (d=4 ∧ cell (fullRow k R 6) 8=0 ∧
      cell (fullRow k R 6) 9%9=3 ∧
      cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=14) ∨
    (d=1 ∧
      ((cell (fullRow k R 6) 8=2 ∧ cell (fullRow k R 6) 9%9=1 ∧
        cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=4) ∨
       (cell (fullRow k R 6) 8=1 ∧ cell (fullRow k R 6) 9%9=2 ∧
        cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=6) ∨
       (cell (fullRow k R 6) 8=0 ∧ cell (fullRow k R 6) 9%9=3 ∧
        cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=8) ∨
       (cell (fullRow k R 6) 8=8 ∧ cell (fullRow k R 6) 9%9=5 ∧
        cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=13) ∨
       (cell (fullRow k R 6) 8=6 ∧ cell (fullRow k R 6) 9%9=7 ∧
        cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=17) ∨
       (cell (fullRow k R 6) 8=5 ∧ cell (fullRow k R 6) 9%9=2 ∧
        cell (fullRow k R 8) 8=15 ∧ cell (fullRow k R 8) 9=6) ∨
       (cell (fullRow k R 6) 8=0 ∧ cell (fullRow k R 6) 9%9=7 ∧
        cell (fullRow k R 8) 8=15 ∧ cell (fullRow k R 8) 9=16))) := by
  have normal := actual_even_head_normal_form
    k R hk h n hn hanchor hrun d hd hresidue hleading
  have first := returning_phase_six_first_cap_restricted k R hk h (by omega)
  have run10 : cell (fullRow k R 8) 10=18 := by
    simpa only [Nat.add_zero] using hrun 0 (by omega)
  have run11 : cell (fullRow k R 8) 11=18 := hrun 1 (by omega)
  have not_bad :
      ¬(cell (fullRow k R 8) 9=10 ∨
        (cell (fullRow k R 8) 8=15 ∧
          (cell (fullRow k R 8) 9=4 ∨ cell (fullRow k R 8) 9=8))) := by
    intro bad
    exact actual_late_small_impossible k R hk h (by omega)
      hleading bad run10 run11
  have large :
      (cell (fullRow k R 8) 9=12 ∨ cell (fullRow k R 8) 9=14 ∨
        cell (fullRow k R 8) 9=16) →
      ((cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=14) ∨
       (cell (fullRow k R 8) 8=15 ∧ cell (fullRow k R 8) 9=16)) := by
    intro hb
    exact existingEvenLatePair k R hk h (by omega) hleading hb run10 run11
  rcases normal with ⟨p8,upos,sum8,yform,mform,bform,arms⟩
  by_cases hb : cell (fullRow k R 8) 9=12 ∨
      cell (fullRow k R 8) 9=14 ∨ cell (fullRow k R 8) 9=16
  · have selected := large hb
    rcases hd with one | four <;>
      rcases arms with y3 | y7 | y13 <;>
      rcases selected with left | right <;> omega
  · rcases hd with one | four <;>
      rcases arms with y3 | y7 | y13 <;> omega


private theorem zero_second_fibers
    (z x y c d f g v u : Nat)
    (_hz : z≤10) (_hc : c≤1) (_hd : d≤1) (_hf : f≤1)
    (_h3 : 0=(z+c)/10)
    (_hx : x=(z+1)%10+(z+c)%10)
    (_hg : g=(x+d)/10) (_hy : y=x%10+g)
    (_h5 : 0=(y+f)/10)
    (_hv : v=(y+1)%10+(y+f)%10)
    (_hu : u=3 ∨ u=7) (_hres : v%9=u) :
    (u=3 ∧
      ((z=0 ∧ c=0 ∧ g=0 ∧ f=0) ∨
       (z=4 ∧ c=1 ∧ g=1 ∧ f=0) ∨
       (z=2 ∧ c=0 ∧ g=0 ∧ f=1) ∨
       (z=6 ∧ c=1 ∧ g=1 ∧ f=1))) ∨
    (u=7 ∧
      ((z=1 ∧ c=0 ∧ g=0 ∧ f=0) ∨
       (z=5 ∧ c=1 ∧ g=1 ∧ f=0) ∨
       (z=3 ∧ c=0 ∧ g=0 ∧ f=1) ∨
       (z=7 ∧ c=1 ∧ g=1 ∧ f=1))) := by
  have z9 : z≤9 := by omega
  have x18 : x≤18 := by omega
  have gbit : g=0 ∨ g=1 := by omega
  have y9 : y≤9 := by omega
  have y8 : y≤8 := by
    by_contra too_large
    have eq9 : y=9 := by omega
    have f0 : f=0 := by omega
    have v9 : v=9 := by omega
    rcases _hu with three | seven <;> omega
  have vf : v=2*y+1+f := by omega
  have ycases :
      (u=3 ∧ ((y=1 ∧ f=0) ∨ (y=5 ∧ f=1))) ∨
      (u=7 ∧ ((y=3 ∧ f=0) ∨ (y=7 ∧ f=1))) := by
    rcases _hu with three | seven <;> omega
  have z8 : z≤8 := by
    by_contra too_large
    have eq9 : z=9 := by omega
    have c0 : c=0 := by omega
    have x9 : x=9 := by omega
    have g0 : g=0 := by omega
    omega
  have xf : x=2*z+1+c := by omega
  rcases ycases with ⟨three,small | large⟩ | ⟨seven,small | large⟩ <;>
    rcases gbit with zero | one <;> omega

private theorem eight_second_fibers
    (z x y c d f g v : Nat)
    (_hz : z≤12) (_hc : c≤1) (_hd : d≤1) (_hf : f≤1)
    (_h3 : 0=(z+c)/10)
    (_hx : x=(z+1)%10+(z+c)%10)
    (_hg : g=(x+d)/10) (_hy : y=x%10+4+g)
    (_h5 : 0=(y+f)/10)
    (_hv : v=(y+1)%10+(y+f)%10) (_hres : v%9=5) :
    (z=0 ∧ c=1 ∧ g=0 ∧ f=1) ∨
    (z=5 ∧ c=0 ∧ g=1 ∧ f=1) := by
  have z9 : z≤9 := by omega
  have x18 : x≤18 := by omega
  have gbit : g=0 ∨ g=1 := by omega
  have y9 : y≤9 := by omega
  have y8 : y≤8 := by
    by_contra too_large
    have eq9 : y=9 := by omega
    have f0 : f=0 := by omega
    have v9 : v=9 := by omega
    omega
  have vf : v=2*y+1+f := by omega
  have y6 : y=6 := by omega
  have f1 : f=1 := by omega
  have z8 : z≤8 := by
    by_contra too_large
    have eq9 : z=9 := by omega
    have c0 : c=0 := by omega
    have x9 : x=9 := by omega
    omega
  have xf : x=2*z+1+c := by omega
  rcases gbit with zero | one <;> omega

private theorem six_second_fibers
    (z x y c d f g v : Nat)
    (_hz : z≤11) (_hc : c≤1) (_hd : d≤1) (_hf : f≤1)
    (_h3 : 1=(z+c)/10)
    (_hx : x=(z+1)%10+(z+c)%10)
    (_hg : g=(x+d)/10) (_hy : y=x%10+3+g)
    (_h5 : 0=(y+f)/10)
    (_hv : v=(y+1)%10+(y+f)%10) (_hres : v%9=7) :
    (z=9 ∧ c=1 ∧ g=0 ∧ f=0) ∨
    (z=11 ∧ c=1 ∧ g=0 ∧ f=1) := by
  have zcases : z=9 ∨ z=10 ∨ z=11 := by omega
  have x4 : x≤4 := by
    rcases zcases with nine | ten | eleven <;> omega
  have g0 : g=0 := by omega
  have yf : y=x+3 := by omega
  have vf : v=2*y+1+f := by omega
  have ycases : (y=3 ∧ f=0) ∨ (y=7 ∧ f=1) := by omega
  rcases zcases with nine | ten | eleven <;>
    rcases ycases with small | large <;> omega

private theorem five_second_fibers
    (z x y c d f g v : Nat)
    (_hz : z≤11) (_hc : c≤1) (_hd : d≤1) (_hf : f≤1)
    (_h3 : 0=(z+c)/10)
    (_hx : x=(z+1)%10+(z+c)%10)
    (_hg : g=(x+d)/10) (_hy : y=x%10+2+g)
    (_h5 : 1=(y+f)/10)
    (_hv : v=(y+1)%10+(y+f)%10) (_hres : v%9=2) :
    (z=3 ∧ c=1 ∧ g=0 ∧ f=1) ∨
    (z=8 ∧ c=0 ∧ g=1 ∧ f=1) := by
  have z9 : z≤9 := by omega
  have x18 : x≤18 := by omega
  have gbit : g=0 ∨ g=1 := by omega
  have y12 : y≤12 := by omega
  have y9 : 9≤y := by omega
  have y10 : y=10 := by
    by_cases nine : y=9
    · have f1 : f=1 := by omega
      have v0 : v=0 := by omega
      omega
    · have yf : 10≤y := by omega
      have vf : v+19=2*y+f := by omega
      omega
  have f1 : f=1 := by omega
  have z8 : z≤8 := by
    by_contra too_large
    have eq9 : z=9 := by omega
    have c0 : c=0 := by omega
    have x9 : x=9 := by omega
    omega
  have xf : x=2*z+1+c := by omega
  rcases gbit with zero | one <;> omega

private theorem two_second_impossible
    (z x y c d f g v : Nat)
    (_hz : z≤10) (_hc : c≤1) (_hd : d≤1) (_hf : f≤1)
    (_h3 : 1=(z+c)/10)
    (_hx : x=(z+1)%10+(z+c)%10)
    (_hg : g=(x+d)/10) (_hy : y=x%10+1+g)
    (_h5 : 0=(y+f)/10)
    (_hv : v=(y+1)%10+(y+f)%10) (_hres : v%9=1) : False := by
  have zcases : z=9 ∨ z=10 := by omega
  have x2 : x≤2 := by rcases zcases with nine | ten <;> omega
  have g0 : g=0 := by omega
  have yf : y=x+1 := by omega
  have vf : v=2*y+1+f := by omega
  omega


private theorem early_one_nonzero_conflict
    (A L H : Nat → Nat → Nat) (tr : existingEvenTrace A L H)
    (ha2 : A 2 8=0) (ha3 : A 3 8=10)
    (ha4 : A 4 8=0) (ha5 : A 5 8=10)
    (hh3 : H 3 9=0) (hh5 : H 5 9=1)
    (hv : A 6 9%9=2) (ha : A 6 10%9≠0) : False := by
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
  have fiber := existingEvenSecondOne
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

private structure SecondTrace
    (p z x y c d f g v : Nat) : Prop where
  z_bound : z≤10+p/4
  c_bit : c≤1
  d_bit : d≤1
  f_bit : f≤1
  high3 : (p/2)%2=(z+c)/10
  odd3 : x=(z+1)%10+(z+c)%10
  high4 : g=(x+d)/10
  even4 : y=x%10+p/2+g
  high5 : p%2=(y+f)/10
  odd5 : v=(y+1)%10+(y+f)%10

private theorem actual_second_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length) (hp : cell (fullRow k R 6) 8≤8) :
    SecondTrace
      (cell (fullRow k R 6) 8)
      (cell (fullRow k R 3) 9)
      (cell (fullRow k R 4) 9)
      (cell (fullRow k R 5) 9)
      (highAt (fullRow k R 3) (rightFrameAt 3).highIn 10)
      (highAt (fullRow k R 4) (rightFrameAt 4).highIn 10)
      (highAt (fullRow k R 5) (rightFrameAt 5).highIn 10)
      (highAt (fullRow k R 4) (rightFrameAt 4).highIn 9)
      (cell (fullRow k R 6) 9) := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  change A 6 8≤8 at hp
  have tr := existingEvenActualTrace k R hk h hw
  change existingEvenTrace A L H at tr
  have first := returning_phase_six_small_first_cap_profile k R hk h (by omega) hp
  change A 2 8=A 6 8/4 ∧ A 3 8=10+A 6 8/4 ∧
    A 4 8=A 6 8/2 ∧ A 5 8=10+A 6 8/2 ∧
    H 3 9=(A 6 8/2)%2 ∧ H 5 9=A 6 8%2 at first
  rcases first with ⟨a2,a3,a4,a5,h3,h5⟩
  have l29 : L 2 9=0 := by
    have eqn := tr.low 2 8 (by omega) (by omega)
    rw [a2,tr.left_low.1] at eqn
    omega
  have l39 : L 3 9=1 := by
    have eqn := tr.low 3 8 (by omega) (by omega)
    rw [a3,tr.left_low.2.1] at eqn
    omega
  have l49 : L 4 9=0 := by
    have eqn := tr.low 4 8 (by omega) (by omega)
    rw [a4,tr.left_low.2.2.1] at eqn
    omega
  have l59 : L 5 9=1 := by
    have eqn := tr.low 5 8 (by omega) (by omega)
    rw [a5,tr.left_low.2.2.2] at eqn
    omega
  have e2 := tr.step 2 (by omega) (by omega) 9 (by omega) (by omega)
  change A 3 9=(A 2 9+L 2 9)%10+(A 2 8+H 2 9)%10 at e2
  rw [l29,a2,Nat.add_zero] at e2
  have h29 := tr.high_bits 2 9
  have zb : A 3 9≤10+A 6 8/4 := by omega
  have e3 := tr.step 3 (by omega) (by omega) 9 (by omega) (by omega)
  change A 4 9=(A 3 9+L 3 9)%10+(A 3 9+H 3 10)%10 at e3
  rw [l39] at e3
  have e4 := tr.step 4 (by omega) (by omega) 9 (by omega) (by omega)
  change A 5 9=(A 4 9+L 4 9)%10+(A 4 8+H 4 9)%10 at e4
  rw [l49,a4,Nat.add_zero] at e4
  have h49 := tr.high_bits 4 9
  have e4linear : A 5 9=A 4 9%10+A 6 8/2+H 4 9 := by omega
  have e5 := tr.step 5 (by omega) (by omega) 9 (by omega) (by omega)
  change A 6 9=(A 5 9+L 5 9)%10+(A 5 9+H 5 10)%10 at e5
  rw [l59] at e5
  have s3 := tr.high 3 9 (by omega) (by omega)
  have s4 := tr.high 4 9 (by omega) (by omega)
  have s5 := tr.high 5 9 (by omega) (by omega)
  change SecondTrace (A 6 8) (A 3 9) (A 4 9) (A 5 9)
    (H 3 10) (H 4 10) (H 5 10) (H 4 9) (A 6 9)
  exact ⟨zb,tr.high_bits 3 10,tr.high_bits 4 10,tr.high_bits 5 10,
    by simpa only [h3] using s3,e3,s4,e4linear,
    by simpa only [h5] using s5,e5⟩


def EvenPrefix (d p u a b : Nat) : Prop :=
  (d=4 ∧ p=0 ∧ u=3 ∧ a=7 ∧ b=14) ∨
  (d=1 ∧
    ((p=0 ∧ u=3 ∧ a=7 ∧ b=8) ∨
     (p=8 ∧ u=5 ∧ a=7 ∧ b=13) ∨
     (p=6 ∧ u=7 ∧ a=7 ∧ b=17) ∨
     (p=5 ∧ u=2 ∧ a=15 ∧ b=6) ∨
     (p=0 ∧ u=7 ∧ a=15 ∧ b=16)))

private theorem actual_even_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (d : Nat) (hd : d=1 ∨ d=4)
    (hresidue : cell (fullRow k R 6) 10%9=d)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    EvenPrefix d (cell (fullRow k R 6) 8) (cell (fullRow k R 6) 9%9)
      (cell (fullRow k R 8) 8) (cell (fullRow k R 8) 9) := by
  have candidates := even_prefix_candidates
    k R hk h n hn hanchor hrun d hd hresidue hleading
  have not_two :
      ¬(cell (fullRow k R 6) 8=2 ∧ cell (fullRow k R 6) 9%9=1) := by
    rintro ⟨hp,hu⟩
    have tr := actual_second_trace k R hk h (by omega) (by omega)
    rw [hp] at tr
    exact two_second_impossible
      (cell (fullRow k R 3) 9) (cell (fullRow k R 4) 9)
      (cell (fullRow k R 5) 9)
      (highAt (fullRow k R 3) (rightFrameAt 3).highIn 10)
      (highAt (fullRow k R 4) (rightFrameAt 4).highIn 10)
      (highAt (fullRow k R 5) (rightFrameAt 5).highIn 10)
      (highAt (fullRow k R 4) (rightFrameAt 4).highIn 9)
      (cell (fullRow k R 6) 9)
      tr.z_bound tr.c_bit tr.d_bit tr.f_bit tr.high3 tr.odd3
      tr.high4 tr.even4 tr.high5 tr.odd5 hu
  have not_one :
      ¬(cell (fullRow k R 6) 8=1 ∧ cell (fullRow k R 6) 9%9=2) := by
    rintro ⟨hp,hu⟩
    have first := returning_phase_six_small_first_cap_profile
      k R hk h (by omega) (by omega)
    rw [hp] at first
    change cell (fullRow k R 2) 8=0 ∧ cell (fullRow k R 3) 8=10 ∧
      cell (fullRow k R 4) 8=0 ∧ cell (fullRow k R 5) 8=10 ∧
      highAt (fullRow k R 3) (rightFrameAt 3).highIn 9=0 ∧
      highAt (fullRow k R 5) (rightFrameAt 5).highIn 9=1 at first
    exact early_one_nonzero_conflict
      (fun u j => cell (fullRow k R u) j)
      (fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j)
      (fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j)
      (existingEvenActualTrace k R hk h (by omega))
      first.1 first.2.1 first.2.2.1 first.2.2.2.1
      first.2.2.2.2.1 first.2.2.2.2.2 hu (by rcases hd <;> omega)
  unfold EvenPrefix
  rcases candidates with four | ⟨one,a | b | c | e | f | g | j⟩
  · exact Or.inl four
  · exact False.elim (not_two ⟨a.1,a.2.1⟩)
  · exact False.elim (not_one ⟨b.1,b.2.1⟩)
  · exact Or.inr ⟨one,Or.inl c⟩
  · exact Or.inr ⟨one,Or.inr (Or.inl e)⟩
  · exact Or.inr ⟨one,Or.inr (Or.inr (Or.inl f))⟩
  · exact Or.inr ⟨one,Or.inr (Or.inr (Or.inr (Or.inl g)))⟩
  · exact Or.inr ⟨one,Or.inr (Or.inr (Or.inr (Or.inr j)))⟩

def evenEntryCodes (d : Nat) : List Nat :=
  if d=1 then
    [2464,2740,2593,2869,12209,12517,7920,8049,7539,7847,
      2528,2804,2657,2933]
  else [2464,2740,2593,2869]


private theorem second_trace_seed
    (d p u a b z x y c D f g v l : Nat)
    (tr : SecondTrace p z x y c D f g v)
    (hl : l=(y+1)/10) (hres : v%9=u)
    (hpref : EvenPrefix d p u a b) :
    (⟨p/4,1,0,z,1,c,0,g,l,f⟩ : FourEdgeState) ∈
      (evenEntryCodes d).map decodeState := by
  have hx := tr.odd3
  have hy := tr.even4
  rcases hpref with ⟨hd,hp,hu,_ha,_hb⟩ | ⟨hd,arms⟩
  ·
    subst d
    subst p
    subst u
    have fiber := zero_second_fibers z x y c D f g v 3
      tr.z_bound tr.c_bit tr.d_bit tr.f_bit tr.high3 tr.odd3
      tr.high4 tr.even4 tr.high5 tr.odd5 (by omega) hres
    rcases fiber with ⟨_three,fa | fb | fc | fd⟩ | ⟨_seven,fa | fb | fc | fd⟩
    · rcases fa with ⟨rfl,rfl,rfl,rfl⟩
      have l0 : l=0 := by omega
      subst l
      decide
    · rcases fb with ⟨rfl,rfl,rfl,rfl⟩
      have l0 : l=0 := by omega
      subst l
      decide
    · rcases fc with ⟨rfl,rfl,rfl,rfl⟩
      have l0 : l=0 := by omega
      subst l
      decide
    · rcases fd with ⟨rfl,rfl,rfl,rfl⟩
      have l0 : l=0 := by omega
      subst l
      decide
    · omega
    · omega
    · omega
    · omega
  · subst d
    rcases arms with ⟨hp,hu,_ha,_hb⟩ | ⟨hp,hu,_ha,_hb⟩ |
      ⟨hp,hu,_ha,_hb⟩ | ⟨hp,hu,_ha,_hb⟩ | ⟨hp,hu,_ha,_hb⟩
    ·
      subst p
      subst u
      have fiber := zero_second_fibers z x y c D f g v 3
        tr.z_bound tr.c_bit tr.d_bit tr.f_bit tr.high3 tr.odd3
        tr.high4 tr.even4 tr.high5 tr.odd5 (by omega) hres
      rcases fiber with ⟨_three,fa | fb | fc | fd⟩ | ⟨_seven,fa | fb | fc | fd⟩
      · rcases fa with ⟨rfl,rfl,rfl,rfl⟩
        have l0 : l=0 := by omega
        subst l
        decide
      · rcases fb with ⟨rfl,rfl,rfl,rfl⟩
        have l0 : l=0 := by omega
        subst l
        decide
      · rcases fc with ⟨rfl,rfl,rfl,rfl⟩
        have l0 : l=0 := by omega
        subst l
        decide
      · rcases fd with ⟨rfl,rfl,rfl,rfl⟩
        have l0 : l=0 := by omega
        subst l
        decide
      · omega
      · omega
      · omega
      · omega
    · subst p
      subst u
      have fiber := eight_second_fibers z x y c D f g v
        tr.z_bound tr.c_bit tr.d_bit tr.f_bit tr.high3 tr.odd3
        tr.high4 tr.even4 tr.high5 tr.odd5 hres
      rcases fiber with fa | fb
      · rcases fa with ⟨rfl,rfl,rfl,rfl⟩
        have ll : l=0 := by omega
        subst l
        decide
      · rcases fb with ⟨rfl,rfl,rfl,rfl⟩
        have ll : l=0 := by omega
        subst l
        decide
    · subst p
      subst u
      have fiber := six_second_fibers z x y c D f g v
        tr.z_bound tr.c_bit tr.d_bit tr.f_bit tr.high3 tr.odd3
        tr.high4 tr.even4 tr.high5 tr.odd5 hres
      rcases fiber with fa | fb
      · rcases fa with ⟨rfl,rfl,rfl,rfl⟩
        have ll : l=0 := by omega
        subst l
        decide
      · rcases fb with ⟨rfl,rfl,rfl,rfl⟩
        have ll : l=0 := by omega
        subst l
        decide
    · subst p
      subst u
      have fiber := five_second_fibers z x y c D f g v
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
    ·
      subst p
      subst u
      have fiber := zero_second_fibers z x y c D f g v 7
        tr.z_bound tr.c_bit tr.d_bit tr.f_bit tr.high3 tr.odd3
        tr.high4 tr.even4 tr.high5 tr.odd5 (by omega) hres
      rcases fiber with ⟨_three,fa | fb | fc | fd⟩ | ⟨_seven,fa | fb | fc | fd⟩
      · omega
      · omega
      · omega
      · omega
      · rcases fa with ⟨rfl,rfl,rfl,rfl⟩
        have l0 : l=0 := by omega
        subst l
        decide
      · rcases fb with ⟨rfl,rfl,rfl,rfl⟩
        have l0 : l=0 := by omega
        subst l
        decide
      · rcases fc with ⟨rfl,rfl,rfl,rfl⟩
        have l0 : l=0 := by omega
        subst l
        decide
      · rcases fd with ⟨rfl,rfl,rfl,rfl⟩
        have l0 : l=0 := by omega
        subst l
        decide


private theorem actual_even_seed
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (d : Nat) (hd : d=1 ∨ d=4)
    (hresidue : cell (fullRow k R 6) 10%9=d)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    actualFourEdgeState k R 2 ∈ (evenEntryCodes d).map decodeState := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have prefix := actual_even_prefix k R hk h n hn hanchor hrun d hd hresidue hleading
  change EvenPrefix d (A 6 8) (A 6 9%9) (A 8 8) (A 8 9) at prefix
  have p8 : A 6 8≤8 := by
    rcases prefix with four | ⟨_one,a | b | c | e | f⟩ <;> omega
  have sec := actual_second_trace k R hk h (by omega) p8
  have tr := existingEvenActualTrace k R hk h (by omega)
  change existingEvenTrace A L H at tr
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
  have scalar := second_trace_seed
    d (A 6 8) (A 6 9%9) (A 8 8) (A 8 9)
    (A 3 9) (A 4 9) (A 5 9) (H 3 10) (H 4 10)
    (H 5 10) (H 4 9) (A 6 9) (L 5 10) sec l510 rfl prefix
  change (⟨A 2 8,L 2 8,H 2 8,A 3 9,L 3 9,H 3 10,
    L 4 9,H 4 9,L 5 10,H 5 10⟩ : FourEdgeState) ∈
      (evenEntryCodes d).map decodeState
  rw [first.1,low2,high2,l39,l49]
  exact scalar


private theorem even_final_two_residues
    (d U V W p q r t B C : Nat)
    (_hd : d=1 ∨ d=4)
    (_hUbound : U≤18) (_hVbound : V≤18)
    (_hp : p≤1) (_hq : q≤1) (_hr : r≤1) (_ht : t≤1)
    (_qeq : q=(V+t)/10) (_req : r=(V+p)/10)
    (_teq : t=(W+1)/10) (_last : W=4 ∨ W=13)
    (_sync : (U+q)/10=p) (_normalized : U=d+9*p)
    (_B : B=(V+p)%10+(U+q)%10)
    (_C : C=(W+r)%10+(V+t)%10)
    (_arms : (B=2 ∧ C=5) ∨ (B=7 ∧ C=7)) :
    V%9=(if d=1 then 1 else 3) ∧ W%9=4 := by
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
  have blinear : B+9*q=d+V := by omega
  have relative : B+4=C+d := by omega
  constructor
  · rcases _hd with one | four
    · have C5 : C=5 := by rcases _arms with small | large <;> omega
      have vf : V=1+9*q := by omega
      simp only [if_pos one]
      omega
    · have C7 : C=7 := by rcases _arms with small | large <;> omega
      have vf : V=3+9*q := by omega
      simp only [if_neg (show d≠1 by omega)]
      omega
  · rcases _last with four | thirteen <;> omega


private theorem actual_even_final_two_residues
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0) (d : Nat) (hd : d=1 ∨ d=4)
    (hresidue : cell (fullRow k R 6) 10%9=d) :
    cell (fullRow k R 6) (6+(R 0).length)%9=(if d=1 then 1 else 3) ∧
    cell (fullRow k R 6) (7+(R 0).length)%9=4 := by
  have profile := returning_right_anchored_eighteen_interval_profile
    k R hk h 2 n hn hanchor hrun
  rcases profile.2 with ⟨eProfile,hd0,hd8,_parity,lift⟩
  have zero := lift 0 (by omega)
  have zero_value :
      cell (fullRow k R 6) 10=eProfile+
        9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 11 := by
    simpa only [Nat.add_zero,if_pos (show 0%2=0 by decide)] using zero.2
  have deq : eProfile=d := by rcases hd with one | four <;> omega
  have source_index : 8+2+n=4+(R 0).length+1 := by omega
  have exit_index : 8+2+n+1=4+(R 0).length+2 := by omega
  have endpoint :
      rightHigh k R 6 1=rightLow k R 6 2 ∧
      rightCell k R 6 1=d+9*rightLow k R 6 2 := by
    have at_end := lift n (by omega)
    constructor
    · simpa only [rightHigh,rightLow,source_index,exit_index] using at_end.1
    · simpa only [rightCell,rightLow,source_index,exit_index,
        deq,if_pos heven] using at_end.2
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
  have result := even_final_two_residues
    d (rightCell k R 6 1) (rightCell k R 6 2) (rightCell k R 6 3)
    (rightLow k R 6 2) (rightHigh k R 6 2)
    (rightLow k R 6 3) (rightHigh k R 6 3)
    (rightCell k R 7 2) (rightCell k R 7 3)
    hd (existingFiveAnchorCellBound k R hk h 6 1)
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

theorem returning_even_margin_two_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    ∃ d, (d=1 ∨ d=4) ∧ cell (fullRow k R 6) 10%9=d ∧
      EvenPrefix d (cell (fullRow k R 6) 8) (cell (fullRow k R 6) 9%9)
        (cell (fullRow k R 8) 8) (cell (fullRow k R 8) 9) ∧
      actualFourEdgeState k R 2 ∈ (evenEntryCodes d).map decodeState := by
  let d := cell (fullRow k R 6) 10%9
  have residues := returning_right_anchored_eighteen_interval_start_residue
    k R hk h 2 n hn hanchor hrun
  have hd : d=1 ∨ d=4 := by
    simpa only [if_pos heven] using residues.2
  exact ⟨d,hd,rfl,
    actual_even_prefix k R hk h n hn hanchor hrun d hd rfl hleading,
    actual_even_seed k R hk h n hn hanchor hrun d hd rfl hleading⟩

theorem returning_even_margin_two_terminal_word
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    ∃ d, (d=1 ∨ d=4) ∧
      marginTwoState k R 0 ∈ (evenEntryCodes d).map decodeState ∧
      (∀ i, i≤n+3 → FourEdgeBounded (marginTwoState k R i)) ∧
      (∀ i, i<n+1 →
        FourEdgeStep (marginTwoState k R i) (marginTwoState k R (i+1))
          (if i%2=0 then d else 9-d)) ∧
      FourEdgeStep (marginTwoState k R (n+1)) (marginTwoState k R (n+2))
        (if d=1 then 1 else 3) ∧
      FourEdgeStep (marginTwoState k R (n+2)) (marginTwoState k R (n+3)) 4 ∧
      terminalState (marginTwoState k R (n+3)) := by
  rcases returning_even_margin_two_prefix
    k R hk h n hn hanchor hrun heven hleading with
    ⟨d,hd,hresidue,_prefix,initial⟩
  have suffix := actual_even_final_two_residues
    k R hk h n hn hanchor hrun heven d hd hresidue
  have profile := returning_right_anchored_eighteen_interval_profile
    k R hk h 2 n hn hanchor hrun
  rcases profile.2 with ⟨eProfile,hd0,hd8,_parity,lift⟩
  have zero := lift 0 (by omega)
  have zero_value :
      cell (fullRow k R 6) 10=eProfile+
        9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 11 := by
    simpa only [Nat.add_zero,if_pos (show 0%2=0 by decide)] using zero.2
  have deq : eProfile=d := by rcases hd with one | four <;> omega
  have labels (i : Nat) (hi : i≤n) :
      cell (fullRow k R 6) (8+2+i)%9=(if i%2=0 then d else 9-d) := by
    have value := (lift i hi).2
    rw [deq] at value
    by_cases parity : i%2=0
    · simp only [if_pos parity] at value ⊢
      rcases hd with one | four <;> omega
    · simp only [if_neg parity] at value ⊢
      rcases hd with one | four <;> omega
  have path := returning_phase_six_four_edge_steps k R hk h 2 (n+3) (by omega)
  refine ⟨d,hd,initial,path.1,?_,?_,?_,?_⟩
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

theorem even_entry_first_edges :
    FourEdgeBounded (decodeState 2464) ∧
    FourEdgeBounded (decodeState 128) ∧
    FourEdgeBounded (decodeState 16) ∧
    FourEdgeStep (decodeState 2464) (decodeState 128) 1 ∧
    FourEdgeStep (decodeState 2464) (decodeState 16) 4 := by
  decide

end NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates

#print axioms NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates.returning_even_margin_two_prefix
#print axioms NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates.returning_even_margin_two_terminal_word
#print axioms NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates.even_entry_first_edges
