import P196.Actual196TwoFourteenOuterBoundary
import P196.Actual196FourteenSourceEighteenTerminalReturn

/-!
Add the native R26 boundary exclusion and Root's terminal return to the
unchanged complete outer frame. Only three residual families are retained:
p=0; p=1,z=0,r=1; or p=z=r=c=1 with the genuine refined Sixteen ancestry.
The well-founded conclusion is a reduction to these residuals, not their exclusion.
-/
namespace Actual196TwoFourteenOuterDescent

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterAncestry
open Actual196TwoFourteenEighteenDescent
open Actual196FourteenSourceEighteenNongrowingReturn
open Actual196FourteenSourceEighteenTerminalReturn
open Actual196FourteenSourceEighteenOneGrowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem earlier_fourteen_after_seven
    (t L J : Nat) (hJL : J+3 = L)
    (history : EarlierFourteen (t-7) J) : SixteenStepReturn t L := by
  obtain ⟨e,K,he,hKJ,hK,ht,hless,hsource⟩ := history
  have he' : Canonical (orbit 196 (t-16)) e K := by
    simpa only [Nat.sub_sub] using he
  exact ⟨e,K,he',by omega,hK,by omega,by omega,hsource⟩

theorem seven_step_boundary_condition
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    p = 1 → z = 1 ∨ r = 1 := by
  have hs7 := history.2.2.2.2.2.2.2.2
  have he7 : Canonical (orbit 196 (t-7)) e7 J7 := by
    simpa only [Nat.sub_sub] using hs7.1.1
  exact actual_three_ten_plus_boundary (t-7) J7 p z r a b c n7 e7
    hs7.2.2.1 he7 hs7.2.2.2.2

theorem seven_step_eighteen_terminal_return_or_sixteen
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p = 1) (hzone : z = 1) :
    SixteenStepReturn t L ∨ (r = 1 ∧ c = 1 ∧
      RefinedGrowingResidual (t-7) J7 r ∧ SixteenResidual (t-7) J7) := by
  obtain ⟨_hp,_hL,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩ := history
  obtain ⟨_step1,hJ1,_pref1,_ports1⟩ := hs1
  obtain ⟨_step2,hJ2,_bound2,_ports2,_pref2,_center2⟩ := hs2
  obtain ⟨_step3,hJ3,_bound3,_pref3,_ports3⟩ := hs3
  obtain ⟨_step4,hJ4,_bound4,ports4,_carry4,_pref4,_small46,_small47,_small4⟩ := hs4
  obtain ⟨_step5,hJ5,_bound5,_pref5,_ports5⟩ := hs5
  obtain ⟨_step6,hJ6,_bound6,_pref6,_ports6⟩ := hs6
  obtain ⟨step7,hJ7,bound7,ports7,cases7⟩ := hs7
  have hr : r < 2 := ports4.2.2.1
  have hc : c < 2 := ports7.2.2.1
  have he7 : Canonical (orbit 196 (t-7)) e7 J7 := by
    simpa only [Nat.sub_sub] using step7.1
  have hshape : wordPrefix (columnSum e7 J7) 4 = [12,18,18,2+2*r+9*c] := by
    rcases cases7 with h | h | h | h
    · have hpzero := h.1
      omega
    · have hzzero := h.2.1
      omega
    · have hzzero := h.2.1
      omega
    · exact h.2.2.2.2.1
  rcases actual_twelve_eighteen_earlier_or_terminal_sixteen
    (t-7) J7 r c e7 bound7 hr hc he7 hshape with hreturn | hremaining
  · exact Or.inl (earlier_fourteen_after_seven t L J7 (by omega) hreturn)
  · exact Or.inr hremaining

def BoundaryRemainingOuterCase
    (t J7 p z r c : Nat) : Prop :=
  p = 0 ∨ (p = 1 ∧ z = 0 ∧ r = 1) ∨
    (p = 1 ∧ z = 1 ∧ r = 1 ∧ c = 1 ∧
      RefinedGrowingResidual (t-7) J7 r ∧ SixteenResidual (t-7) J7)

theorem boundary_remaining_preserves_original
    (t J7 p z r c : Nat)
    (history : BoundaryRemainingOuterCase t J7 p z r c) :
    RemainingOuterCase t J7 p z r c := by
  rcases history with hp | ⟨hp,hz,_hr⟩ | ⟨hp,hz,_hr,hc,href,_hsix⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨hp,hz⟩)
  · exact Or.inr (Or.inr ⟨hp,hz,hc,
      refined_growing_residual_preserves_original (t-7) J7 r href⟩)

theorem seven_step_return_or_boundary_remaining
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SixteenStepReturn t L ∨ BoundaryRemainingOuterCase t J7 p z r c := by
  have ports4 := history.2.2.2.2.2.1.2.2.2.1
  have hpbit : p < 2 := ports4.1
  have hzbit : z < 2 := ports4.2.1
  by_cases hpzero : p = 0
  · exact Or.inr (Or.inl hpzero)
  · have hpone : p = 1 := by omega
    by_cases hzzero : z = 0
    · have hb := seven_step_boundary_condition t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpone
      have hrone : r = 1 := by rcases hb with h | h <;> omega
      exact Or.inr (Or.inr (Or.inl ⟨hpone,hzzero,hrone⟩))
    · have hzone : z = 1 := by omega
      rcases seven_step_eighteen_terminal_return_or_sixteen t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpone hzone with hret | hrest
      · exact Or.inl hret
      · exact Or.inr (Or.inr (Or.inr ⟨hpone,hzone,hrest⟩))

def BoundaryRemainingOuterOccurrence (t L : Nat) : Prop :=
  ∃ d, Canonical (orbit 196 t) d L ∧
    ∃ e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7,
      SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      BoundaryRemainingOuterCase t J7 p z r c

theorem boundary_remaining_occurrence_preserves_original
    (t L : Nat) (history : BoundaryRemainingOuterOccurrence t L) :
    RemainingOuterOccurrence t L := by
  obtain ⟨d,hd,e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,
    p,z,r,n0,n4,a,b,c,n7,hframe,hcase⟩ := history
  exact ⟨d,hd,e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,
    p,z,r,n0,n4,a,b,c,n7,hframe,
    boundary_remaining_preserves_original t J7 p z r c hcase⟩

theorem actual_two_fourteen_return_or_boundary_remaining
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    SixteenStepReturn t L ∨ BoundaryRemainingOuterOccurrence t L := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,p,z,r,n0,n4,a,b,c,n7,hframe⟩ :=
    actual_two_fourteen_seven_step_history t L d hL hd hp
  rcases seven_step_return_or_boundary_remaining t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 hframe with hret | hremaining
  · exact Or.inl hret
  · exact Or.inr ⟨d,hd,e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,
      p,z,r,n0,n4,a,b,c,n7,hframe,hremaining⟩

theorem actual_two_fourteen_has_narrower_boundary_remaining
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    ∃ u K, u ≤ t ∧ K ≤ L ∧ BoundaryRemainingOuterOccurrence u K := by
  induction L using Nat.strongRecOn generalizing t d with
  | ind L ih =>
    rcases actual_two_fourteen_return_or_boundary_remaining t L d hL hd hp with hret | hremaining
    · obtain ⟨e,K,he,hKL,hK,_ht,hless,hsource⟩ := hret
      obtain ⟨u,J,hu,hJ,hrest⟩ := ih K hless (t-16) e (by omega) he hsource
      exact ⟨u,J,by omega,by omega,hrest⟩
    · exact ⟨t,L,Nat.le_refl t,Nat.le_refl L,hremaining⟩

theorem no_two_fourteen_of_no_boundary_remaining
    (hclosed : ∀ t L, BoundaryRemainingOuterOccurrence t L → False)
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) : False := by
  obtain ⟨u,K,_hu,_hK,hrest⟩ :=
    actual_two_fourteen_has_narrower_boundary_remaining t L d hL hd hp
  exact hclosed u K hrest

def OuterSixteenOccurrence (t L : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-11)) e K ∧ K+5 = L ∧ 6 ≤ K ∧
    t-11 < t ∧ K < L ∧
    ∃ a b z n, SevenElevenTwelveGrowingPorts (columnSum e K) K a b z n

theorem sixteen_residual_after_seven
    (t L J : Nat) (hJL : J+3 = L)
    (history : SixteenResidual (t-7) J) : OuterSixteenOccurrence t L := by
  obtain ⟨e,K,he,hKJ,hK,ht,hless,a,b,z,n,hports⟩ := history
  have he' : Canonical (orbit 196 (t-11)) e K := by
    simpa only [Nat.sub_sub] using he
  exact ⟨e,K,he',by omega,hK,by omega,by omega,a,b,z,n,hports⟩

#print axioms earlier_fourteen_after_seven
#print axioms seven_step_boundary_condition
#print axioms seven_step_eighteen_terminal_return_or_sixteen
#print axioms boundary_remaining_preserves_original
#print axioms seven_step_return_or_boundary_remaining
#print axioms boundary_remaining_occurrence_preserves_original
#print axioms actual_two_fourteen_return_or_boundary_remaining
#print axioms actual_two_fourteen_has_narrower_boundary_remaining
#print axioms no_two_fourteen_of_no_boundary_remaining
#print axioms sixteen_residual_after_seven

end Actual196TwoFourteenOuterDescent
