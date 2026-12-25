import P196.NeutralNineCap.CompatibleCountFlux

/-!
A genuine three-lap return prevents a nonzero mass-modulo-three stream
from repeating its aggregate two-direction carry totals for two full
adjacent laps. This is a width-independent consequence of the exact
integer gap law, not an equality of full traces or of terminal carries.

The parent CountFlux modules remain pending their official gate.
-/
namespace N228CarryHistory.CountReturn
open N76LiteralBridge N76LiteralBridge.CarryCountCuts N228Construction
open N228CarryHistory.CountFlux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem equal_count_window_sign
    (Q : Nat → List Nat) (hQ : First228 Q) (s : Nat) :
    ∀ n, EqualCountWindow Q s n →
      (0<lapMassGap Q s → 0<lapMassGap Q (s+n)) ∧
      (lapMassGap Q s<0 → lapMassGap Q (s+n)<0) := by
  intro n
  induction n with
  | zero =>
    intro _
    constructor <;> intro h <;> simpa only [Nat.add_zero] using h
  | succ n ih =>
    intro hc
    have hi := ih (fun i h => hc i (by omega))
    have he := first228_lap_mass_gap_step Q hQ (s+n)
    have hh := hc n (by omega)
    unfold lapCountGap at he
    rw [hh] at he
    have hn : s+(n+1)=s+n+1 := by omega
    constructor
    · intro h
      have hp := hi.1 h
      rw [hn]
      omega
    · intro h
      have hp := hi.2 h
      rw [hn]
      omega

private theorem actual_three_gap_sum (Q : Nat → List Nat) (s : Nat) :
    lapMassGap Q s+lapMassGap Q (s+76)+lapMassGap Q (s+152)=0 := by
  have hp : phaseMass Q (s+228)=phaseMass Q s := by
    have hm : (s+228)%228=s%228 := by omega
    simp only [phaseMass,hm]
  have h0 : s+76+76=s+152 := by omega
  have h1 : s+152+76=s+228 := by omega
  simp only [lapMassGap,h0,h1,hp]
  omega

private theorem equal_two_laps_gap_zero
    (Q : Nat → List Nat) (hQ : First228 Q) (s : Nat)
    (hc : EqualCountWindow Q s 152) : lapMassGap Q s=0 := by
  have h76 := equal_count_window_sign Q hQ s 76
    (fun i hi => hc i (by omega))
  have h152 := equal_count_window_sign Q hQ s 152 hc
  have hsum := actual_three_gap_sum Q s
  by_cases hz : lapMassGap Q s=0
  · exact hz
  · by_cases hp : 0<lapMassGap Q s
    · have h1 := h76.1 hp
      have h2 := h152.1 hp
      omega
    · have hn : lapMassGap Q s<0 := by omega
      have h1 := h76.2 hn
      have h2 := h152.2 hn
      omega

private theorem triple_full_lap_to_two
    (Q : Nat → List Nat) (s : Nat)
    (hc : TripleEqualCountWindow Q s 76) :
    EqualCountWindow Q s 152 := by
  intro i hi
  by_cases hsmall : i<76
  · exact (hc i hsmall).1
  · let j := i-76
    have hj : j<76 := by dsimp [j]; omega
    have ha : s+i+76=s+j+152 := by dsimp [j]; omega
    have hb : s+i=s+j+76 := by dsimp [j]; omega
    rw [ha,hb]
    exact (hc j hj).2.trans (hc j hj).1.symm

/-- Two complete equal-count laps force the actual root mass into the
modulo-three class excluded by exact ordinary196 entry. No width bound
or temporal period76 of the words is assumed. -/
theorem first228_equal_two_laps_count_mass_three
    (Q : Nat → List Nat) (hQ : First228 Q) (s : Nat)
    (hc : EqualCountWindow Q s 152) : (Q 0).sum%3=0 := by
  by_cases hm : (Q 0).sum%3=0
  · exact hm
  · have hz := equal_two_laps_gap_zero Q hQ s hc
    have hr := first228_nonthree_lap_gap_residue Q hQ hm s
    rcases hr with hr|hr <;> omega

/-- Agreement of all three phase-matched aggregate totals over one full
76-edge lap supplies exactly the required two-lap window. -/
theorem first228_triple_full_lap_count_mass_three
    (Q : Nat → List Nat) (hQ : First228 Q) (s : Nat)
    (hc : TripleEqualCountWindow Q s 76) : (Q 0).sum%3=0 :=
  first228_equal_two_laps_count_mass_three Q hQ s
    (triple_full_lap_to_two Q s hc)

theorem first228_nonthree_two_laps_count_mismatch
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (s : Nat) :
    ∃ i, i<152 ∧ phaseCount Q (s+i+76)≠phaseCount Q (s+i) := by
  classical
  by_cases hh : ∃ i, i<152 ∧
      phaseCount Q (s+i+76)≠phaseCount Q (s+i)
  · exact hh
  · have hc : EqualCountWindow Q s 152 := by
      intro i hi
      by_cases he : phaseCount Q (s+i+76)=phaseCount Q (s+i)
      · exact he
      · exact False.elim (hh ⟨i,hi,he⟩)
    exact False.elim (hm (first228_equal_two_laps_count_mass_three Q hQ s hc))

theorem first228_nonthree_triple_full_lap_count_mismatch
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (s : Nat) :
    ∃ i, i<76 ∧
      (phaseCount Q (s+i+76)≠phaseCount Q (s+i) ∨
       phaseCount Q (s+i+152)≠phaseCount Q (s+i)) := by
  classical
  by_cases hh : ∃ i, i<76 ∧
      (phaseCount Q (s+i+76)≠phaseCount Q (s+i) ∨
       phaseCount Q (s+i+152)≠phaseCount Q (s+i))
  · exact hh
  · have hc : TripleEqualCountWindow Q s 76 := by
      intro i hi
      constructor
      · by_cases he : phaseCount Q (s+i+76)=phaseCount Q (s+i)
        · exact he
        · exact False.elim (hh ⟨i,hi,Or.inl he⟩)
      · by_cases he : phaseCount Q (s+i+152)=phaseCount Q (s+i)
        · exact he
        · exact False.elim (hh ⟨i,hi,Or.inr he⟩)
    exact False.elim
      (hm (first228_triple_full_lap_count_mass_three Q hQ s hc))

end N228CarryHistory.CountReturn

namespace NeutralNineCompatiblePair.CountReturn
open N76LiteralBridge.CarryCountCuts NeutralNineLeftCharge
open N228CarryHistory.CountFlux N228CarryHistory.CountReturn
open NeutralNineCompatiblePair.CountFlux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The same-carry compatible pair keeps the full root mass explicit.
Aggregate equality forces mass modulo3, not equality of the cap words. -/
theorem compatible_full_lap_counts_force_mass_three
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R) (s : Nat)
    (hc : TripleEqualFreeCountWindow P R s 76) :
    (joined P R 0).sum%3=0 := by
  have hfull := first228_of_compatible_caps P R hL hR
    (NeutralNineCap.returning_neutral_rows_nonempty
      (fun t => leftCarry (P t) t) R hR)
  apply first228_triple_full_lap_count_mass_three (joined P R) hfull s
  intro i hi
  constructor
  · simpa only [compatible_free_count_eq_joined P R hL hR] using
      congrArg (fun z : Int => z+4) (hc i hi).1
  · simpa only [compatible_free_count_eq_joined P R hL hR] using
      congrArg (fun z : Int => z+4) (hc i hi).2

/-- A width-independent two-lap aggregate obstruction for an EXACT196
entry, with the SAME actual carry and both arbitrary finite caps. -/
theorem seed196_compatible_two_lap_count_obstruction
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (a k entry s : Nat)
    (he : N76CycleLift.seed (joined P R) a k=Lychrel196.orbit 196 entry) :
    ∃ i, i<152 ∧ freeCapCount P R (s+i+76)≠freeCapCount P R (s+i) := by
  have hm : (joined P R 0).sum%3≠0 := by
    intro hz
    exact N152SeedReachability.seed_orbits_disjoint196_of_mass
      (joined P R) a k 0 entry hz he
  have hfull := first228_of_compatible_caps P R hL hR
    (NeutralNineCap.returning_neutral_rows_nonempty
      (fun t => leftCarry (P t) t) R hR)
  obtain ⟨i,hi,hd⟩ :=
    first228_nonthree_two_laps_count_mismatch (joined P R) hfull hm s
  refine ⟨i,hi,?_⟩
  intro hh
  apply hd
  simpa only [compatible_free_count_eq_joined P R hL hR] using
    congrArg (fun z : Int => z+4) hh

/-- Every complete phase window contains a difference among the THREE
actual free-cap aggregate totals. Boundary carry periodicity alone is
not the premise, and the theorem imposes no free-width upper bound. -/
theorem seed196_compatible_full_lap_count_obstruction
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (a k entry s : Nat)
    (he : N76CycleLift.seed (joined P R) a k=Lychrel196.orbit 196 entry) :
    ∃ i, i<76 ∧
      (freeCapCount P R (s+i+76)≠freeCapCount P R (s+i) ∨
       freeCapCount P R (s+i+152)≠freeCapCount P R (s+i)) := by
  have hm : (joined P R 0).sum%3≠0 := by
    intro hz
    exact N152SeedReachability.seed_orbits_disjoint196_of_mass
      (joined P R) a k 0 entry hz he
  have hfull := first228_of_compatible_caps P R hL hR
    (NeutralNineCap.returning_neutral_rows_nonempty
      (fun t => leftCarry (P t) t) R hR)
  obtain ⟨i,hi,hd⟩ :=
    first228_nonthree_triple_full_lap_count_mismatch
      (joined P R) hfull hm s
  refine ⟨i,hi,?_⟩
  rcases hd with hd|hd
  · left
    intro hh
    apply hd
    simpa only [compatible_free_count_eq_joined P R hL hR] using
      congrArg (fun z : Int => z+4) hh
  · right
    intro hh
    apply hd
    simpa only [compatible_free_count_eq_joined P R hL hR] using
      congrArg (fun z : Int => z+4) hh

end NeutralNineCompatiblePair.CountReturn

#print axioms N228CarryHistory.CountReturn.first228_equal_two_laps_count_mass_three
#print axioms N228CarryHistory.CountReturn.first228_triple_full_lap_count_mass_three
#print axioms N228CarryHistory.CountReturn.first228_nonthree_two_laps_count_mismatch
#print axioms N228CarryHistory.CountReturn.first228_nonthree_triple_full_lap_count_mismatch
#print axioms NeutralNineCompatiblePair.CountReturn.compatible_full_lap_counts_force_mass_three
#print axioms NeutralNineCompatiblePair.CountReturn.seed196_compatible_two_lap_count_obstruction
#print axioms NeutralNineCompatiblePair.CountReturn.seed196_compatible_full_lap_count_obstruction
