import P196.SeamPeriod76.LiteralCheckerBridge.CarryCountCuts
import P196.ThreeLapSeamCycles.CycleLift.PhysicalMass

/-!
Adjacent original laps obey an exact carry-count flux law. Every quantity
below comes from the same actual First228 rows and both normalizations.
The ordinary finite carry-count decoder is pre-existing mathematics; here
the phase offsets cancel between the actual 76-separated rows.

A nonzero full-root mass modulo 3 forces an aggregate-count difference in
every sufficiently long window relative to the physical word width.
No terminal-carry periodicity or equality of internal traces is assumed.
-/
namespace N228CarryHistory.CountFlux
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.CarryCountCuts N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def lapMassGap (Q : Nat → List Nat) (t : Nat) : Int :=
  phaseMass Q (t+76)-phaseMass Q t

def lapCountGap (Q : Nat → List Nat) (t : Nat) : Int :=
  phaseCount Q (t+76)-phaseCount Q t

/-- Equality of the two-stream outgoing totals, not of the terminal bits
or of either complete internal trace. Both totals use actual rows. -/
def EqualCountWindow (Q : Nat → List Nat) (s n : Nat) : Prop :=
  ∀ i, i<n → phaseCount Q (s+i+76)=phaseCount Q (s+i)

/-- All three actual phase-matched aggregate counts agree. The final
lap comparison uses the same literal 228-periodic indexing. -/
def TripleEqualCountWindow (Q : Nat → List Nat) (s n : Nat) : Prop :=
  ∀ i, i<n →
    phaseCount Q (s+i+76)=phaseCount Q (s+i) ∧
    phaseCount Q (s+i+152)=phaseCount Q (s+i)

private theorem actual_accept (Q : Nat → List Nat) (hQ : First228 Q)
    (t : Nat) :
    Accept (tableFrame (t%76)) (Q (t%228)) (Q ((t+1)%228)) := by
  have ht : t%228<228 := Nat.mod_lt _ (by decide)
  have ha := (literal_first228_iff_original Q).mpr hQ (t%228) ht
  have hp : (t%228)%76=t%76 := by omega
  have hn : (t%228+1)%228=(t+1)%228 := by omega
  simpa only [Nat.mod_mod,hp,hn] using ha

/-- Existing accepted-width transport, extended around the actual return. -/
theorem first228_width_constant (Q : Nat → List Nat) (hQ : First228 Q)
    (t : Nat) : (Q (t%228)).length=(Q 0).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : t%76<76 := Nat.mod_lt _ (by decide)
    have ha := (table_accept_iff_original (t%76) hp _ _).mp
      (actual_accept Q hQ t)
    have hw := N76Construction.accepted_width_eq (t%76) (by omega) _ _ ha
    exact hw.trans ih

private theorem exact_mass_all (Q : Nat → List Nat) (hQ : First228 Q)
    (t : Nat) :
    phaseMass Q (t+1)+9*phaseCount Q t=
      2*phaseMass Q t+phaseOffset t := by
  have ht : t%228<228 := Nat.mod_lt _ (by decide)
  have he := first228_exact_mass Q hQ (t%228) ht
  have hp : (t%228)%76=t%76 := by omega
  have hn : (t%228+1)%228=(t+1)%228 := by omega
  simpa only [phaseMass,phaseCount,phaseOffset,Nat.mod_mod,hp,hn] using he

/-- Exact integer law; the common actual phase offset cancels. -/
theorem first228_lap_mass_gap_step (Q : Nat → List Nat) (hQ : First228 Q)
    (t : Nat) :
    lapMassGap Q (t+1)+9*lapCountGap Q t=2*lapMassGap Q t := by
  have h0 := exact_mass_all Q hQ t
  have h1 := exact_mass_all Q hQ (t+76)
  have hp : (t+76)%76=t%76 := by omega
  have hn : t+76+1=t+1+76 := by omega
  simp only [phaseOffset,hp] at h0 h1
  rw [hn] at h1
  unfold lapMassGap lapCountGap
  omega

/-- The genuine three-lap root residue forces a nonzero mass gap at
every actual phase, not only at the three roots. -/
theorem first228_nonthree_lap_gap_residue
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (t : Nat) :
    lapMassGap Q t%9=3 ∨ lapMassGap Q t%9=6 := by
  induction t with
  | zero =>
    have hr := first228_root_relations Q hQ
    change (((Q 76).sum:Int)-((Q 0).sum:Int))%9=3 ∨
      (((Q 76).sum:Int)-((Q 0).sum:Int))%9=6
    omega
  | succ t ih =>
    have he := first228_lap_mass_gap_step Q hQ t
    rcases ih with hi|hi <;> omega

private theorem equal_count_growth
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (s : Nat) :
    ∀ n, EqualCountWindow Q s n →
      3*(2:Int)^n≤lapMassGap Q (s+n) ∨
      lapMassGap Q (s+n)≤ -(3*(2:Int)^n) := by
  intro n
  induction n with
  | zero =>
    intro _
    have hg := first228_nonthree_lap_gap_residue Q hQ hm s
    simp only [Nat.add_zero,Int.pow_zero,Int.mul_one]
    omega
  | succ n ih =>
    intro hc
    have hp := ih (fun i hi => hc i (by omega))
    have he := first228_lap_mass_gap_step Q hQ (s+n)
    have hh := hc n (by omega)
    unfold lapCountGap at he
    rw [hh] at he
    have hn : s+(n+1)=s+n+1 := by omega
    simp only [hn,Int.pow_succ]
    rcases hp with hp|hp
    · left
      omega
    · right
      omega

/-- A common actual mass interval supplies a quantitative count-window
obstruction. This form allows a fixed neutral collar to be removed. -/
theorem first228_equal_count_window_mass_span
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (lo : Int) (w s n : Nat)
    (hb : ∀ t, lo≤phaseMass Q t ∧ phaseMass Q t≤lo+18*(w:Int))
    (hc : EqualCountWindow Q s n) :
    (2:Int)^n≤6*(w:Int) := by
  have hg := equal_count_growth Q hQ hm s n hc
  have h0 := hb (s+n)
  have h1 := hb (s+n+76)
  unfold lapMassGap at hg
  rcases hg with hg|hg <;> omega


private theorem triple_pair_windows (Q : Nat → List Nat) (s n : Nat)
    (hc : TripleEqualCountWindow Q s n) :
    EqualCountWindow Q s n ∧ EqualCountWindow Q (s+76) n ∧
      EqualCountWindow Q (s+152) n := by
  refine ⟨fun i hi => (hc i hi).1,?_,?_⟩
  · intro i hi
    have h0 := (hc i hi).1
    have h1 := (hc i hi).2
    have ha : s+76+i+76=s+i+152 := by omega
    have hb : s+76+i=s+i+76 := by omega
    simpa only [ha,hb] using h1.trans h0.symm
  · intro i hi
    have h0 := (hc i hi).2
    have hp : phaseCount Q (s+i+228)=phaseCount Q (s+i) := by
      have h228 : (s+i+228)%228=(s+i)%228 := by omega
      have h76 : (s+i+228)%76=(s+i)%76 := by omega
      simp only [phaseCount,h228,h76]
    have ha : s+152+i+76=s+i+228 := by omega
    have hb : s+152+i=s+i+152 := by omega
    simpa only [ha,hb] using hp.trans h0.symm

/-- Three distinct, congruent-modulo3 masses have range at least6.
Common aggregate counts double all their pairwise gaps, improving the
pair-window width budget from6*w to3*w. -/
theorem first228_triple_count_window_mass_span
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (lo : Int) (w s n : Nat)
    (hb : ∀ t, lo≤phaseMass Q t ∧ phaseMass Q t≤lo+18*(w:Int))
    (hc : TripleEqualCountWindow Q s n) :
    (2:Int)^n≤3*(w:Int) := by
  obtain ⟨h01,h12,h20⟩ := triple_pair_windows Q s n hc
  have hg0 := equal_count_growth Q hQ hm s n h01
  have hg1 := equal_count_growth Q hQ hm (s+76) n h12
  have hg2 := equal_count_growth Q hQ hm (s+152) n h20
  have h0 := hb (s+n)
  have h1 := hb (s+n+76)
  have h2 := hb (s+n+152)
  have ha : s+76+n=s+n+76 := by omega
  have hb' : s+76+n+76=s+n+152 := by omega
  have hc' : s+152+n=s+n+152 := by omega
  have hd : phaseMass Q (s+152+n+76)=phaseMass Q (s+n) := by
    have hp : (s+152+n+76)%228=(s+n)%228 := by omega
    simp only [phaseMass,hp]
  unfold lapMassGap at hg0 hg1 hg2
  rw [hb',ha] at hg1
  rw [hd,hc'] at hg2
  rcases hg0 with hg0|hg0 <;>
    rcases hg1 with hg1|hg1 <;>
    rcases hg2 with hg2|hg2 <;> omega

theorem bounded_sum_le_eighteen (A : List Nat) :
    (∀ a∈A, a≤18) → A.sum≤18*A.length := by
  induction A with
  | nil =>
    intro _
    simp
  | cons a A ih =>
    intro hb
    have ha := hb a (by simp)
    have hA : ∀ b∈A, b≤18 := by
      intro b hmem
      exact hb b (List.mem_cons_of_mem a hmem)
    have hs := ih hA
    simp only [List.sum_cons,List.length_cons]
    omega

/-- Equal aggregate carry totals cannot persist past the width budget
when the full original root mass is nonzero modulo3. -/
theorem first228_equal_count_window_width_bound
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (s n : Nat)
    (hc : EqualCountWindow Q s n) :
    (2:Int)^n≤6*((Q 0).length:Int) := by
  apply first228_equal_count_window_mass_span Q hQ hm 0 (Q 0).length s n
  · intro t
    have hb := first228_seams_bounded Q hQ (t%228)
      (Nat.mod_lt _ (by decide))
    have hs := bounded_sum_le_eighteen (Q (t%228)) hb
    rw [first228_width_constant Q hQ t] at hs
    unfold phaseMass
    omega
  · exact hc

/-- This conclusion concerns the SUM of both internal outgoing streams.
It is stronger than merely observing a mismatch somewhere in a trace. -/
theorem first228_small_width_count_mismatch
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (s n : Nat)
    (hw : 6*((Q 0).length:Int)<(2:Int)^n) :
    ∃ i, i<n ∧ phaseCount Q (s+i+76)≠phaseCount Q (s+i) := by
  classical
  by_cases hh : ∃ i, i<n ∧ phaseCount Q (s+i+76)≠phaseCount Q (s+i)
  · exact hh
  · have hc : EqualCountWindow Q s n := by
      intro i hi
      by_cases he : phaseCount Q (s+i+76)=phaseCount Q (s+i)
      · exact he
      · exact False.elim (hh ⟨i,hi,he⟩)
    have hb := first228_equal_count_window_width_bound Q hQ hm s n hc
    omega


/-- The sharper width budget requires agreement of all THREE aggregate
counts, rather than just one adjacent-lap pair. -/
theorem first228_triple_count_window_width_bound
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (s n : Nat)
    (hc : TripleEqualCountWindow Q s n) :
    (2:Int)^n≤3*((Q 0).length:Int) := by
  apply first228_triple_count_window_mass_span Q hQ hm 0 (Q 0).length s n
  · intro t
    have hb := first228_seams_bounded Q hQ (t%228)
      (Nat.mod_lt _ (by decide))
    have hs := bounded_sum_le_eighteen (Q (t%228)) hb
    rw [first228_width_constant Q hQ t] at hs
    unfold phaseMass
    omega
  · exact hc

/-- At least one of the two comparisons against the first lap must
differ inside every window that exceeds the three-lap width budget. -/
theorem first228_small_width_triple_count_mismatch
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (s n : Nat)
    (hw : 3*((Q 0).length:Int)<(2:Int)^n) :
    ∃ i, i<n ∧
      (phaseCount Q (s+i+76)≠phaseCount Q (s+i) ∨
       phaseCount Q (s+i+152)≠phaseCount Q (s+i)) := by
  classical
  by_cases hh : ∃ i, i<n ∧
      (phaseCount Q (s+i+76)≠phaseCount Q (s+i) ∨
       phaseCount Q (s+i+152)≠phaseCount Q (s+i))
  · exact hh
  · have hc : TripleEqualCountWindow Q s n := by
      intro i hi
      constructor
      · by_cases he : phaseCount Q (s+i+76)=phaseCount Q (s+i)
        · exact he
        · exact False.elim (hh ⟨i,hi,Or.inl he⟩)
      · by_cases he : phaseCount Q (s+i+152)=phaseCount Q (s+i)
        · exact he
        · exact False.elim (hh ⟨i,hi,Or.inr he⟩)
    have hb := first228_triple_count_window_width_bound Q hQ hm s n hc
    omega

#print axioms first228_lap_mass_gap_step
#print axioms first228_nonthree_lap_gap_residue
#print axioms first228_equal_count_window_mass_span
#print axioms first228_equal_count_window_width_bound
#print axioms first228_small_width_count_mismatch
#print axioms first228_triple_count_window_mass_span
#print axioms first228_triple_count_window_width_bound
#print axioms first228_small_width_triple_count_mismatch
end N228CarryHistory.CountFlux
