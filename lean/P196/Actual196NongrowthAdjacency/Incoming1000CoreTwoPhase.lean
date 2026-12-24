import P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo
import P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase

/-!
The two surviving original odd-width cores give distinct necessary absolute
time phases. The whole actual post-growth row is used. The modulo9 bridge
and existing absolute-time actual196 residue table are reused unchanged.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase
open DecimalDigits DecimalMass DecimalUnboundedMass FoldedDecimal Lychrel196
open Incoming1000NineBoundary Incoming1000CoreTwo
open Incoming1000CoreThreePhase (value_mod9_wordSum)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The complete even-width row includes both central labels a and both
reflected exterior halves. No coefficient bound is needed for this sum. -/
theorem core_two_wordSum (q : Nat → Nat) (k a : Nat)
    (hs : ∀ i, i < 2*k+4 → q i = q (2*k+4-1-i))
    (h0 : q 0 = 1) (hc : q (k+1) = a)
    (h9 : ∀ j, j < k → q (j+1) = 9) :
    wordSum q (2*k+4) = 18*k+2*a+2 := by
  have hprefix9 := CarryResponseMass.wordSum_constant_on
    (fun i => q (i+1)) 9 k h9
  have hprefix : wordSum q (k+1) = 1+k*9 := by
    rw [wordSum_shift, h0, hprefix9]
  have hleft : wordSum q (k+2) = 1+k*9+a := by
    change wordSum q (k+1) + q (k+1) = _
    rw [hprefix, hc]
  have htail : wordSum (fun i => q ((k+2)+i)) (k+2) =
      wordSum (reflected q (k+2)) (k+2) := by
    apply wordSum_congr
    intro i hi
    change q ((k+2)+i) = q ((k+2)-1-i)
    have h := hs ((k+2)+i) (by omega)
    have hind : 2*k+4-1-((k+2)+i) = (k+2)-1-i := by omega
    simpa only [hind] using h
  have hfull := wordSum_split q (k+2) (k+2)
  have hwidth : (k+2)+(k+2) = 2*k+4 := by omega
  rw [hwidth, htail, wordSum_reflected, hleft] at hfull
  omega

/-- Exact next numeric residue from this same canonical coefficient row. -/
theorem canonical_two_core_step_mod9 (n : Nat) (d : Nat → Nat) (k a : Nat)
    (hcan : Canonical n d (2*k+4))
    (h0 : columnSum d (2*k+4) 0 = 1)
    (hc : columnSum d (2*k+4) (k+1) = a)
    (h9 : ∀ j, j < k → columnSum d (2*k+4) (j+1) = 9) :
    step n % 9 = (2*a+2)%9 := by
  have hsum := core_two_wordSum (columnSum d (2*k+4)) k a
    (columnSum_symmetric d (2*k+4)) h0 hc h9
  have hm := value_mod9_wordSum (columnSum d (2*k+4)) (2*k+4)
  rw [hsum] at hm
  have hvalue := step_eq_word_value n d (columnSum d (2*k+4)) (2*k+4)
    hcan (fun _ _ => rfl)
  rw [hvalue]
  exact hm.trans (by omega)

/-- Projection of the existing absolute-time table, including t=0 by its
existing initial-residue theorem. No new numeric orbit is computed. -/
theorem orbit196_plus_two_core_phases (t : Nat) :
    (orbit 196 (t+2)%9 = 7 → t%6 = 4) ∧
    (orbit 196 (t+2)%9 = 5 → t%6 = 5) := by
  have hmod : orbit 196 (t+2)%9 = Agent423.TemporalResidues.phase196 (t+2)%9 := by
    by_cases ht : 3 ≤ t+2
    · have hr := P196.AllTimePowerResidues.orbit_residue_of_three_le (t+2) ht
      have hp := congrArg (fun n : Nat => n%9) hr
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] using hp
    · have ht0 : t = 0 := by omega
      subst t
      have hr := P196.AllTimePowerResidues.orbit_residue_of_lt_three 2 (by decide)
      have hp := congrArg (fun n : Nat => n%9) hr
      have hm : orbit 196 2%9 = P196.AllTimePowerResidues.initialResidue 2%9 := by
        simpa only [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] using hp
      exact hm.trans (by decide)
  have htable : ∀ r : Fin 6,
      (Agent423.TemporalResidues.phase196 r.val%9 = 7 → r.val = 0) ∧
      (Agent423.TemporalResidues.phase196 r.val%9 = 5 → r.val = 1) := by decide
  have hi := htable ⟨(t+2)%6, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro h
    have hp : Agent423.TemporalResidues.phase196 (t+2)%9 = 7 := hmod.symm.trans h
    have hi0 : (t+2)%6 = 0 := hi.1
      (by simpa only [Agent423.TemporalResidues.phase196, Nat.mod_mod] using hp)
    omega
  · intro h
    have hp : Agent423.TemporalResidues.phase196 (t+2)%9 = 5 := hmod.symm.trans h
    have hi1 : (t+2)%6 = 1 := hi.2
      (by simpa only [Agent423.TemporalResidues.phase196, Nat.mod_mod] using hp)
    omega

/-- Each original center and actual post pair is tied to its absolute
incoming clock. The original literal1000 and target at t+4 are retained. -/
theorem actual1961000_core_two_phase (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+3))
    (hg : carry (columnSum d (2*k+3)) (2*k+3) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+3)) (2*k+3))
      (2*k+4)) (2*k+4) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+3))
      (2*k+3)) (2*k+4)) (2*k+4)) (2*k+4) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+3)) (2*k+3) (j+1) = 9) :
    k%2 = 1 ∧
      ((t%6 = 4 ∧ columnSum d (2*k+3) (k+1) = 8 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 16) ∨
       (t%6 = 5 ∧ columnSum d (2*k+3) (k+1) = 16 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 15)) := by
  have hcore := actual1961000_core_two t d k hcan hg h0 h1 h2 hpal hk h9
  have hb := actual1961000_nine_boundary t d (2*k+3) hcan hg h0 h1 h2
    hpal k hk (by omega) h9
  let e := extended (columnSum d (2*k+3)) (2*k+3)
  have he : Canonical (step (orbit 196 t)) e (2*k+4) :=
    canonical_next_overflow (orbit 196 t) d (2*k+3) hcan hg
  have hpost : nextColumns (columnSum d (2*k+3)) (2*k+3) =
      columnSum e (2*k+4) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, e]
  have hres : ∀ a, CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k a →
      orbit 196 (t+2)%9 = (2*a+2)%9 := by
    intro a hpair
    have hz : step (step (orbit 196 t))%9 = (2*a+2)%9 := by
      apply canonical_two_core_step_mod9 (step (orbit 196 t)) e k a he
      · rw [← hpost]
        exact hb.2.1
      · rw [← hpost]
        exact hpair.1
      · intro j hj
        rw [← hpost]
        exact h9 j hj
    simpa only [show t+2 = (t+1)+1 by omega, orbit] using hz
  refine ⟨hcore.1, ?_⟩
  rcases hcore.2 with ⟨hx,hpair⟩ | ⟨hx,hpair⟩
  · have hm : orbit 196 (t+2)%9 = 7 := (hres 16 hpair).trans (by decide)
    exact Or.inl ⟨(orbit196_plus_two_core_phases t).1 hm, hx, hpair⟩
  · have hm : orbit 196 (t+2)%9 = 5 := (hres 15 hpair).trans (by decide)
    exact Or.inr ⟨(orbit196_plus_two_core_phases t).2 hm, hx, hpair⟩

/-- All other incoming clock phases exclude the same target palindrome for
this precise original odd-width two-column core configuration. -/
theorem actual1961000_wrong_core_two_phase_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+3))
    (hg : carry (columnSum d (2*k+3)) (2*k+3) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+3)) (2*k+3))
      (2*k+4)) (2*k+4) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+3))
      (2*k+3)) (2*k+4)) (2*k+4)) (2*k+4) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+3)) (2*k+3) (j+1) = 9)
    (hfour : t%6 ≠ 4) (hfive : t%6 ≠ 5) :
    ¬ Palindrome (orbit 196 (t+4)) := by
  intro hp
  have h := actual1961000_core_two_phase t d k hcan hg h0 h1 h2 hp hk h9
  rcases h.2 with ⟨ht,_,_⟩ | ⟨ht,_,_⟩
  · exact hfour ht
  · exact hfive ht

#print axioms core_two_wordSum
#print axioms canonical_two_core_step_mod9
#print axioms orbit196_plus_two_core_phases
#print axioms actual1961000_core_two_phase
#print axioms actual1961000_wrong_core_two_phase_excludes_palindrome
end P196.Actual196NongrowthAdjacency.Incoming1000CoreTwoPhase
