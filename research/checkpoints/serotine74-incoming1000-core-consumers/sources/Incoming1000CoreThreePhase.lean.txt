import P196.Actual196NongrowthAdjacency.Incoming1000CoreThree
import P196.AllTimePowerResidues.Orbit

/-!
Absolute-time restriction for the surviving physical three-column core.
The complete coefficient sum is converted to the SAME next integer, and
the pre-existing actual196 residue table supplies the clock. No orbit
experiment or new residue-cycle theorem is used.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase
open DecimalDigits DecimalMass DecimalUnboundedMass FoldedDecimal Lychrel196
open Incoming1000NineBoundary Incoming1000CoreThree
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Positional coefficient value modulo9, with no digit bound required. -/
theorem value_mod9_wordSum (q : Nat → Nat) (L : Nat) :
    value q L % 9 = wordSum q L % 9 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have hp : 10 ^ L % 9 = 1 := by
      simpa using P196.OrbitPowerResidues.Arithmetic.power_congr 10 1 9 L (by decide)
    simp only [value, wordSum, Nat.add_mod, Nat.mul_mod, hp,
      Nat.mul_one, Nat.mod_mod, ih]

/-- Both reflected halves, both flank15 columns and the center14 are kept. -/
theorem core_three_wordSum (q : Nat → Nat) (k : Nat)
    (hs : ∀ i, i < 2*k+5 → q i = q (2*k+5-1-i))
    (h0 : q 0 = 1) (hf : q (k+1) = 15) (hz : q (k+2) = 14)
    (h9 : ∀ j, j < k → q (j+1) = 9) :
    wordSum q (2*k+5) = 18*k+46 := by
  have hprefix9 := CarryResponseMass.wordSum_constant_on
    (fun i => q (i+1)) 9 k h9
  have hprefix : wordSum q (k+1) = 1+k*9 := by
    rw [wordSum_shift, h0, hprefix9]
  have hleft : wordSum q (k+2) = 16+k*9 := by
    change wordSum q (k+1) + q (k+1) = _
    rw [hprefix, hf]
    omega
  have htail : wordSum (fun i => q ((k+3)+i)) (k+2) =
      wordSum (reflected q (k+2)) (k+2) := by
    apply wordSum_congr
    intro i hi
    change q ((k+3)+i) = q ((k+2)-1-i)
    have h := hs ((k+3)+i) (by omega)
    have hind : 2*k+5-1-((k+3)+i) = (k+2)-1-i := by omega
    simpa only [hind] using h
  have hfull := wordSum_split q (k+3) (k+2)
  have hwidth : (k+3)+(k+2) = 2*k+5 := by omega
  have hnext : wordSum q (k+3) = wordSum q (k+2) + q (k+2) := rfl
  rw [hwidth, htail, wordSum_reflected, hnext, hz, hleft] at hfull
  omega

/-- The complete row represents the actual next numeric step. -/
theorem canonical_three_core_step_mod9 (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+5))
    (h0 : columnSum d (2*k+5) 0 = 1)
    (hf : columnSum d (2*k+5) (k+1) = 15)
    (hz : columnSum d (2*k+5) (k+2) = 14)
    (h9 : ∀ j, j < k → columnSum d (2*k+5) (j+1) = 9) :
    step n % 9 = 1 := by
  have hsum := core_three_wordSum (columnSum d (2*k+5)) k
    (columnSum_symmetric d (2*k+5)) h0 hf hz h9
  have hm := value_mod9_wordSum (columnSum d (2*k+5)) (2*k+5)
  rw [hsum, show (18*k+46)%9 = 1 by omega] at hm
  have hvalue := step_eq_word_value n d (columnSum d (2*k+5)) (2*k+5)
    hcan (fun _ _ => rfl)
  rw [hvalue]
  exact hm

/-- A direct projection of the EXISTING all-time actual196 residue theorem.
The small-time branch is just t=0, already the required clock phase. -/
theorem orbit196_plus_two_mod9_one_forces_phase_zero (t : Nat)
    (h : orbit 196 (t+2) % 9 = 1) : t%6 = 0 := by
  by_cases ht : 3 ≤ t+2
  · have hr := P196.AllTimePowerResidues.orbit_residue_of_three_le (t+2) ht
    have hp := congrArg (fun n : Nat => n%9) hr
    have hmod : orbit 196 (t+2) % 9 = Agent423.TemporalResidues.phase196 (t+2) % 9 := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] using hp
    have hphase : Agent423.TemporalResidues.phase196 (t+2) % 9 = 1 :=
      hmod.symm.trans h
    have htable : ∀ r : Fin 6,
        Agent423.TemporalResidues.phase196 r.val % 9 = 1 → r.val = 2 := by decide
    have hindex : (t+2)%6 = 2 := htable
      ⟨(t+2)%6, Nat.mod_lt _ (by decide)⟩
      (by simpa only [Agent423.TemporalResidues.phase196, Nat.mod_mod] using hphase)
    omega
  · have ht0 : t = 0 := by omega
    subst t
    decide

/-- The surviving three-column core forces absolute incoming time0 modulo6. -/
theorem actual1961000_core_three_phase (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9) :
    t%6 = 0 := by
  have hcore := actual1961000_core_three t d k hcan hg h0 h1 h2 hpal hk h9
  have hb := actual1961000_nine_boundary t d (2*k+4) hcan hg h0 h1 h2
    hpal k hk (by omega) h9
  let e := extended (columnSum d (2*k+4)) (2*k+4)
  have he : Canonical (step (orbit 196 t)) e (2*k+5) :=
    canonical_next_overflow (orbit 196 t) d (2*k+4) hcan hg
  have hpost : nextColumns (columnSum d (2*k+4)) (2*k+4) =
      columnSum e (2*k+5) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, e]
  have hz : step (step (orbit 196 t)) % 9 = 1 := by
    apply canonical_three_core_step_mod9 (step (orbit 196 t)) e k he
    · rw [← hpost]
      exact hb.2.1
    · rw [← hpost]
      exact hcore.2.2.1
    · rw [← hpost]
      exact hcore.2.2.2.1
    · intro j hj
      rw [← hpost]
      exact h9 j hj
  apply orbit196_plus_two_mod9_one_forces_phase_zero t
  simpa only [show t+2 = (t+1)+1 by omega, orbit] using hz

theorem actual1961000_wrong_core_three_phase_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+4))
    (hg : carry (columnSum d (2*k+4)) (2*k+4) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+4)) (2*k+4)) (2*k+5) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+4)) (2*k+4))
      (2*k+5)) (2*k+5) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+4))
      (2*k+4)) (2*k+5)) (2*k+5)) (2*k+5) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+4)) (2*k+4) (j+1) = 9)
    (hphase : t%6 ≠ 0) : ¬ Palindrome (orbit 196 (t+4)) := by
  intro hp
  exact hphase (actual1961000_core_three_phase t d k hcan hg h0 h1 h2 hp hk h9)

#print axioms value_mod9_wordSum
#print axioms core_three_wordSum
#print axioms canonical_three_core_step_mod9
#print axioms orbit196_plus_two_mod9_one_forces_phase_zero
#print axioms actual1961000_core_three_phase
#print axioms actual1961000_wrong_core_three_phase_excludes_palindrome
end P196.Actual196NongrowthAdjacency.Incoming1000CoreThreePhase

