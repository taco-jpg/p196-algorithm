import P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary
import P196.Agent315Orbit196Residues.Orbit196Mod3
import P196.Drafts.D20261014CollisionMassCarryResponseMass.CarryResponseMass

/-!
The exact single-center boundary configuration is impossible in an actual196
incoming1000 history ending in a palindrome. The complete physical row forces
zero residue modulo3 at the SAME next numeric iterate. The existing actual196
invariant excludes it. No first-hit hypothesis or independent realization.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1000NineExclusion
open DecimalDigits DecimalMass DecimalUnboundedMass FoldedDecimal Lychrel196
open Incoming1000NineBoundary
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Coefficients need not be decimal digits. -/
theorem value_mod3_wordSum (q : Nat → Nat) (L : Nat) :
    value q L % 3 = wordSum q L % 3 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have hp : 10 ^ L % 3 = 1 := by
      clear ih
      induction L with
      | zero => rfl
      | succ m hm =>
        rw [Nat.pow_succ, Nat.mul_mod, hm]
        rfl
    simp only [value, wordSum, Nat.add_mod, Nat.mul_mod, hp,
      Nat.mul_one, Nat.mod_mod, ih]

/-- The full original row, including both exterior columns and the center,
has coefficient sum18(k+1). The right half is the actual reflected left half. -/
theorem single_center_wordSum (q : Nat → Nat) (k : Nat)
    (hs : ∀ i, i < 2*k+3 → q i = q (2*k+3-1-i))
    (h0 : q 0 = 1) (hc : q (k+1) = 16)
    (h9 : ∀ j, j < k → q (j+1) = 9) :
    wordSum q (2*k+3) = 18 * (k+1) := by
  have hprefix9 := CarryResponseMass.wordSum_constant_on
    (fun i => q (i+1)) 9 k h9
  have hprefix : wordSum q (k+1) = 1 + k * 9 := by
    rw [wordSum_shift, h0, hprefix9]
  have htail : wordSum (fun i => q ((k+2)+i)) (k+1) =
      wordSum (reflected q (k+1)) (k+1) := by
    apply wordSum_congr
    intro i hi
    change q ((k+2)+i) = q ((k+1)-1-i)
    have h := hs ((k+2)+i) (by omega)
    have hind : 2*k+3-1-((k+2)+i) = (k+1)-1-i := by omega
    simpa only [hind] using h
  have hfull := wordSum_split q (k+2) (k+1)
  have hwidth : (k+2)+(k+1) = 2*k+3 := by omega
  have hnext : wordSum q (k+2) = wordSum q (k+1) + q (k+1) := rfl
  rw [hwidth, htail, wordSum_reflected, hnext, hc, hprefix] at hfull
  omega

/-- The represented next integer is the value of this same coefficient row. -/
theorem canonical_single_center_step_mod3 (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+3))
    (h0 : columnSum d (2*k+3) 0 = 1)
    (hc : columnSum d (2*k+3) (k+1) = 16)
    (h9 : ∀ j, j < k → columnSum d (2*k+3) (j+1) = 9) :
    step n % 3 = 0 := by
  have hsum := single_center_wordSum (columnSum d (2*k+3)) k
    (columnSum_symmetric d (2*k+3)) h0 hc h9
  have hm := value_mod3_wordSum (columnSum d (2*k+3)) (2*k+3)
  rw [hsum] at hm
  have hz : (18 * (k+1)) % 3 = 0 := by omega
  rw [hz] at hm
  have hvalue := step_eq_word_value n d (columnSum d (2*k+3)) (2*k+3)
    hcan (fun _ _ => rfl)
  rw [hvalue]
  exact hm

/-- The original1000 history ending in a palindrome forces zero residue
at its second numeric iterate when the post-row has one nine-framed center. -/
theorem canonical1000_single_center_mod3 (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+2))
    (hg : carry (columnSum d (2*k+2)) (2*k+2) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+2)) (2*k+2)) (2*k+3) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+2)) (2*k+2))
      (2*k+3)) (2*k+3) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+2))
      (2*k+2)) (2*k+3)) (2*k+3)) (2*k+3) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+2)) (2*k+2) (j+1) = 9) :
    step (step n) % 3 = 0 := by
  have hb := canonical1000_nine_boundary n d (2*k+2) hcan hg h0 h1 h2
    hpal k hk (by omega) h9
  have hc := canonical1000_nine_single_center n d k hcan hg h0 h1 h2 hpal hk h9
  let e := extended (columnSum d (2*k+2)) (2*k+2)
  have he : Canonical (step n) e (2*k+3) :=
    canonical_next_overflow n d (2*k+2) hcan hg
  have hpost : nextColumns (columnSum d (2*k+2)) (2*k+2) =
      columnSum e (2*k+3) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false, e]
  apply canonical_single_center_step_mod3 (step n) e k he
  · rw [← hpost]
    exact hb.2.1
  · rw [← hpost]
    exact hc.2
  · intro j hj
    rw [← hpost]
    exact h9 j hj

/-- A genuine actual196 exclusion. The original run is constrained before
the hypothetical fourth-output palindrome; the contradiction is at t+2. -/
theorem actual1961000_single_center_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+2))
    (hg : carry (columnSum d (2*k+2)) (2*k+2) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+2)) (2*k+2)) (2*k+3) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+2)) (2*k+2))
      (2*k+3)) (2*k+3) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+2))
      (2*k+2)) (2*k+3)) (2*k+3)) (2*k+3) = 0)
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+2)) (2*k+2) (j+1) = 9) :
    ¬ Palindrome (orbit 196 (t+4)) := by
  intro hpal
  have hp : Palindrome (step (step (step (step (orbit 196 t))))) := by
    simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal
  have hm := canonical1000_single_center_mod3 (orbit 196 t) d k hcan hg
    h0 h1 h2 hp hk h9
  have hzero : orbit 196 (t+2) % 3 = 0 := by
    simpa only [show t+2 = (t+1)+1 by omega, orbit] using hm
  exact Agent315.TemporalColumn99.orbit196_mod3_ne_zero (t+2) hzero

#print axioms value_mod3_wordSum
#print axioms single_center_wordSum
#print axioms canonical_single_center_step_mod3
#print axioms canonical1000_single_center_mod3
#print axioms actual1961000_single_center_excludes_palindrome
end P196.Actual196NongrowthAdjacency.Incoming1000NineExclusion
