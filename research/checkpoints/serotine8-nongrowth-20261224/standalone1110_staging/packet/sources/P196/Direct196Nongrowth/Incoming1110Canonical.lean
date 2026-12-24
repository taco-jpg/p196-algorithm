import P196.Direct196Nongrowth.Incoming1110RunGuard
import P196.Direct196Nongrowth.Incoming1110LowDouble
import P196.Direct196Nongrowth.OriginalSourceCanonical

/-!
# Physical canonical consumers of the original 1110 run restrictions

Source draft; native verification is pending. The original word represents
the supplied canonical integer. Every later row is its actual successor,
and each width follows from the corresponding physical carry.

These theorems give necessary restrictions when three overflowing steps
lead to a palindromic fourth output. They do not assert that such a history
occurs in the 196 orbit, nor exclude it without additional information.
-/

namespace Direct196Nongrowth.Research1110

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns
  OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The complete conjunction of the proved original-run restrictions,
including the low/low double-run classification. -/
def Incoming1110RunConstraints (r : Nat → Nat) (L : Nat) : Prop :=
  ∀ a b : Nat, MaximalRun r L 9 a b → 0 < a → b < L →
    (((r (a - 1) < 9 ∨ r b < 9) → b ≤ a + 2) ∧
      (b = a + 2 → kap (r (a - 1)) + kap (r b) = 1 →
        r (a - 1) + r b ≤ 18) ∧
      (b = a + 2 → r (a - 1) < 9 → r b < 9 →
        ((r (a - 1) = 0 ∧ r b = 1) ∨
          (r (a - 1) = 1 ∧ r b = 0) ∨
          (1 ≤ r (a - 1) ∧ 1 ≤ r b ∧ r (a - 1) + r b ≤ 9))))

/-- All source-run constraints are necessary for this same canonical
four-step history. No independently realized intermediate word is used. -/
theorem canonical_three_overflows_fourth_palindrome_run_constraints
    (n : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hfirst : carry r L = 1)
    (hsecond : carry (nextColumns r L) (L + 1) = 1)
    (hthird : carry (nextColumns (nextColumns r L) (L + 1)) ((L + 1) + 1) = 1)
    (hpal : Palindrome (orbit n 4)) :
    Incoming1110RunConstraints r L := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) r
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e, he, her⟩ := iterPairs_representation n d r L 1 hcan hrep
  change Canonical (orbit n 1) e (nextWidth r L) at he
  change ∀ i, i < nextWidth r L →
    columnSum e (nextWidth r L) i = nextColumns r L i at her
  have hw : nextWidth r L = L + 1 := by
    simp only [nextWidth, hfirst, Nat.one_ne_zero, if_false]
  rw [hw] at he her
  have hpal' : Palindrome (orbit (orbit n 1) 3) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  have hsource :=
    (canonical_two_overflows_third_palindrome_iff_original
      (orbit n 1) e (nextColumns r L) (L + 1) he her).mp
        ⟨hsecond, hthird, hpal'⟩
  have hguard := incoming1110_run_guard r L ha hfirst hsource
  intro a b hr hal hbr
  obtain ⟨hlength, hmixed⟩ := hguard a b hr hal hbr
  refine ⟨hlength, hmixed, ?_⟩
  intro hdouble hl hh
  exact incoming1110_low_double_guard r L a b ha hfirst hsource
    hr hal hbr hdouble hl hh

/-- The constraints at an actual ordinary clock of the 196 orbit. The
palindrome premise concerns exactly time t+4. -/
theorem actual196_three_overflows_fourth_palindrome_run_constraints
    (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hfirst : carry r L = 1)
    (hsecond : carry (nextColumns r L) (L + 1) = 1)
    (hthird : carry (nextColumns (nextColumns r L) (L + 1)) ((L + 1) + 1) = 1)
    (hpal : Palindrome (orbit 196 (t + 4))) :
    Incoming1110RunConstraints r L := by
  have hpal' : Palindrome (orbit (orbit 196 t) 4) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  exact canonical_three_overflows_fourth_palindrome_run_constraints
    (orbit 196 t) d r L hcan hrep hfirst hsecond hthird hpal'

#print axioms canonical_three_overflows_fourth_palindrome_run_constraints
#print axioms actual196_three_overflows_fourth_palindrome_run_constraints

end Direct196Nongrowth.Research1110
