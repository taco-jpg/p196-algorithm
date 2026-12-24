import P196.Actual196NongrowthAdjacency.IncomingNineParity
import P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary

/-! Combine the original-growth parity pullback with the SAME-history
two-layer boundary theorem. No independent predecessor is substituted. -/
namespace P196.Actual196NongrowthAdjacency.Incoming1000NineParity
open DecimalDigits FoldedDecimal Lychrel196
open IncomingNineParity Incoming1000NineBoundary
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem original_center_parity (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+2) q) (hg : carry q (2*k+2) = 1)
    (hq0 : q 0 = 10)
    (h9 : ∀ j, j < k → nextColumns q (2*k+2) (j+1) = 9)
    (hc : nextColumns q (2*k+2) (k+1) = 16) : k%2 = 1 := by
  have houter : nextColumns q (2*k+2) 0 = 1 := by
    have h := next_column_overflow_outer q (2*k+2) ha.1 hg
    have hc1 : carry q 1 = 1 := by
      change (q 0 + 0)/10 = 1
      rw [hq0]
      decide
    rw [hq0, hc1] at h
    omega
  apply midpoint_sixteen_forces_odd q k ha hg houter ?_ hc
  intro i hi hik
  have h := h9 (i-1) (by omega)
  have hidx : i-1+1 = i := by omega
  simpa only [hidx] using h

theorem incoming1000_nine_single_center_odd (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+2) q) (hg : carry q (2*k+2) = 1)
    (h0 : carry (nextColumns q (2*k+2)) (2*k+3) = 0)
    (h1 : carry (nextColumns (nextColumns q (2*k+2)) (2*k+3)) (2*k+3) = 0)
    (hsmall : ∀ i, i < 2*k+3 → nextColumns
      (nextColumns (nextColumns q (2*k+2)) (2*k+3)) (2*k+3) i ≤ 9)
    (hk : 0 < k) (h9 : ∀ j, j < k → nextColumns q (2*k+2) (j+1) = 9) :
    k%2 = 1 := by
  obtain ⟨hq0,hc⟩ := incoming1000_nine_single_center q k ha hg h0 h1 hsmall hk h9
  exact original_center_parity q k ha hg hq0 h9 hc

theorem canonical1000_nine_single_center_odd (n : Nat) (d : Nat → Nat) (k : Nat)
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
    k%2 = 1 := by
  obtain ⟨hq0,hc⟩ := canonical1000_nine_single_center n d k hcan hg h0 h1 h2 hpal hk h9
  exact original_center_parity (columnSum d (2*k+2)) k
    (NormalizationBridge.canonical_admissible n d (2*k+2) hcan) hg hq0 h9 hc

theorem actual1961000_nine_single_center_odd (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+2))
    (hg : carry (columnSum d (2*k+2)) (2*k+2) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+2)) (2*k+2)) (2*k+3) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+2)) (2*k+2))
      (2*k+3)) (2*k+3) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+2))
      (2*k+2)) (2*k+3)) (2*k+3)) (2*k+3) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+2)) (2*k+2) (j+1) = 9) :
    k%2 = 1 := by
  apply canonical1000_nine_single_center_odd (orbit 196 t) d k
    hcan hg h0 h1 h2 ?_ hk h9
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

/-- Even positive runs exclude the fourth-output palindrome on this SAME
actual1961000 history, uniformly in width and time. -/
theorem actual1961000_even_nines_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+2))
    (hg : carry (columnSum d (2*k+2)) (2*k+2) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+2)) (2*k+2)) (2*k+3) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+2)) (2*k+2))
      (2*k+3)) (2*k+3) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+2))
      (2*k+2)) (2*k+3)) (2*k+3)) (2*k+3) = 0)
    (hk : 0 < k) (heven : k%2 = 0)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+2)) (2*k+2) (j+1) = 9) :
    ¬ Palindrome (orbit 196 (t+4)) := by
  intro hp
  have h := actual1961000_nine_single_center_odd t d k hcan hg h0 h1 h2 hp hk h9
  omega

#print axioms incoming1000_nine_single_center_odd
#print axioms canonical1000_nine_single_center_odd
#print axioms actual1961000_nine_single_center_odd
#print axioms actual1961000_even_nines_excludes_palindrome
end P196.Actual196NongrowthAdjacency.Incoming1000NineParity

