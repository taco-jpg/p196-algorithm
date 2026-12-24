import P196.Actual196NongrowthAdjacency.IncomingNineParity
import P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary
import P196.Actual196NongrowthAdjacency.FullWordPath

/-! Maximal positive exterior nine runs have odd length in the SAME
incoming1000 palindrome history, for any untouched core width or parity. -/
namespace P196.Actual196NongrowthAdjacency.Incoming1000MaximalNine
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open IncomingNineParity Incoming1000NineBoundary FullWordPath
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem emission_one_le_eleven (p x c : Nat) (hp : OneClass p)
    (hx : x < 19) (hc : c < 2) : emission p x c ≤ 11 := by
  have ht : ∀ x : Fin 19, ∀ c : Fin 2,
      emission 1 x.val c.val ≤ 11 ∧ emission 10 x.val c.val ≤ 11 := by decide
  rcases hp with rfl | rfl
  · exact (ht ⟨x,hx⟩ ⟨c,hc⟩).1
  · exact (ht ⟨x,hx⟩ ⟨c,hc⟩).2

private theorem five_non_nine_large (x : Symbol) (p : ProductState)
    (he : edgeB x 5 p = true) (hx : x.val ≠ 9) : 14 ≤ x.val := by
  have hmask := (edgeB_masks 5 p x he).2
  have ht : ∀ x : Symbol,
      outgoingB x 5 = true → x.val ≠ 9 → 14 ≤ x.val := by decide
  exact ht x hmask hx

theorem incoming1000_maximal_nines_odd (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hsmall : ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9)
    (k : Nat) (hk : 0 < k) (hkL : k+1 < L+1)
    (h9 : ∀ j, j < k → nextColumns q L (j+1) = 9)
    (hmax : nextColumns q L (k+1) ≠ 9) : k%2 = 1 := by
  obtain ⟨_, houter, hwidth, hstates⟩ :=
    incoming1000_nine_boundary q L ha hg h0 h1 hsmall k hk hkL h9
  have hap : Admissible (L+1) (nextColumns q L) := by
    have h := NormalizationBridge.admissible_next q L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hstate := (hstates hap.2.2.1 h0 (k+1) (by omega) (by omega) (by omega)).1
  have hedge := profile_edgeB (nextColumns q L) (L+1)
    hap.2.2.1 hap.2.2.2.1 h0 h1 (k+1) hkL (hsmall (k+1) hkL)
  rw [hstate] at hedge
  have hlarge : 14 ≤ nextColumns q L (k+1) :=
    five_non_nine_large _ _ hedge hmax
  have hpref := original_prefix_alternates q L k ha hg (by omega) houter
    (by
      intro i hi hik
      have h := h9 (i-1) (by omega)
      simpa only [show i-1+1 = i by omega] using h)
  by_cases he : k%2 = 0
  · have hp : OneClass (q k) := by
      simpa only [Alternates, he, if_true] using hpref k (Nat.le_refl k)
    have hformula := next_eq_emission q L (k+1) ha hg (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using
        (Or.inl hp : OneClass (q k) ∨ EightClass (q k)))
    have hbound := emission_one_le_eleven (q k) (q (k+1))
      (carry q (L-1-(k+1))) hp
      (by have := ha.2.2.1 (k+1) (by omega); omega)
      (by have := carry_bounded q L ha.2.2.1 (L-1-(k+1)) (by omega); omega)
    have hsmallNext : nextColumns q L (k+1) ≤ 11 := by
      rw [hformula]
      simpa only [Nat.add_sub_cancel] using hbound
    omega
  · omega

theorem canonical1000_maximal_nines_odd (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (k : Nat) (hk : 0 < k) (hkL : k+1 < L+1)
    (h9 : ∀ j, j < k → nextColumns (columnSum d L) L (j+1) = 9)
    (hmax : nextColumns (columnSum d L) L (k+1) ≠ 9) : k%2 = 1 := by
  have ha := NormalizationBridge.canonical_admissible n d L hcan
  have hap : Admissible (L+1) (nextColumns (columnSum d L) L) := by
    have h := NormalizationBridge.admissible_next (columnSum d L) L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hp := (canonical_incoming1000_iff n d L hcan hg).mpr ⟨h0,h1,h2,hpal⟩
  have hsmall := (closed_path_sound (nextColumns (columnSum d L) L)
    (L+1) hap.2.2.2.1 hp).2.2
  exact incoming1000_maximal_nines_odd (columnSum d L) L ha hg h0 h1 hsmall
    k hk hkL h9 hmax

theorem actual1961000_maximal_nines_odd (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (k : Nat) (hk : 0 < k) (hkL : k+1 < L+1)
    (h9 : ∀ j, j < k → nextColumns (columnSum d L) L (j+1) = 9)
    (hmax : nextColumns (columnSum d L) L (k+1) ≠ 9) : k%2 = 1 := by
  apply canonical1000_maximal_nines_odd (orbit 196 t) d L hcan hg h0 h1 h2
    ?_ k hk hkL h9 hmax
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

theorem actual1961000_even_maximal_nines_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (k : Nat) (hk : 0 < k) (hkL : k+1 < L+1) (he : k%2 = 0)
    (h9 : ∀ j, j < k → nextColumns (columnSum d L) L (j+1) = 9)
    (hmax : nextColumns (columnSum d L) L (k+1) ≠ 9) :
    ¬ Palindrome (orbit 196 (t+4)) := by
  intro hp
  have h := actual1961000_maximal_nines_odd t d L hcan hg h0 h1 h2 hp
    k hk hkL h9 hmax
  omega

#print axioms emission_one_le_eleven
#print axioms incoming1000_maximal_nines_odd
#print axioms canonical1000_maximal_nines_odd
#print axioms actual1961000_maximal_nines_odd
#print axioms actual1961000_even_maximal_nines_excludes_palindrome

end P196.Actual196NongrowthAdjacency.Incoming1000MaximalNine


