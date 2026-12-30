import P196.Dynamics.RepunitQuotients.Predecessors.Paths
import P196.Dynamics.RepunitQuotients.Predecessors.ShortSource
import P196.Dynamics.RepunitQuotients.Predecessors.PrecedingLength

/-! Checked finite predecessor certificates now apply to actual quotient histories. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass Lychrel196

theorem quotientOrbit_add (q a b : Nat) :
    quotientOrbit q (a + b) = quotientOrbit (quotientOrbit q a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change quotientStep (quotientOrbit q (a + b)) =
      quotientStep (quotientOrbit (quotientOrbit q a) b)
    rw [ih]

theorem quotient_prefix_edge (q t : Nat) (hq : 0 < q) (hc : q % 9 = 2)
    (hm : 4 ≤ decimalLength q) :
    Precedes (prefixOf (quotientOrbit q t)) (prefixOf (quotientOrbit q (t + 1))) := by
  have hs := quotientOrbit_mod9 q t hq hc
  have hl := quotientOrbit_length_mono q t hq
  exact actual_step_precedes (quotientOrbit q t) hs.1 hs.2 (by omega)

theorem no_two_quotient_predecessors (q : Nat) (hq : 0 < q) (hc : q % 9 = 2)
    (hm : 4 ≤ decimalLength q) : prefixOf (quotientOrbit q 2) ≠ doubling := by
  have h0 := quotient_prefix_edge q 0 hq hc hm
  have h1 := quotient_prefix_edge q 1 hq hc hm
  intro he
  rw [he] at h1
  exact no_two_predecessors_doubling _ _ h0 h1

theorem no_thirteen_quotient_predecessors (q : Nat) (hq : 0 < q) (hc : q % 9 = 2)
    (hm : 4 ≤ decimalLength q) : prefixOf (quotientOrbit q 13) ∉ shortCandidates := by
  exact no_thirteen_prefix_sequence (fun t => prefixOf (quotientOrbit q t))
    (fun t _ => quotient_prefix_edge q t hq hc hm)

/-- The two predecessors cannot be hidden at smaller widths: their widths are
bounded below by the actual terminal width and the proved one-digit growth bound. -/
theorem doubling_history_bound (q t : Nat) (hq : 0 < q) (hc : q % 9 = 2)
    (hm : 6 ≤ decimalLength (quotientOrbit q t))
    (hp : prefixOf (quotientOrbit q t) = doubling) : t ≤ 1 := by
  by_cases ht : t ≤ 1
  · exact ht
  · let p := quotientOrbit q (t - 2)
    have hs := quotientOrbit_mod9 q (t - 2) hq hc
    have he : quotientOrbit p 2 = quotientOrbit q t := by
      rw [← quotientOrbit_add, show t - 2 + 2 = t by omega]
    have hl := quotientOrbit_length_le p 2 hs.1
    rw [he] at hl
    have hn := no_two_quotient_predecessors p hs.1 hs.2 (by omega)
    rw [he, hp] at hn
    exact False.elim (hn rfl)

/-- No actual shortest-return input of width at least 21 can be preceded by
thirteen guarded steps. All terminal width and prefix conditions are derived
from its actual exit and actual three-addition return. -/
theorem short_return_history_bound (h q c k Q : Nat) (hh : 21 ≤ h)
    (hguard : ∀ j, j ≤ c → Guarded h (quotientOrbit q j))
    (hexit : 10 ^ h ≤ quotientStep (quotientOrbit q c))
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * quotientOrbit q c)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * quotientOrbit q c) 3 = (10 ^ k - 1) * Q) :
    c ≤ 12 := by
  have hq := hguard 0 (by omega)
  have hlast := hguard c (by omega)
  have hfull := exit_full_width h (quotientOrbit q c) hlast hexit
  have hmem := three_return_prefix h (quotientOrbit q c) k Q (by omega)
    hlast hexit hn hk hQ hreturn
  by_cases hc : c ≤ 12
  · exact hc
  · let p := quotientOrbit q (c - 13)
    have hs := quotientOrbit_mod9 q (c - 13) hq.1 hq.2.2
    have he : quotientOrbit p 13 = quotientOrbit q c := by
      rw [← quotientOrbit_add, show c - 13 + 13 = c by omega]
    have hl := quotientOrbit_length_le p 13 hs.1
    rw [he, hfull] at hl
    have hno := no_thirteen_quotient_predecessors p hs.1 hs.2 (by omega)
    rw [he] at hno
    exact False.elim (hno hmem)

/-- Combining the real width bound with the predecessor obstruction yields
the preceding-return inequality with the paper's constant twelve. -/
theorem preceding_short_return_bound (h q k Q t c l R : Nat)
    (hg : Guarded h q) (hQ : Guarded k Q) (hk : 21 ≤ k)
    (hreturn : orbit ((10 ^ h - 1) * q) t = (10 ^ k - 1) * Q)
    (hguard : ∀ j, j ≤ c → Guarded k (quotientOrbit Q j))
    (hexit : 10 ^ k ≤ quotientStep (quotientOrbit Q c))
    (hn : ¬ Palindrome (step ((10 ^ k - 1) * quotientOrbit Q c)))
    (hl : k < l) (hR : Guarded l R)
    (hnext : orbit ((10 ^ k - 1) * quotientOrbit Q c) 3 = (10 ^ l - 1) * R) :
    2 * (k - h) ≤ t + 12 := by
  have hc := short_return_history_bound k Q c l R hk hguard hexit hn hl hR hnext
  have hb := preceding_return_length_bound h q k Q t c hg hQ hreturn hguard hexit
  omega

#print axioms no_two_quotient_predecessors
#print axioms no_thirteen_quotient_predecessors
#print axioms doubling_history_bound
#print axioms short_return_history_bound
#print axioms preceding_short_return_bound

end PaperX07Predecessors
