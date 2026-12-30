import P196.Boundaries.Scalar240.Assembly.Assembly

/-! Direct ordinary-orbit safety of an accepted W20 assembly at every
positive exterior reserve. The actual within-block trace retains at least
one tile, so the original cap checker already suffices at reserve one.

This module only consumes the complete trace and return proved by Assembly.
It does not supply accepted rows or a concrete Lychrel witness.
-/

namespace W20ScalarT240.Assembly

open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Each accepted 240-step block adds exactly three exterior tiles. -/
theorem caps_word_blocks (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (q : Nat) (hq : 1 ≤ q) (k : Nat) :
    wordIter (240 * k) (template 0 q (initialCentre (rows.getD 0 []))) =
      template 0 (q + 3 * k) (initialCentre (rows.getD 0 [])) := by
  induction k with
  | zero => simp only [Nat.mul_zero, Nat.add_zero, wordIter]
  | succ k ih =>
      rw [Nat.mul_succ, wordIter_add, ih]
      have hret := caps_raw_return width rows hc (q + 3 * k) (by omega)
      simpa only [Nat.mul_succ, Nat.add_assoc] using hret

/-- Every ordinary step remains in a protected full template, including
all intermediate times between complete 240-step returns. -/
theorem caps_word_safe (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (q : Nat) (hq : 1 ≤ q) (n : Nat) :
    ¬ IsPal 10
      (val 10 (wordIter n (template 0 q (initialCentre (rows.getD 0 []))))) := by
  let k := n / 240
  let r := n % 240
  have hr : r < 240 := Nat.mod_lt n (by decide)
  have hnr : n = 240 * k + r := by
    dsimp only [k, r]
    exact (Nat.div_add_mod n 240).symm
  have hqk : 1 ≤ q + 3 * k := by omega
  have hblocks := caps_word_blocks width rows hc q hq k
  have htrace := caps_word_trace width rows hc (q + 3 * k) hqk r (by omega)
  have hrow : ∀ v ∈ capRow rows r, v ≤ 18 :=
    edge_source_bound width r (capRow rows r) (capRow rows (r + 1))
      (caps_edge width rows hc r hr)
  have hcentre : ∀ v ∈ smallCentre r (capRow rows r), v ≤ 18 :=
    smallCentre_bounded r hr (capRow rows r) hrow
  have hpositive : 0 < q + 3 * k + cut r / 20 := by omega
  have hremain : q + 3 * k + cut r / 20 - 1 + 1 =
      q + 3 * k + cut r / 20 := by omega
  have hsafe := template_safe (phase r)
    (q + 3 * k + cut r / 20 - 1) (smallCentre r (capRow rows r)) hcentre
  rw [hnr, wordIter_add, hblocks, htrace]
  change ¬ IsPal 10
    (val 10 (template (phase r) (q + 3 * k + cut r / 20)
      (smallCentre r (capRow rows r))))
  simpa only [hremain] using hsafe

/-- Original cap acceptance gives a positive ordinary decimal Lychrel seed
for every exterior reserve at least one. -/
theorem caps_lychrel_at_reserve (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (q : Nat) (hq : 1 ≤ q) :
    0 < val 10 (template 0 q (initialCentre (rows.getD 0 []))) ∧
      Lychrel 10 (val 10 (template 0 q (initialCentre (rows.getD 0 [])))) := by
  have hrow : ∀ v ∈ rows.getD 0 [], v ≤ 18 := by
    exact edge_source_bound width 0 (capRow rows 0) (capRow rows 1)
      (caps_edge width rows hc 0 (by decide))
  constructor
  · exact template_positive 0 q (initialCentre (rows.getD 0 []))
      (initialCentre_bounded _ hrow)
  · intro n
    rw [orbit_wordIter]
    exact caps_word_safe width rows hc q hq n

/-- The complete ordinary orbit is safe already at reserve one. The center
is the literal first cap row, the two scalar coefficients8, and its reverse.
No accepted cap witness is asserted by this conditional theorem. -/
theorem caps_lychrel_min_reserve (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) :
    0 < val 10 (template 0 1
      (rows.getD 0 [] ++ [8, 8] ++ (rows.getD 0 []).reverse)) ∧
      Lychrel 10 (val 10 (template 0 1
        (rows.getD 0 [] ++ [8, 8] ++ (rows.getD 0 []).reverse))) := by
  simpa only [initialCentre] using
    caps_lychrel_at_reserve width rows hc 1 (by decide)

#print axioms caps_word_blocks
#print axioms caps_word_safe
#print axioms caps_lychrel_at_reserve
#print axioms caps_lychrel_min_reserve

end W20ScalarT240.Assembly
