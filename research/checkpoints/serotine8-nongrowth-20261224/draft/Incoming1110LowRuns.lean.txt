import P196.Direct196Nongrowth.OriginalSourceGrammar
import P196.Direct196Nongrowth.SourceNineContacts

/-!
# Low-flank nine-runs before a complete original110 source

Inactive source draft: compilation and kernel replay remain pending.
The complete words are the actual successors of the same admissible source.
No independent carry ports or intermediate word are selected.

A zero left flank fixes the next boundary value at eight for every internal
source nine-run containing at least two positions. This reusable boundary
identity then excludes three positions when both source flanks are low.
The accepted run emissions, reset-pair identity, maximal-run existence, and
eighteen/nine contact classification are used directly.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- A zero original left flank forces the actual second successor boundary
to eight. Only two positions in the original nine-run are required; the
right source flank is the literal low coefficient at b. -/
theorem incoming1110_zero_left_boundary
    (r : Nat → Nat) (L a b : Nat)
    (ha : Admissible L r) (hg : carry r L = 1)
    (hsource : Original110Grammar (nextColumns r L) (L + 1))
    (hr : MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hlen : a + 1 < b) (hzero : r (a - 1) = 0) (hh : r b < 9) :
    nextColumns (nextColumns r L) (L + 1) (a + 1) = 8 := by
  let q : Nat → Nat := nextColumns r L
  have hwidth : nextWidth r L = L + 1 := by simp [nextWidth, hg]
  have hq := NormalizationBridge.admissible_next r L ha
  rw [hwidth] at hq
  change Admissible (L + 1) q at hq
  change Original110Grammar q (L + 1) at hsource
  have hone : 10 ≤ q 1 := hsource.2.2.1
  obtain ⟨hqc, hlocal⟩ :=
    (overflow_successor_local_iff_original q (L + 1) hq).mpr hsource
  have hkl : kap (r (a - 1)) = 0 := by rw [hzero]; decide
  have hkr : kap (r b) = 0 := if_neg (by omega)
  obtain ⟨hband, hleft, _⟩ :=
    nine_run_original_overflow_emission r L a b ha hr hal hbr hg
  have hqaNine : q a = 9 := by
    simpa [q, hkl, hkr, hzero] using hleft
  have hqOne : q (a + 1) = 18 := by
    simpa [q, hkl, hkr] using hband (a + 1) (by omega) hlen
  have hatwo : 2 ≤ a := by
    by_cases he : a = 1
    · have houter := ha.2.1
      rw [he] at hzero
      simp only [Nat.sub_self] at hzero
      omega
    · omega
  obtain ⟨c, d, hrun, hca, had⟩ :=
    maximal_run_exists q (L + 1) 9 a (by omega) hqaNine
  have hd : d = a + 1 := by
    by_cases hle : d ≤ a + 1
    · omega
    · have hval := hrun.2.2.1 (a + 1) (by omega) (by omega)
      omega
  have hcpos : 0 < c := by
    by_cases he : c = 0
    · have hval := hrun.2.2.1 1 (by omega) (by omega)
      omega
    · omega
  have hdphysical : d < L + 1 := by omega
  have hcontact :=
    overflow_before_small_grammar_eighteen_nine_contact
      q (L + 1) c d hq hqc hlocal hrun hcpos hdphysical
      (Or.inr (by simpa only [hd] using hqOne))
  have hc : c = a := by have := hcontact.1; omega
  have hqPrevBound : q (a - 1) ≤ 10 := by
    have hcarry := carry_bounded r L ha.2.2.1 (a - 1) (by omega)
    have hcarryMod : carry r (a - 1) % 10 = carry r (a - 1) :=
      Nat.mod_eq_of_lt (by omega)
    have hmod := Nat.mod_lt
      (r (a - 1 - 1) + carry r (L - (a - 1))) (by decide : 0 < 10)
    have hemit := next_overflow_pos r L (a - 1) ha hg (by omega) (by omega)
    rw [hzero, Nat.zero_add, hcarryMod] at hemit
    change nextColumns r L (a - 1) ≤ 10
    omega
  have hqPrevZero : q (a - 1) = 0 := by
    have hcases := hcontact.2
    rw [hc, hd] at hcases
    rcases hcases with hcase | hcase | hcase <;> omega
  have hboundary :=
    (nine_overflow_boundaries q (L + 1) c d
      hq hrun hcpos hdphysical hqc).2
  rw [hc, hd, hqPrevZero, hqOne] at hboundary
  have hkap0 : kap 0 = 0 := by decide
  have hkap18 : kap 18 = 1 := by decide
  rw [hkap0, hkap18] at hboundary
  change nextColumns q (L + 1) (a + 1) = 8
  omega

/-- Under the complete actual incoming1110 context, an internal original
nine-run with two low flanks has length at most two. The source grammar
provides the second actual overflow and the next complete local grammar. -/
theorem incoming1110_low_nine_length
    (r : Nat → Nat) (L a b : Nat)
    (ha : Admissible L r) (hg : carry r L = 1)
    (hsource : Original110Grammar (nextColumns r L) (L + 1))
    (hr : MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hl : r (a - 1) < 9) (hh : r b < 9) :
    b ≤ a + 2 := by
  apply Classical.byContradiction
  intro hn
  have hlong : a + 2 < b := by omega
  let q : Nat → Nat := nextColumns r L
  let t : Nat → Nat := nextColumns q (L + 1)
  have hwidth : nextWidth r L = L + 1 := by simp [nextWidth, hg]
  have hq := NormalizationBridge.admissible_next r L ha
  rw [hwidth] at hq
  change Admissible (L + 1) q at hq
  change Original110Grammar q (L + 1) at hsource
  obtain ⟨hqc, hlocal⟩ :=
    (overflow_successor_local_iff_original q (L + 1) hq).mpr hsource
  change LocalSmallGrammar t ((L + 1) + 1) at hlocal
  have hkl : kap (r (a - 1)) = 0 := if_neg (by omega)
  have hkr : kap (r b) = 0 := if_neg (by omega)
  have hleftMod : r (a - 1) % 10 = r (a - 1) :=
    Nat.mod_eq_of_lt (by omega)
  obtain ⟨hband, hleft, _⟩ :=
    nine_run_original_overflow_emission r L a b ha hr hal hbr hg
  have hqa : q a = 9 + r (a - 1) := by
    simpa [q, hkl, hkr, hleftMod] using hleft
  have hqOne : q (a + 1) = 18 := by
    simpa [q, hkl, hkr] using hband (a + 1) (by omega) (by omega)
  have hqTwo : q (a + 2) = 18 := by
    simpa [q, hkl, hkr] using hband (a + 2) (by omega) (by omega)
  have hindexOne : a + 1 - 1 = a := by omega
  have hindexTwo : a + 2 - 1 = a + 1 := by omega
  have hbase18 : base 18 = 9 := by decide
  have htTwo : t (a + 2) = 18 := by
    have hprev : q (a + 2 - 1) ≠ 9 := by
      rw [hindexTwo, hqOne]
      decide
    have hcur : q (a + 2) ≠ 9 := by rw [hqTwo]; decide
    have hemit := overflow_reset_pair q (L + 1) (a + 2)
      hq hqc (by omega) (by omega) hprev hcur
    simpa only [t, hindexTwo, hqOne, hqTwo, hbase18] using hemit
  have hzero : r (a - 1) = 0 := by
    apply Classical.byContradiction
    intro hnonzero
    have hpositive : 0 < r (a - 1) := by omega
    have hkapHead : kap (9 + r (a - 1)) = 1 := if_pos (by omega)
    have hbaseHead : base (q a) = r (a - 1) := by
      rw [hqa]
      simp only [base, hkapHead, Nat.mul_one]
      omega
    have hprev : q (a + 1 - 1) ≠ 9 := by
      rw [hindexOne, hqa]
      omega
    have hcur : q (a + 1) ≠ 9 := by rw [hqOne]; decide
    have hemit := overflow_reset_pair q (L + 1) (a + 1)
      hq hqc (by omega) (by omega) hprev hcur
    have htOne : t (a + 1) = r (a - 1) + 9 := by
      simpa only [t, hindexOne, hbaseHead, hqOne, hbase18] using hemit
    have hnonprev : t (a + 2 - 1) ≠ 9 := by
      rw [hindexTwo, htOne]
      omega
    have hnoncur : t (a + 2) ≠ 9 := by rw [htTwo]; decide
    have hadj := hlocal.2.1 (a + 2) (by omega) (by omega)
      hnonprev hnoncur
    have hkapNext : kap (r (a - 1) + 9) = 1 := if_pos (by omega)
    have hbaseNext : base (t (a + 1)) = r (a - 1) := by
      rw [htOne]
      simp only [base, hkapNext, Nat.mul_one]
      omega
    rw [hindexTwo, hbaseNext, htTwo, hbase18] at hadj
    omega
  have htOne : t (a + 1) = 8 :=
    incoming1110_zero_left_boundary r L a b ha hg hsource
      hr hal hbr (by omega) hzero hh
  have hnonprev : t (a + 2 - 1) ≠ 9 := by
    rw [hindexTwo, htOne]
    decide
  have hnoncur : t (a + 2) ≠ 9 := by rw [htTwo]; decide
  have hadj := hlocal.2.1 (a + 2) (by omega) (by omega)
    hnonprev hnoncur
  have hbase8 : base 8 = 8 := by decide
  rw [hindexTwo, htOne, htTwo, hbase8, hbase18] at hadj
  omega

#print axioms incoming1110_zero_left_boundary
#print axioms incoming1110_low_nine_length

end Direct196Nongrowth

