import P196.ResidualFivePredecessorDigitMass.Basic
import P196.Agent105NumericDecoder.Agent105DecoderTarget9df76b

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A second genuine positive predecessor of the existing residual-five fiber
must use the shorter overflow width. The first two source coefficients and
their carries retain two correlated alternatives. The proof uses the
complete original inverse enumeration only to expose the first predecessor;
it does not evaluate a search or assume a width for that predecessor.

This is a necessary causal-history restriction. It does not exclude every
residual-five fiber member from the orbit of 196.
-/

namespace P196.ResidualFiveSecondPredecessorBoundary

open Agent101 DecimalDigits FoldedDecimal Lychrel196
open Agent105DecoderScan9df76b (scan)
open Agent105WordFiber9df76b (wordFiber)
open P196.ResidualFivePredecessorDigitMass

private theorem first_predecessor_outer (r m : Nat)
    (hm : 0 < m)
    (h : step m ∈ Agent103.ResidualFiveFibers.fiber r) :
    ∃ e, Canonical m e (2 * r + 4) ∧
      columnSum e (2 * r + 4) 0 = 1 ∧
      columnSum e (2 * r + 4) 1 = 6 := by
  have htarget : step m ∈ P196.ResidualFivePredecessorCount.survivors r :=
    (P196.ResidualFivePredecessorCount.mem_survivors r (step m)).mpr
      ⟨h, m, hm, rfl⟩
  obtain ⟨target, hword, hvalue⟩ := List.mem_map.mp htarget
  have hcanonical := (canonicalDigits_iff target).mp
    (P196.ResidualFivePredecessorCount.survivorWords_canonical r target hword)
  have hshape := hword
  rw [P196.ResidualFivePredecessorCount.survivorWords_outer_reduction] at hshape
  obtain ⟨ds, hfiltered, rfl⟩ := List.mem_map.mp hshape
  obtain ⟨hraw, haccepted⟩ := List.mem_filter.mp hfiltered
  have hdslen : ds.length = 2 * r := by
    have hh := ((mem_rawWords (List.replicate r 9) none ds).mp hraw).1
    simpa [length_coefficientWord] using hh
  have hmem := (Agent105Predecessors9df76b.mem_predecessors
    (natValue (wrapDigits 1 1 (wrapDigits 6 6 ds)))
    (digitFn (wrapDigits 1 1 (wrapDigits 6 6 ds)))
    (wrapDigits 1 1 (wrapDigits 6 6 ds)).length m hcanonical).mpr
      ⟨hm, hvalue.symm⟩
  cases hscan : scan ds.length (digitFn ds) 0 0 with
  | none => simp [hscan] at haccepted
  | some qs =>
    rw [predecessors_wrap_one_six ds, hscan] at hmem
    have hdec := decodeNumerical_wrap_one_pair 6 6 6 ds (by decide)
    rw [hscan] at hdec
    have hspec := Agent105DecodedFiber9df76b.decodeNumerical_word_spec
      _ _ _ _ _ hcanonical hdec
    let Q := wrapDigits 1 1 (wrapDigits 6 6 qs)
    have hrev : Q.reverse = Q := hspec.2.1
    have hQlen : Q.length = ds.length + 4 := by
      simpa only [Q, length_wrapDigits, Nat.add_assoc] using hspec.1
    have hnum : m ∈ numericFiber
        (Agent105WordFiber9df76b.half Q)
        (Agent105WordFiber9df76b.center Q) := hmem
    obtain ⟨md, hmd, hprofile, hmvalue⟩ :=
      (mem_numericFiber_digits
        (Agent105WordFiber9df76b.half Q)
        (Agent105WordFiber9df76b.center Q) m).mp hnum
    rw [Agent105WordFiber9df76b.coefficientWord_roundtrip Q hrev] at hprofile
    have hmlen0 := congrArg List.length hprofile
    simp only [length_digitPairSums] at hmlen0
    have hmlen : md.length = 2 * r + 4 := by omega
    have hc : Canonical m (digitFn md) (2 * r + 4) := by
      simpa only [hmvalue, hmlen] using (canonicalDigits_iff md).mp hmd
    have hq0 : columnSum (digitFn md) md.length 0 = 1 := by
      have hh := congrArg (fun xs : List Nat => digitFn xs 0) hprofile
      change digitFn (digitPairSums md) 0 = digitFn Q 0 at hh
      rw [digitFn_digitPairSums md 0 (by omega)] at hh
      simpa [Q, wrapDigits, digitFn] using hh
    have hq1 : columnSum (digitFn md) md.length 1 = 6 := by
      have hh := congrArg (fun xs : List Nat => digitFn xs 1) hprofile
      change digitFn (digitPairSums md) 1 = digitFn Q 1 at hh
      rw [digitFn_digitPairSums md 1 (by omega)] at hh
      simpa [Q, wrapDigits, digitFn] using hh
    exact ⟨digitFn md, hc,
      by simpa only [hmlen] using hq0,
      by simpa only [hmlen] using hq1⟩

private theorem outer_ten (q c : Nat)
    (hq : 0 < q) (hc : c ≤ 1) (he : 10 * c = q) :
    q = 10 ∧ c = 1 := by
  omega

private theorem next_pair_choices (s b c u v w : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1) (hw : w ≤ 1) (hv : v ≤ 9)
    (hsum : u + b = 6)
    (hlow : u + 10 * c = s + 1)
    (hhigh : v + 10 * b = s + w) :
    (s = 5 ∧ c = 0 ∧ b = 0) ∨
      (s = 14 ∧ c = 1 ∧ b = 1) := by
  have hbopts : b = 0 ∨ b = 1 := by omega
  have hcopts : c = 0 ∨ c = 1 := by omega
  rcases hbopts with rfl | rfl <;> rcases hcopts with rfl | rfl
  · left
    omega
  · omega
  · omega
  · right
    omega

/-- Every canonical source two genuine steps before the existing residual-five
fiber has odd width 2*r+3, terminal overflow, outer pair sum ten, and one of
two correlated next-pair/carry alternatives. No source-width premise is added. -/
theorem canonical_second_predecessor_boundary
    (r p L : Nat) (d : Nat → Nat)
    (hp : Canonical p d L)
    (h : step (step p) ∈ Agent103.ResidualFiveFibers.fiber r) :
    L = 2 * r + 3 ∧
      carry (columnSum d L) L = 1 ∧
      columnSum d L 0 = 10 ∧
      carry (columnSum d L) 1 = 1 ∧
      ((columnSum d L 1 = 5 ∧ carry (columnSum d L) 2 = 0 ∧
          carry (columnSum d L) (L - 1) = 0) ∨
        (columnSum d L 1 = 14 ∧ carry (columnSum d L) 2 = 1 ∧
          carry (columnSum d L) (L - 1) = 1)) := by
  have hpos : 0 < p := by
    rw [← hp.2.2.2]
    exact value_positive d L hp.1 hp.2.2.1
  have hmpos : 0 < step p := by
    change 0 < p + reverse10 p
    omega
  obtain ⟨e, he, he0, he1⟩ := first_predecessor_outer r (step p) hmpos h
  have hext : e 0 + e (2 * r + 4 - 1) = 1 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using he0
  have hlead := he.2.2.1
  have hz : e 0 = 0 := by omega
  have hlast : e (2 * r + 4 - 1) = 1 := by omega
  let q := columnSum d L
  obtain ⟨hcarry, hwidth, hpay⟩ :=
    Agent105DecoderTarget9df76b.canonical_predecessor_payload
      (step p) p e d (2 * r + 4) L he hp rfl
  change Agent105DecoderTarget9df76b.PayloadSpec e L hcarry q at hpay
  have hL : 3 ≤ L := by
    rcases hwidth with ⟨hW, _⟩ | ⟨hW, _, _⟩ <;> omega
  have hcb := carry_bounded q L hpay.1.2.2.1
  have hc0 : carry q 0 = 0 := rfl
  have hfirst : 10 * carry q 1 = q 0 := by
    simpa only [hpay.2.1 0 (by omega), hz, hc0,
      Nat.zero_add, Nat.add_zero] using column_equation q 0
  obtain ⟨hq0, hc1⟩ := outer_ten (q 0) (carry q 1)
    hpay.1.2.1 (hcb 1 (by omega)) hfirst
  have hsym0 : q (L - 1) = q 0 := by
    simpa only [Nat.sub_zero] using
      (hpay.1.2.2.2.1 0 (by omega)).symm
  rcases hwidth with ⟨hW, hh⟩ | ⟨hW, hh, _⟩
  · have hcL : carry q L = 0 := hpay.2.2.trans hh
    have ht : e (L - 1) = 1 := by simpa only [hW] using hlast
    have hc := column_equation q (L - 1)
    rw [show L - 1 + 1 = L by omega,
      hpay.2.1 (L - 1) (by omega), ht, hcL, hsym0, hq0] at hc
    omega
  · have hcL : carry q L = 1 := hpay.2.2.trans hh
    have htop : e (L - 1) = carry q (L - 1) := by
      have hc := column_equation q (L - 1)
      rw [show L - 1 + 1 = L by omega,
        hpay.2.1 (L - 1) (by omega), hcL, hsym0, hq0] at hc
      omega
    have hsum : e 1 + carry q (L - 1) = 6 := by
      have hh' : e 1 + e (L - 1) = 6 := by
        simpa only [columnSum, reflected,
          show 2 * r + 4 - 1 - 1 = L - 1 by omega] using he1
      simpa only [htop] using hh'
    have hlow : e 1 + 10 * carry q 2 = q 1 + 1 := by
      simpa only [hpay.2.1 1 (by omega), hc1] using column_equation q 1
    have hsym1 : q (L - 2) = q 1 := by
      simpa only [show L - 1 - 1 = L - 2 by omega] using
        (hpay.1.2.2.2.1 1 (by omega)).symm
    have hhigh : output q (L - 2) + 10 * carry q (L - 1) =
        q 1 + carry q (L - 2) := by
      simpa only [show L - 2 + 1 = L - 1 by omega, hsym1] using
        column_equation q (L - 2)
    have hchoice := next_pair_choices (q 1) (carry q (L - 1))
      (carry q 2) (e 1) (output q (L - 2)) (carry q (L - 2))
      (hcb (L - 1) (by omega)) (hcb 2 (by omega))
      (hcb (L - 2) (by omega)) (output_bounded q (L - 2))
      hsum hlow hhigh
    exact ⟨by omega, hcL, hq0, hc1, hchoice⟩

/-- The two-step condition itself supplies the actual source representation;
both possible predecessor widths were considered in the canonical theorem. -/
theorem positive_second_predecessor_boundary (r p : Nat)
    (hp : 0 < p)
    (h : step (step p) ∈ Agent103.ResidualFiveFibers.fiber r) :
    ∃ d, Canonical p d (2 * r + 3) ∧
      carry (columnSum d (2 * r + 3)) (2 * r + 3) = 1 ∧
      columnSum d (2 * r + 3) 0 = 10 ∧
      carry (columnSum d (2 * r + 3)) 1 = 1 ∧
      ((columnSum d (2 * r + 3) 1 = 5 ∧
          carry (columnSum d (2 * r + 3)) 2 = 0 ∧
          carry (columnSum d (2 * r + 3)) (2 * r + 2) = 0) ∨
        (columnSum d (2 * r + 3) 1 = 14 ∧
          carry (columnSum d (2 * r + 3)) 2 = 1 ∧
          carry (columnSum d (2 * r + 3)) (2 * r + 2) = 1)) := by
  obtain ⟨d, L, hc⟩ := canonical_exists p hp
  obtain ⟨hL, hcarry, hq0, hc1, hchoice⟩ :=
    canonical_second_predecessor_boundary r p L d hc h
  subst L
  exact ⟨d, hc, hcarry, hq0, hc1, by
    simpa only [show 2 * r + 3 - 1 = 2 * r + 2 by omega] using hchoice⟩

#print axioms canonical_second_predecessor_boundary
#print axioms positive_second_predecessor_boundary

end P196.ResidualFiveSecondPredecessorBoundary
