import P196.Direct196Nongrowth.KFourPositiveQuartetCore

/-!
The three low carries across the same E-zero interval, then the exact
reset alternatives at its genuine first middle-row departure. No row
or new first-hit guard is selected here.
-/
namespace Direct196Nongrowth.KFourPositiveExitResetCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore

set_option autoImplicit false
set_option Elab.async false

structure LowWordContext (q : Nat → Nat) (L : Nat) : Prop where
  admissible : Admissible L q
  source_nongrowing : carry q L=0
  first_nongrowing : carry (row1 q L) L=0
  second_nongrowing : carry (row2 q L) L=0
  whole_low : ∀ i, i<L → row3 q L i≤9

def TripleLowCut (q : Nat → Nat) (L i : Nat) : Prop :=
  carry q i=0 ∧ carry (row1 q L) i=0 ∧ carry (row2 q L) i=0

def FirstExitResetCases (q : Nat → Nat) (L i : Nat) : Prop :=
  (q i=1 ∧ ResetGuard q L i ∧ q (i+1)≤3) ∨
  (q i=2 ∧ ResetGuard q L i ∧ 4≤q (i+1) ∧ q (i+1)≠5 ∧ q (i+1)≠6) ∨
  (q i=3 ∧ ResetGuard q L i ∧ q (i+1)≠9) ∨
  (4≤q i ∧ q i≤9)

private theorem admissible_rows (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) :
    Admissible L (row1 q L) ∧ Admissible L (row2 q L) := by
  have hf : Admissible L (row1 q L) := by
    simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next q L hC.admissible
  have hh : Admissible L (row2 q L) := by
    simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 q L) L hf
  exact ⟨hf, hh⟩

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    backCarry q L i=(q i+backCarry q L (i+1))/10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L-(i+1)=L-1-i := by omega
  simpa only [backCarry, idx] using h

private theorem nongrowing (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) (hz : carry q L=0) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=
      2*q i+carry q i+backCarry q L (i+1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  have idx : L-(i+1)=L-1-i := by omega
  simpa only [backCarry, idx] using h

private theorem zero_low_step (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i<L)
    (hs : TripleLowCut q L i) (hz : q i=0) :
    TripleLowCut q L (i+1) ∧ row1 q L i≤1 ∧ row2 q L i≤3 := by
  obtain ⟨haF, _⟩ := admissible_rows q L hC
  have a := backCarry_bounded q L (i+1) hC.admissible.2.2.1
  have b := backCarry_bounded (row1 q L) L (i+1) haF.2.2.1
  have ql : carry q (i+1)=0 := by
    change (q i+carry q i)/10=0
    rw [hz, hs.1]
  have qr := backward q L i hC.admissible hi
  rw [hz, Nat.zero_add] at qr
  have qb : backCarry q L i=0 := by omega
  have qc := nongrowing q L i hC.admissible hi hC.source_nongrowing
  rw [ql, qb, hz, hs.1] at qc
  have fv : row1 q L i=backCarry q L (i+1) := by
    simpa only [Nat.reduceMul, Nat.add_zero, Nat.zero_add] using qc
  have fb : row1 q L i≤1 := by omega
  have fl : carry (row1 q L) (i+1)=0 := by
    change (row1 q L i+carry (row1 q L) i)/10=0
    rw [hs.2.1, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have fr := backward (row1 q L) L i haF hi
  have fback : backCarry (row1 q L) L i=0 := by omega
  have fc := nongrowing (row1 q L) L i haF hi hC.first_nongrowing
  rw [fl, fback, hs.2.1] at fc
  have hv : row2 q L i=2*row1 q L i+backCarry (row1 q L) L (i+1) := by
    simpa only [Nat.add_zero, Nat.mul_zero] using fc
  have hb : row2 q L i≤3 := by omega
  have hl : carry (row2 q L) (i+1)=0 := by
    change (row2 q L i+carry (row2 q L) i)/10=0
    rw [hs.2.2, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  exact ⟨⟨ql, fl, hl⟩, fb, hb⟩

/-- The same zero interval transports all three low carries for arbitrary
length. The two intermediate coefficient bounds are retained at every cell. -/
theorem zero_band_low_cuts (q : Nat → Nat) (L a n : Nat)
    (hC : LowWordContext q L) (hs : TripleLowCut q L a)
    (hroom : a+n≤L) (hband : ∀ i, a≤i → i<a+n → q i=0) :
    TripleLowCut q L (a+n) ∧
      (∀ i, a≤i → i<a+n → row1 q L i≤1 ∧ row2 q L i≤3) := by
  revert hroom hband
  induction n with
  | zero =>
      intro hroom hband
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro i hi hi'; omega
  | succ n ih =>
      intro hroom hband
      obtain ⟨hcut, hprior⟩ := ih (by omega) (by
        intro i hi hi'; exact hband i hi (by omega))
      obtain ⟨hnext, hf, hh⟩ := zero_low_step q L (a+n) hC (by omega) hcut
        (hband (a+n) (by omega) (by omega))
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using hnext
      · intro i hi hi'
        by_cases hlt : i<a+n
        · exact hprior i hi hlt
        · have heq : i=a+n := by omega
          simpa only [heq] using (show row1 q L (a+n)≤1 ∧ row2 q L (a+n)≤3 from ⟨hf, hh⟩)

private theorem small_cut_reset (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i+1<L)
    (hlow : TripleLowCut q L i) (hsmall : q i≤3) : ResetGuard q L i := by
  have hi : i<L := by omega
  obtain ⟨haF, _⟩ := admissible_rows q L hC
  have a := backCarry_bounded q L (i+1) hC.admissible.2.2.1
  have b := backCarry_bounded (row1 q L) L (i+1) haF.2.2.1
  have ql : carry q (i+1)=0 := by
    change (q i+carry q i)/10=0
    rw [hlow.1, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have qr := backward q L i hC.admissible hi
  have qb : backCarry q L i=0 := by omega
  have qc := nongrowing q L i hC.admissible hi hC.source_nongrowing
  rw [ql, qb, hlow.1] at qc
  have fv : row1 q L i=2*q i+backCarry q L (i+1) := by
    simpa only [Nat.add_zero, Nat.mul_zero] using qc
  have fb : row1 q L i≤7 := by omega
  have fr := backward (row1 q L) L i haF hi
  have fback : backCarry (row1 q L) L i=0 := by omega
  exact ⟨hC.admissible, hroom, hC.source_nongrowing, hC.first_nongrowing,
    hC.second_nongrowing, hlow.1, qb, hlow.2.1, fback, hlow.2.2, hC.whole_low⟩

/-- Exhaustive necessary successor restrictions at a genuine first exit.
The4..9 residual remains. No next-smallness premise is assumed. -/
theorem first_exit_reset_cases (q : Nat → Nat) (L j : Nat)
    (hC : LowWordContext q L) (hstart : TripleLowCut q L 2)
    (hj : 2≤j) (hroom : j+1<L) (hband : ∀ i, 2≤i → i<j → q i=0)
    (hlo : 1≤q j) (hhi : q j≤9) :
    TripleLowCut q L j ∧ FirstExitResetCases q L j := by
  have idx : 2+(j-2)=j := by omega
  have walk := zero_band_low_cuts q L 2 (j-2) hC hstart (by omega)
    (by intro i hi hi'; exact hband i hi (by omega))
  rw [idx] at walk
  refine ⟨walk.1, ?_⟩
  have hc : q j=1 ∨ q j=2 ∨ q j=3 ∨ 4≤q j := by omega
  unfold FirstExitResetCases
  rcases hc with h1 | h2 | h3 | hlarge
  · have hR := small_cut_reset q L j hC hroom walk.1 (by omega)
    exact Or.inl ⟨h1, hR, one_reset_next_small q L j hR.admissible hR.room
      hR.source_nongrowing hR.first_nongrowing hR.second_nongrowing
      hR.source_low hR.source_back hR.first_low hR.first_back hR.second_low h1 hR.whole_low⟩
  · have hR := small_cut_reset q L j hC hroom walk.1 (by omega)
    exact Or.inr (Or.inl ⟨h2, hR, two_reset_next_restriction q L j hR h2⟩)
  · have hR := small_cut_reset q L j hC hroom walk.1 (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨h3, hR, three_reset_next_not_nine q L j hR h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hlarge, hhi⟩))

#print axioms zero_band_low_cuts
#print axioms first_exit_reset_cases

end Direct196Nongrowth.KFourPositiveExitResetCore
