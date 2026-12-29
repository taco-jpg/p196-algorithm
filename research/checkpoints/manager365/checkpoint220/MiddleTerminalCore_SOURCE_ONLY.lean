import P196.Direct196Nongrowth.KFourUnitFourExceptionalTransferCore

/-! A terminal-low obstruction to a whole A18 phase interval.
SOURCE_ONLY_UNCOMPILED. Only sufficiently long actual A18 intervals
are excluded; all prior modes and short profiles remain. -/
namespace Direct196Nongrowth.KFourUnitFourMiddleTerminalCore
open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourAncestralWalkCore
open Direct196Nongrowth.KFourUnitFourExceptionalTransferCore

set_option autoImplicit false
set_option Elab.async false

def EighteenBand (q : Nat → Nat) (a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a + n → q i = 18

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem eighteen_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (h18 : q i = 18) :
    carry q (i + 1) = 1 ∧ backCarry q L i = 1 := by
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hr := backCarry_bounded q L (i + 1) ha.2.2.1
  have hf : carry q (i + 1) = (q i + carry q i) / 10 := by rfl
  have hb := backward q L i ha hi
  rw [h18] at hf hb
  exact ⟨by omega, by omega⟩

/-- A growing join consumes previous/current18 coefficients; every
outgoing quotient used here is fixed by those actual two cells. -/
theorem growing_eighteen_band
    (q r : Nat → Nat) (L a n : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hmap : ∀ i, i < L + 1 → nextColumns q L i = r i)
    (hroom : a + (n + 1) ≤ L)
    (hband : EighteenBand q a (n + 1)) :
    EighteenBand r (a + 1) n := by
  intro i hil hir
  have hi0 : 0 < i := by omega
  have hi : i < L := by omega
  have hp : i - 1 < L := by omega
  have hprev : q (i - 1) = 18 := hband (i - 1) (by omega) (by omega)
  have hcurr : q i = 18 := hband i (by omega) (by omega)
  have pp := eighteen_ports q L (i - 1) ha hp hprev
  have pc := eighteen_ports q L i ha hi hcurr
  have hidx : i - 1 + 1 = i := by omega
  have hlow : carry q i = 1 := by
    simpa only [hidx] using pp.1
  have hhigh : L - (i - 1) = L - i + 1 := by omega
  have h := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have he :
      r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
        q i + q (i - 1) + carry q i + backCarry q L i := by
    simpa only [hmap i (by omega), backCarry, hhigh] using h
  rw [hprev, hcurr, pp.2, pc.1, pc.2, hlow] at he
  omega

/-- A nongrowing join consumes previous/current/following18 cells.
The low and reflected incoming bits come from the actual neighbours. -/
theorem nongrowing_eighteen_band
    (q r : Nat → Nat) (L a n : Nat)
    (ha : Admissible L q) (hz : carry q L = 0)
    (hmap : ∀ i, i < L → nextColumns q L i = r i)
    (hroom : a + (n + 2) ≤ L)
    (hband : EighteenBand q a (n + 2)) :
    EighteenBand r (a + 1) n := by
  intro i hil hir
  have hi : i < L := by omega
  have hp : i - 1 < L := by omega
  have hn : i + 1 < L := by omega
  have hprev : q (i - 1) = 18 := hband (i - 1) (by omega) (by omega)
  have hcurr : q i = 18 := hband i (by omega) (by omega)
  have hnext : q (i + 1) = 18 := hband (i + 1) (by omega) (by omega)
  have pp := eighteen_ports q L (i - 1) ha hp hprev
  have pc := eighteen_ports q L i ha hi hcurr
  have pn := eighteen_ports q L (i + 1) ha hn hnext
  have hidx : i - 1 + 1 = i := by omega
  have hlow : carry q i = 1 := by
    simpa only [hidx] using pp.1
  have hback : L - (i + 1) = L - 1 - i := by omega
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  have he :
      r i + 10 * (carry q (i + 1) + backCarry q L i) =
        2 * q i + carry q i + backCarry q L (i + 1) := by
    simpa only [hmap i hi, backCarry, hback] using h
  rw [hcurr, pc.1, pc.2, pn.2, hlow] at he
  omega

private theorem terminal_first_row_bound
    (E : Nat → Nat) (L i : Nat)
    (hLow : LowWordContext E L) (hi : i < L) :
    row1 E L i ≤ 17 := by
  have haF : Admissible L (row1 E L) := by
    simpa only [nextWidth, hLow.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next E L hLow.admissible
  have haH : Admissible L (row2 E L) := by
    simpa only [nextWidth, hLow.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 E L) L haF
  have hidx : L - (i + 1) = L - 1 - i := by omega
  have hf := next_column_no_overflow (row1 E L) L i hi haF.2.2.2.1
    hLow.first_nongrowing
  have hh := next_column_no_overflow (row2 E L) L i hi haH.2.2.2.1
    hLow.second_nongrowing
  have fEq :
      row2 E L i + 10 * (carry (row1 E L) (i + 1) + backCarry (row1 E L) L i) =
        2 * row1 E L i + carry (row1 E L) i + backCarry (row1 E L) L (i + 1) := by
    simpa only [row2, backCarry, hidx] using hf
  have hEq :
      row3 E L i + 10 * (carry (row2 E L) (i + 1) + backCarry (row2 E L) L i) =
        2 * row2 E L i + carry (row2 E L) i + backCarry (row2 E L) L (i + 1) := by
    simpa only [row3, backCarry, hidx] using hh
  have fl := carry_bounded (row1 E L) L haF.2.2.1 (i + 1) (by omega)
  have fb := backCarry_bounded (row1 E L) L i haF.2.2.1
  have hl := carry_bounded (row2 E L) L haH.2.2.1 (i + 1) (by omega)
  have hb := backCarry_bounded (row2 E L) L i haH.2.2.1
  have hd := hLow.whole_low i hi
  have hH : row2 E L i ≤ 14 := by omega
  omega

/-- The exact supplied joins transport any A18 interval of length n+6
to an F18 interval of length n. The retained final-low field forces
F≤17 everywhere, so n>0 is impossible. No extra guard is introduced. -/
theorem no_long_eighteen_band
    (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U)
    (hn : 0 < n) (hroom : a + (n + 6) ≤ V) :
    ¬ EighteenBand A a (n + 6) := by
  intro hband
  have hUV := hC.width
  have hmapA : ∀ i, i < V + 1 → nextColumns A V i = B i := by
    intro i hi
    exact hC.incoming_columns i (by omega)
  have hB : EighteenBand B (a + 1) (n + 5) := by
    apply growing_eighteen_band A B V a (n + 5)
      hC.incoming_admissible hC.incoming_growing hmapA (by omega)
    simpa only [Nat.add_assoc, Nat.reduceAdd] using hband
  have hG : EighteenBand G (a + 2) (n + 3) := by
    have h := nongrowing_eighteen_band B G U (a + 1) (n + 3)
      hC.outgoing.source_admissible hC.outgoing.source_nongrowing
      hC.outgoing.source_columns (by omega)
      (by simpa only [Nat.add_assoc, Nat.reduceAdd] using hB)
    simpa only [Nat.add_assoc, Nat.reduceAdd] using h
  have hE : EighteenBand E (a + 3) (n + 2) := by
    have h := growing_eighteen_band G E U (a + 2) (n + 2)
      hC.outgoing.middle_admissible hC.outgoing.middle_growing
      hC.outgoing.middle_columns (by omega)
      (by simpa only [Nat.add_assoc, Nat.reduceAdd] using hG)
    simpa only [Nat.add_assoc, Nat.reduceAdd] using h
  have hF : EighteenBand (row1 E (U + 1)) (a + 4) n := by
    have h := nongrowing_eighteen_band E (row1 E (U + 1)) (U + 1)
      (a + 3) n hC.final_low.admissible hC.final_low.source_nongrowing
      (by intro i hi; rfl) (by omega) hE
    simpa only [Nat.add_assoc, Nat.reduceAdd] using h
  have hf18 := hF (a + 4) (by omega) (by omega)
  have hfBound := terminal_first_row_bound E (U + 1) (a + 4)
    hC.final_low (by omega)
  omega

/-- The existing total walk is reused intact. Final-low coupling
forbids every A18 interval of length at least7 at any valid position. -/
theorem coupled_total_middle_path
    (A B G E Y Z : Nat → Nat) (V U a : Nat)
    (hC : CoupledRows A B G E V U)
    (hY : Admissible V Y) (hZ : Admissible V Z)
    (hYng : carry Y V = 0)
    (hYA : ∀ k, k < V → nextColumns Y V k = A k)
    (hBalance : ∀ k, k < V →
      A k + 10 * (carry Y (k + 1) + backCarry Y V k) +
        20 * (carry Z (k + 1) + backCarry Z V k) =
        4 * Z k + carry Y k + backCarry Y V (k + 1) +
          2 * carry Z k + 2 * backCarry Z V (k + 1))
    (hleft : 2 * a ≤ V) :
    (MiddleWalkResult A Y Z V a ∧ TotalMiddlePath A Y Z V a) ∧
    (∀ s n, 0 < n → s + (n + 6) ≤ V →
      ¬ EighteenBand A s (n + 6)) := by
  refine ⟨total_middle_path A Y Z V a hY hZ hYng hYA hBalance hleft, ?_⟩
  intro s n hn hroom
  exact no_long_eighteen_band A B G E V U s n hC hn hroom

#print axioms growing_eighteen_band
#print axioms nongrowing_eighteen_band
#print axioms no_long_eighteen_band
#print axioms coupled_total_middle_path

end Direct196Nongrowth.KFourUnitFourMiddleTerminalCore
