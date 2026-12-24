import P196.PaperCarryCentralizer.Words
import P196.PaperPeriodicCarry.Formulas
import P196.PaperBulkExamples.Bridge

/-!
Shifted complement compatibility for the existing actual periodic carry
fields, and the exact two-pass carry computation used by Agent14's checker.
The existing normalization, synchronization, and uniqueness theorems are
reused. A reset means at least one non-9 coefficient in a complete period;
neutral coefficients elsewhere in that period are retained.
Source is pending strict compilation, dependency replay, and axiom audit.
-/

namespace K1Twist

open PaperIsolatedInterfaces PaperPeriodicCarry

/-- The Python threshold update is the actual decimal quotient whenever the
coefficient and incoming carry obey their original bounds. -/
theorem decimal_threshold_eq_quotient (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    (if 10 ≤ x + c then 1 else 0) = (x + c) / 10 := by
  split <;> omega

/-- Complementing a shifted actual incoming carry field yields the unique
incoming field of the source row. One reset per length-p window is explicit. -/
theorem shifted_complementary_left_fields
    (p : Nat) (q r c d : Row) (s : Int)
    (hq : ∀ i, q i ≤ 18) (hr : ResetEvery p q)
    (hcomp : ∀ i, q i + r (i + s) = 18)
    (hc : LeftCarry q c) (hd : LeftCarry r d) :
    ∀ i, c i + d (i + s) = 1 := by
  have hcandidate : LeftCarry q (fun i => 1 - d (i + s)) := by
    refine ⟨fun i => Nat.sub_le 1 (d (i + s)), ?_⟩
    intro i
    have hs := hcomp i
    have hri : r (i + s) ≤ 18 := by omega
    have hqi : q i = 18 - r (i + s) := by omega
    have hcol : (18 - r (i + s) + (1 - d (i + s))) / 10 =
        1 - (r (i + s) + d (i + s)) / 10 :=
      congrArg Prod.snd
        (P196.PaperCarryCentralizer.complement_column
          (b := 10) (p := r (i + s)) (c := d (i + s))
          (by decide) hri (hd.1 _))
    have hstep := hd.2 (i + s)
    change d (i + s + 1) = (r (i + s) + d (i + s)) / 10 at hstep
    change 1 - d (i + 1 + s) = (q i + (1 - d (i + s))) / 10
    rw [show i + 1 + s = i + s + 1 by omega, hstep, hqi]
    exact hcol.symm
  have hc' := left_unique p q c hq hr hc
  have hd' := left_unique p q (fun i => 1 - d (i + s)) hq hr hcandidate
  have heq : c = fun i => 1 - d (i + s) := hc'.trans hd'.symm
  intro i
  have hi := congrFun heq i
  have hb := hd.1 (i + s)
  omega

/-- The original checker scans a row from zero, then records the incoming
carry at each position during a second pass from that first outgoing carry.
This abbreviation composes the existing scanner; it adds no new recurrence. -/
abbrev twoPassCarry (w : List Nat) (j : Nat) : Nat :=
  IncomingCarry.carryIn (fun i => w.getD i 0)
    (IncomingCarry.carryIn (fun i => w.getD i 0) 0 w.length) j

private theorem getD_bound (w : List Nat) (hw : ∀ x ∈ w, x ≤ 18)
    (j : Nat) (hj : j < w.length) : w.getD j 0 ≤ 18 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact hw _ (List.getElem_mem hj)

/-- Every incoming carry recorded by the original two-pass construction,
including the terminal carry, is a bit. -/
theorem twoPassCarry_bit (w : List Nat) (hw : ∀ x ∈ w, x ≤ 18)
    (j : Nat) (hj : j ≤ w.length) : twoPassCarry w j ≤ 1 := by
  apply IncomingCarry.carryIn_bounded
  · exact IncomingCarry.carryIn_bounded _ 0 w.length (by omega)
      (fun i hi => getD_bound w hw i hi)
  · intro i hi
    exact getD_bound w hw i (by omega)

/-- Each recorded step agrees exactly with the Python threshold assignment. -/
theorem twoPassCarry_threshold_step (w : List Nat) (hw : ∀ x ∈ w, x ≤ 18)
    (j : Nat) (hj : j < w.length) :
    twoPassCarry w (j + 1) =
      if 10 ≤ w.getD j 0 + twoPassCarry w j then 1 else 0 := by
  change (w.getD j 0 + twoPassCarry w j) / 10 = _
  exact (decimal_threshold_eq_quotient _ _ (getD_bound w hw j hj)
    (twoPassCarry_bit w hw j (by omega))).symm

/-- The second pass returns to its initial carry. The existing complete
block-transfer trichotomy covers neutral rows and even the empty row too. -/
theorem twoPassCarry_cycle (w : List Nat) (hw : ∀ x ∈ w, x ≤ 18) :
    twoPassCarry w w.length =
      IncomingCarry.carryIn (fun i => w.getD i 0) 0 w.length := by
  rcases IncomingCarry.carryIn_transfer_trichotomy
      (fun i => w.getD i 0) w.length (fun i hi => getD_bound w hw i hi) with
    ⟨h0, h1⟩ | ⟨_, h0, h1⟩ | ⟨h0, h1⟩
  all_goals simp only [twoPassCarry, h0, h1]

/-- On a row containing a reset, the original two-pass value is exactly the
already constructed unique actual periodic incoming carry. -/
theorem twoPassCarry_eq_left (w : List Nat) (hw : ∀ x ∈ w, x ≤ 18)
    (hm : 0 < w.length)
    (hn : ∃ j, j < w.length ∧ w.getD j 0 ≠ 9)
    (j : Nat) (hj : j ≤ w.length) :
    twoPassCarry w j =
      left w.length (row w.length (fun k => w.getD k 0)) (j : Int) := by
  let f : Nat → Nat := fun k => w.getD k 0
  let q : Row := row w.length f
  have hqb : ∀ i, q i ≤ 18 :=
    row_bounded w.length hm f (fun i hi => getD_bound w hw i hi)
  have hqr : ResetEvery w.length q := row_resets w.length hm f hn
  have hqp : Periodic w.length q := row_periodic w.length f
  have hscan (c k : Nat) (hk : k ≤ w.length) :
      scan q 0 c k = IncomingCarry.carryIn f c k := by
    rw [scan_eq_carryIn]
    apply IncomingCarry.carryIn_congr
    intro i hi
    simpa only [Int.zero_add] using row_at w.length i f (by omega)
  have hwarm : IncomingCarry.carryIn f 0 w.length = left w.length q 0 := by
    calc
      IncomingCarry.carryIn f 0 w.length = scan q 0 0 w.length :=
        (hscan 0 w.length (Nat.le_refl _)).symm
      _ = left w.length q (0 + (w.length : Int)) :=
        first_period_sync w.length q hqb hqr 0 0 (by omega)
      _ = left w.length q 0 := left_periodic w.length q hqp 0
  calc
    twoPassCarry w j = IncomingCarry.carryIn f
        (IncomingCarry.carryIn f 0 w.length) j := rfl
    _ = IncomingCarry.carryIn f (left w.length q 0) j := by rw [hwarm]
    _ = scan q 0 (left w.length q 0) j := (hscan _ j hj).symm
    _ = left w.length q (j : Int) := by
      simpa only [Int.zero_add] using
        (field_scan q (left w.length q) (left_spec w.length q hqb hqr) 0 j).symm

/-- A natural position and its spatial residue select the same canonical
incoming carry. This also fixes the modular convention at a shifted cut. -/
theorem periodic_left_nat_mod (m : Nat) (w : Nat → Nat) (j : Nat) :
    left m (row m w) (j : Int) = left m (row m w) ((j % m : Nat) : Int) := by
  unfold left
  apply scan_congr
  intro k _
  simp only [row, Int.ofNat_emod, Int.add_emod, Int.sub_emod,
    Int.emod_self, Int.sub_zero, Int.emod_emod]

/-- A complete coefficient complement forces the literal two-pass carry
complement at every shifted position. Only one source coefficient must be
non-9; the corresponding target coefficient supplies its reset automatically. -/
theorem twoPassCarry_complement_of_pointwise
    (A B : List Nat) (m s : Nat) (hA : A.length = m) (hB : B.length = m)
    (hm : 0 < m) (hAb : ∀ x ∈ A, x ≤ 18) (hBb : ∀ x ∈ B, x ≤ 18)
    (hn : ∃ j, j < m ∧ A.getD j 0 ≠ 9)
    (hcomp : ∀ j, j < m → B.getD ((j + s) % m) 0 + A.getD j 0 = 18) :
    ∀ j, j < m → twoPassCarry A j + twoPassCarry B ((j + s) % m) = 1 := by
  let a : Nat → Nat := fun j => A.getD j 0
  let b : Nat → Nat := fun j => B.getD j 0
  let q : Row := row m a
  let r : Row := row m b
  have hqb : ∀ i, q i ≤ 18 :=
    row_bounded m hm a (fun i hi => getD_bound A hAb i (by omega))
  have hrb : ∀ i, r i ≤ 18 :=
    row_bounded m hm b (fun i hi => getD_bound B hBb i (by omega))
  have hBn : ∃ j, j < m ∧ B.getD j 0 ≠ 9 := by
    obtain ⟨j, hj, hjn⟩ := hn
    have hs := hcomp j hj
    exact ⟨(j + s) % m, Nat.mod_lt _ hm, by omega⟩
  have hqr : ResetEvery m q := row_resets m hm a hn
  have hrr : ResetEvery m r := row_resets m hm b hBn
  have hshift : ∀ i, q i + r (i + (s : Int)) = 18 := by
    intro i
    change A.getD (PaperBulkExamples.index m i) 0 +
      B.getD (PaperBulkExamples.index m (i + (s : Int))) 0 = 18
    rw [PaperBulkExamples.index_add m hm i s]
    have hs := hcomp (PaperBulkExamples.index m i) (PaperBulkExamples.index_lt m hm i)
    omega
  have hfields := shifted_complementary_left_fields m q r
    (left m q) (left m r) (s : Int) hqb hqr hshift
    (left_spec m q hqb hqr) (left_spec m r hrb hrr)
  intro j hj
  have hAe : twoPassCarry A j = left m q (j : Int) := by
    simpa only [hA] using
      twoPassCarry_eq_left A hAb (by omega) (by simpa only [hA] using hn)
        j (by omega)
  have hBe : twoPassCarry B ((j + s) % m) =
      left m r (((j + s) % m : Nat) : Int) := by
    simpa only [hB] using
      twoPassCarry_eq_left B hBb (by omega) (by simpa only [hB] using hBn)
        ((j + s) % m) (by have hh := Nat.mod_lt (j + s) hm; omega)
  have hsum : left m q (j : Int) + left m r ((j + s : Nat) : Int) = 1 := by
    simpa only [Int.natCast_add] using hfields (j : Int)
  rw [periodic_left_nat_mod m b (j + s)] at hsum
  rw [hAe, hBe]
  exact hsum

end K1Twist

#print axioms K1Twist.decimal_threshold_eq_quotient
#print axioms K1Twist.shifted_complementary_left_fields
#print axioms K1Twist.twoPassCarry_bit
#print axioms K1Twist.twoPassCarry_threshold_step
#print axioms K1Twist.twoPassCarry_cycle
#print axioms K1Twist.twoPassCarry_eq_left
#print axioms K1Twist.periodic_left_nat_mod
#print axioms K1Twist.twoPassCarry_complement_of_pointwise
