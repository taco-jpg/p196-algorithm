import P196.Periodic.Bulk.FiniteControls.K1Charges

/-! Exact rec2 data are imported, not retranscribed. The descending carry
predicate is the literal binary periodic schoolbook carry recurrence. -/

namespace PaperScalarCarryModuli

def row (t : Nat) : List Int := K1Charges.W2.getD t []

def descendingRow (t : Nat) : List Int :=
  K1Charges.dOf (row t) (row ((t + 1) % 8)) (K1Charges.A2.getD t [])
    (K1Charges.gam.getD t 0)

def descending (t j : Nat) : Int := (descendingRow t).getD j 0

def Q (t : Nat) : Int := K1Charges.charge (row t)
def D (t : Nat) : Int := K1Charges.charge (descendingRow t)

def DescendingCarry (w : List Int) (d : Nat → Int) : Prop :=
  (∀ j, j < 48 → d j = 0 ∨ d j = 1) ∧
  ∀ j, j < 48 → d ((j + 47) % 48) = if w.getD j 0 + d j ≥ 10 then 1 else 0

theorem previous_index (j : Nat) :
    (hj : j < 48) →
    ((((j : Int) - 1) % 48).toNat = (j + 47) % 48) := fun _hj => by
  omega

theorem rec2_descending (t : Nat) (ht : t < 8) :
    DescendingCarry (row t) (descending t) := by
  have hk := K1Charges.rec2_bulk_step_consistent t ht
  unfold K1Charges.stepOK at hk
  dsimp only at hk
  have hc := (Bool.and_eq_true_iff.mp hk).2
  have hdata (j : Nat) (hj : j < 48) := (List.all_eq_true.mp hc) j (List.mem_range.mpr hj)
  refine ⟨?_, ?_⟩
  · intro j hj
    have h := hdata j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · intro j hj
    have h := hdata j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have he := h.1.1.2
    simpa only [K1Charges.at', previous_index j hj, row, descending, descendingRow] using he

theorem rec2_nonneutral_anchor : ∀ t, t < 8 → (row t).getD 0 0 ≠ 9 := by
  decide +kernel

theorem rec2_bounds : ∀ t, t < 8 → (row t).length = 48 ∧
    ∀ j, j < 48 → 0 ≤ (row t).getD j 0 ∧ (row t).getD j 0 ≤ 18 := by
  decide +kernel

theorem descendingRow_length (t : Nat) : (descendingRow t).length = 48 := by
  simp [descendingRow, K1Charges.dOf]

private theorem carry_reset (x a c : Int) (hx : x ≠ 9)
    (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1) :
    (if x + a ≥ 10 then (1 : Int) else 0) = if x + c ≥ 10 then 1 else 0 := by
  split <;> split <;> omega

/-- A nonnine anchor fixes one carry; determinism then propagates all the
way around the literal 48-cell periodic row. -/
theorem descending_unique (w : List Int) (d e : Nat → Int)
    (hw : w.getD 0 0 ≠ 9) (hd : DescendingCarry w d) (he : DescendingCarry w e) :
    ∀ j, j < 48 → d j = e j := by
  have hfirst : d 47 = e 47 := by
    calc
      d 47 = if w.getD 0 0 + d 0 ≥ 10 then 1 else 0 := hd.2 0 (by decide)
      _ = if w.getD 0 0 + e 0 ≥ 10 then 1 else 0 :=
        carry_reset _ _ _ hw (hd.1 0 (by decide)) (he.1 0 (by decide))
      _ = e 47 := (he.2 0 (by decide)).symm
  have hprev (j : Nat) (hj : 0 < j) (hj' : j < 48) (h : d j = e j) :
      d (j - 1) = e (j - 1) := by
    have hidx : (j + 47) % 48 = j - 1 := by omega
    have hleft := hd.2 j hj'
    have hright := he.2 j hj'
    rw [hidx, h] at hleft
    rw [hidx] at hright
    exact hleft.trans hright.symm
  have hdown : ∀ n, n < 48 → d (47 - n) = e (47 - n) := by
    intro n
    induction n with
    | zero => intro _; exact hfirst
    | succ n ih =>
      intro hn
      have hh := hprev (47 - n) (by omega) (by omega) (ih (by omega))
      simpa only [Nat.sub_sub] using hh
  intro j hj
  have hh := hdown (47 - j) (by omega)
  have hid : 47 - (47 - j) = j := by omega
  rwa [hid] at hh

theorem rec2_unique_descending (t : Nat) (ht : t < 8) (d : Nat → Int)
    (hd : DescendingCarry (row t) d) :
    ∀ j, j < 48 → d j = descending t j :=
  descending_unique (row t) d (descending t) (rec2_nonneutral_anchor t ht) hd
    (rec2_descending t ht)

#print axioms rec2_descending
#print axioms rec2_bounds
#print axioms descending_unique
#print axioms rec2_unique_descending

end PaperScalarCarryModuli
