import P196.K1Finite.K1Twist

/-! Exact odd-overflow reduction for the stored lattices, with no physical-centre
or actual-196 conclusion. -/
namespace K1Twist

def OddComplement (L : Lat) (t d e : Nat) : Prop :=
  L.G t d % 2 = 1 ∧ L.mis t d ((L.G t d + 1 - e) / 2) = 0

theorem reduce_positive_remainder (L : Lat) (hp : 0 < L.p) (c : Nat)
    (hLc : L.L = L.p * c) (hLpos : 0 < L.L)
    (hG : ∀ t, t < L.p → L.G t L.p = L.S)
    (hc : (c * L.S) % (2 * L.m) = 0) (t d : Nat) (hd : 1 ≤ d) :
    ∃ d0 X, 1 ≤ d0 ∧ d0 ≤ L.L ∧ d0 = (d - 1) % L.L + 1 ∧
      d % L.L = d0 % L.L ∧ (t + d) % L.p = (t + d0) % L.p ∧
      L.G t d = L.G t d0 + 2 * (L.m * X) := by
  let q := (d - 1) / L.L
  let d0 := (d - 1) % L.L + 1
  have hdiv := Nat.div_add_mod (d - 1) L.L
  have hrem := Nat.mod_lt (d - 1) hLpos
  have hd' : d = L.L * q + d0 := by
    dsimp [q, d0]
    omega
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hc
  have hLq : L.L * q = (c * q) * L.p := by
    rw [hLc]
    simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  refine ⟨d0, u * q, by dsimp [d0]; omega,
    by dsimp [d0]; omega, rfl, ?_, ?_, ?_⟩
  · rw [hd', Nat.add_comm, Nat.add_mul_mod_self_left]
  · rw [hd', hLq, ← Nat.add_assoc, Nat.add_assoc t,
      Nat.add_comm (c * q * L.p) d0, ← Nat.add_assoc,
      Nat.add_mul_mod_self_right]
  · rw [hd', G_add, hLq, G_period L hp hG]
    have e : (t + (c * q) * L.p) % L.p = t % L.p := by
      rw [Nat.add_mul_mod_self_right]
    rw [e, G_mod]
    have hperiod : c * q * L.S = 2 * (L.m * (u * q)) := by
      calc
        c * q * L.S = (c * L.S) * q := by
          simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        _ = (2 * L.m * u) * q := by rw [hu]
        _ = 2 * (L.m * (u * q)) := by
          simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    omega

theorem half_shift_mod (g m X e : Nat) (he : e ≤ 1) :
    ((g + 2 * (m * X) + 1 - e) / 2) % m =
      ((g + 1 - e) / 2) % m := by
  have hs : (g + 2 * (m * X) + 1 - e) / 2 =
      (g + 1 - e) / 2 + m * X := by omega
  rw [hs, Nat.add_mul_mod_self_left]

theorem oddComplement_congr (L : Lat) (t d d0 X e : Nat) (he : e ≤ 1)
    (hrow : (t + d) % L.p = (t + d0) % L.p)
    (hG : L.G t d = L.G t d0 + 2 * (L.m * X)) :
    OddComplement L t d e ↔ OddComplement L t d0 e := by
  have hpar : L.G t d % 2 = L.G t d0 % 2 := by omega
  have hmis : L.mis t d ((L.G t d + 1 - e) / 2) =
      L.mis t d0 ((L.G t d0 + 1 - e) / 2) := by
    apply mis_congr L t d d0 _ _ hrow
    rw [hG]
    exact half_shift_mod (L.G t d0) L.m X e he
  unfold OddComplement
  rw [hpar, hmis]

theorem oddComplement_positive_iff (L : Lat) (hp : 0 < L.p) (c : Nat)
    (hLc : L.L = L.p * c) (hLpos : 0 < L.L)
    (hG : ∀ t, t < L.p → L.G t L.p = L.S)
    (hc : (c * L.S) % (2 * L.m) = 0)
    (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    OddComplement L t d e ↔
      OddComplement L t ((d - 1) % L.L + 1) e := by
  obtain ⟨d0, X, _, _, hd0, _, hrow, hperiod⟩ :=
    reduce_positive_remainder L hp c hLc hLpos hG hc t d hd
  subst d0
  exact oddComplement_congr L t d _ X e he hrow hperiod

theorem mis_start_mod (L : Lat) (t d s : Nat) :
    L.mis (t % L.p) d s = L.mis t d s := by
  unfold Lat.mis Lat.row
  rw [Nat.mod_mod, Nat.mod_add_mod]

theorem oddComplement_start_mod (L : Lat) (t d e : Nat) :
    OddComplement L (t % L.p) d e ↔ OddComplement L t d e := by
  simp only [OddComplement, G_mod, mis_start_mod]

end K1Twist

#print axioms K1Twist.reduce_positive_remainder
#print axioms K1Twist.half_shift_mod
#print axioms K1Twist.oddComplement_congr
#print axioms K1Twist.oddComplement_positive_iff
#print axioms K1Twist.mis_start_mod
#print axioms K1Twist.oddComplement_start_mod

