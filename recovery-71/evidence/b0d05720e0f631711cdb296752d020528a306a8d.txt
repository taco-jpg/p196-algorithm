import P196.Periodic.Bulk.BulkArithmetic.Orders

/-! Existence of recurrent interior symbols, including the power-of-two
obstruction for b-1. This is bulk compatibility, not a finite-word return. -/

namespace PaperBulkArithmetic

theorem positive_two_part (n : Nat) (hn : 0<n) :
    ∃ v u, n=2^v*u ∧ u%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases ho : n%2=1
      · exact ⟨0,n,by simp,ho⟩
      · have hz : n%2=0 := by omega
        have hh := Nat.mod_add_div n 2
        have hn' : 0<n/2 := by omega
        obtain ⟨v,u,he,hu⟩ := ih (n/2) (Nat.div_lt_self hn (by omega)) hn'
        refine ⟨v+1,u,?_,hu⟩
        calc
          n=2*(n/2) := by omega
          _=2*(2^v*u) := by rw [he]
          _=2^(v+1)*u := by rw [Nat.pow_succ]; ac_rfl

theorem base_two_part (b : Nat) (hb : 2≤b) :
    ∃ v u, 1≤v ∧ modulus b=2^v*u ∧ u%2=1 := by
  obtain ⟨v,u,he,hu⟩ := positive_two_part (b-1) (by omega)
  exact ⟨v+1,u,by omega,by unfold modulus; rw [he,Nat.pow_succ]; ac_rfl,hu⟩

theorem neutral_not_two_part (b v u : Nat) (hM : modulus b=2^v*u)
    (hu : u%2=1) : ¬2^v∣b-1 := by
  rintro ⟨k,hk⟩
  have he : 2^v*u=2^v*(2*k) := by
    calc
      2^v*u=2*(b-1) := hM.symm
      _=2*(2^v*k) := by rw [hk]
      _=2^v*(2*k) := by ac_rfl
  have hh := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) he
  omega

theorem exists_periodic_iff_odd_part (b v u : Nat) (hb : 2≤b)
    (hM : modulus b=2^v*u) (hu : u%2=1) :
    (∃ s, Interior b s ∧ Periodic b s) ↔ 1<u := by
  constructor
  · rintro ⟨s,hs,hr⟩
    have hd := (periodic_iff_two_part b s v u hb hs hM hu).mp hr
    have hh := Nat.le_of_dvd hs.1 hd
    have hu0 : 0<u := by omega
    by_cases h1 : u=1
    · have he : modulus b=2^v := by simpa [h1] using hM
      have := hs.2.1
      omega
    · omega
  · intro hu'
    have hp := Nat.two_pow_pos v
    have hlt : 2^v<modulus b := by
      rw [hM]
      simpa using Nat.mul_lt_mul_of_pos_left hu' hp
    have hn : 2^v≠b-1 := by
      intro he
      exact neutral_not_two_part b v u hM hu ⟨1,by simp [he]⟩
    have hs : Interior b (2^v) := ⟨hp,hlt,hn⟩
    exact ⟨2^v,hs,(periodic_iff_two_part b (2^v) v u hb hs hM hu).mpr (Nat.dvd_refl _)⟩

theorem odd_divisor_power_two (u a : Nat) (hu : u%2=1) (hd : u∣2^a) : u=1 := by
  have hg : Nat.gcd u (2^a)=1 := Nat.gcd_pow_right_of_gcd_eq_one
    (by rw [Nat.gcd_comm]; exact odd_gcd_two u hu)
  have h := Nat.dvd_gcd (Nat.dvd_refl u) hd
  rw [hg] at h
  exact Nat.eq_one_of_dvd_one h

theorem odd_part_one_iff_power_two (b v u : Nat) (hb : 2≤b) (hv : 1≤v)
    (hM : modulus b=2^v*u) (hu : u%2=1) : u=1 ↔ ∃ a, b-1=2^a := by
  have _ := hb
  constructor
  · intro h1
    refine ⟨v-1,?_⟩
    have hp : 2^v=2^(v-1)*2 := by rw [←Nat.pow_succ]; congr 1 <;> omega
    unfold modulus at hM
    rw [h1,Nat.mul_one,hp] at hM
    omega
  · rintro ⟨a,ha⟩
    apply odd_divisor_power_two u (a+1) hu
    refine ⟨2^v,?_⟩
    have he : modulus b=2^(a+1) := by unfold modulus; rw [ha,Nat.pow_succ]; ac_rfl
    rw [←he,hM]
    ac_rfl

/-- A recurrent nonneutral interior bulk exists exactly when b-1 is not a
power of two. No assertion about interfaces or ordinary returning integers. -/
theorem exists_periodic_iff_not_power_two (b : Nat) (hb : 2≤b) :
    (∃ s, Interior b s ∧ Periodic b s) ↔ ¬∃ a, b-1=2^a := by
  obtain ⟨v,u,hv,hM,hu⟩ := base_two_part b hb
  rw [exists_periodic_iff_odd_part b v u hb hM hu,
    ←odd_part_one_iff_power_two b v u hb hv hM hu]
  omega

theorem power_two_base_recurrence (a s : Nat) (ha : 2≤a)
    (hs : Interior (2^a) s) :
    Periodic (2^a) s ↔ 2∣s := by
  have hb : 2≤2^a := by have := Nat.one_lt_two_pow (show a≠0 by omega); omega
  simpa using periodic_iff_two_part (2^a) s 1 (2^a-1) hb hs (by rfl) (pow_pred_odd a (by omega))

theorem power_two_base_period_divides (a s : Nat) (ha : 2≤a)
    (hs : Interior (2^a) s) (hr : Periodic (2^a) s) :
    orderTwo (denominator (modulus (2^a)) s)∣a := by
  have hb : 2≤2^a := by have := Nat.one_lt_two_pow (show a≠0 by omega); omega
  have hu := pow_pred_odd a (show 0<a by omega)
  have hd := (power_two_base_recurrence a s ha hs).mp hr
  have he : Path (2^a) s s a := (labeled_return_iff _ _ _ hb hs).mpr
    (denominator_divides_odd_part (modulus (2^a)) s 1 (2^a-1)
      (by unfold modulus; omega) (by rfl) (by simpa using hd))
  exact (labeled_return_divisibility (2^a) s 1 (2^a-1) hb hs (by rfl) hu hr a).mp he

end PaperBulkArithmetic

#print axioms PaperBulkArithmetic.base_two_part
#print axioms PaperBulkArithmetic.exists_periodic_iff_odd_part
#print axioms PaperBulkArithmetic.exists_periodic_iff_not_power_two
#print axioms PaperBulkArithmetic.power_two_base_recurrence
#print axioms PaperBulkArithmetic.power_two_base_period_divides
