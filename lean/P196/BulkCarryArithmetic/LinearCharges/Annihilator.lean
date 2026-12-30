import Std

/-! Exact, duplicate-free enumeration of every natural residue annihilated
by multiplication by A. The modulus is arbitrary and strictly positive. -/

namespace PaperBulkLinearCharges

def annihilatorSeeds (M A : Nat) : List Nat :=
  (List.range (Nat.gcd M A)).map (fun k => (M/Nat.gcd M A)*k)

theorem annihilator_iff (M A z : Nat) (hM : 0<M) :
    M∣A*z ↔ M/Nat.gcd M A∣z := by
  have hg : 0<Nat.gcd M A := Nat.gcd_pos_of_pos_left A hM
  have hm : Nat.gcd M A*(M/Nat.gcd M A)=M :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left M A)
  constructor
  · intro h
    have hh := (Nat.dvd_gcd_mul_iff_dvd_mul (k := M) (n := A) (m := z)).mpr h
    have hh' : Nat.gcd M A*(M/Nat.gcd M A)∣Nat.gcd M A*z := by
      rw [hm]
      exact hh
    exact Nat.dvd_of_mul_dvd_mul_left hg hh'
  · intro h
    apply Nat.dvd_gcd_mul_iff_dvd_mul.mp
    have hh := Nat.mul_dvd_mul_left (Nat.gcd M A) h
    rwa [hm] at hh

theorem annihilatorSeeds_nodup (M A : Nat) (hM : 0<M) : (annihilatorSeeds M A).Nodup := by
  have hs : 0<M/Nat.gcd M A := Nat.div_gcd_pos_of_pos_left A hM
  exact List.Pairwise.map (fun k => (M/Nat.gcd M A)*k)
    (fun _ _ h he => h (Nat.eq_of_mul_eq_mul_left hs he))
      (List.nodup_range : (List.range (Nat.gcd M A)).Nodup)

theorem annihilatorSeeds_length (M A : Nat) : (annihilatorSeeds M A).length=Nat.gcd M A := by
  simp [annihilatorSeeds]

theorem mem_annihilatorSeeds (M A z : Nat) (hM : 0<M) :
    z∈annihilatorSeeds M A ↔ z<M ∧ M∣A*z := by
  have hs : 0<M/Nat.gcd M A := Nat.div_gcd_pos_of_pos_left A hM
  have hm : (M/Nat.gcd M A)*Nat.gcd M A=M := Nat.div_mul_cancel (Nat.gcd_dvd_left M A)
  simp only [annihilatorSeeds,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,hk,he⟩
    have hlt := (Nat.mul_lt_mul_left hs).mpr hk
    rw [hm,he] at hlt
    exact ⟨hlt,(annihilator_iff M A z hM).mpr ⟨k,he.symm⟩⟩
  · rintro ⟨hlt,hd⟩
    obtain ⟨k,he⟩ := (annihilator_iff M A z hM).mp hd
    have hk : k<Nat.gcd M A := by
      have hh : (M/Nat.gcd M A)*k<(M/Nat.gcd M A)*Nat.gcd M A := by
        rw [hm,← he]
        exact hlt
      exact Nat.lt_of_mul_lt_mul_left hh
    exact ⟨k,hk,he.symm⟩

theorem annihilatorSeeds_exact (M A : Nat) (hM : 0<M) :
    (annihilatorSeeds M A).Nodup ∧
      (∀ z, z∈annihilatorSeeds M A ↔ z<M ∧ M∣A*z) ∧
      (annihilatorSeeds M A).length=Nat.gcd M A :=
  ⟨annihilatorSeeds_nodup M A hM,fun z => mem_annihilatorSeeds M A z hM,
    annihilatorSeeds_length M A⟩

end PaperBulkLinearCharges
