import P196.Dynamics.RepunitQuotients.SecondDivisors.ScalarInt

/-! Exact scalar consequences of a larger repunit factor in the actual
second addition. The target quotient is unrestricted. -/
namespace PaperX07SecondDivisors

open PaperX07Rigidity X07GuardBridge Lychrel196

theorem ten_power_mod81 (n : Nat) : 10^n%81=(1+9*n)%81 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    have h10 : 10%81=10 := by decide
    rw [h10]
    omega

theorem width_mod9_from_C (h C : Nat) (hh : 0<h)
    (hCeq : 9*C=5*(10^(h+1)-1)) (hC9 : C%9=2) : h%9=3 := by
  have hp81 := ten_power_mod81 h
  have hH : 0<10^h := Nat.pow_pos (by decide : 0<10)
  rw [Nat.pow_succ] at hCeq
  omega

set_option maxHeartbeats 100000 in
theorem second_factor_scale (h q j Q : Nat) (e : CanonicalExit h q)
    (hj : 0<j) (hQ : 0<Q)
    (hret : step (step ((10^h-1)*q))=(10^h*10^j-1)*Q)
    (hdeltaLower : e.δ%10=5 → 4*10^h<10*e.δ) :
    e.z=0 ∧ j=1 ∧ e.δ%10=5 ∧ 9*Q=5*(10^h-1) ∧
      9*e.C=5*(10^(h+1)-1) ∧ h%9=3 := by
  let H := 10^h
  let K := 10^(h-e.z)
  let U := 10^e.z
  let R := 10^(h-2*e.z)
  let T := 10^j
  let d := paddedReverse h e.δ
  let Z := step (step ((10^h-1)*q))
  have hw := e.width
  have hh : 0<h := by omega
  have hH100 : 100≤H := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2≤h by omega)
  have hKpos : 0<K := Nat.pow_pos (by decide : 0 < 10)
  have hUpos : 0<U := Nat.pow_pos (by decide : 0 < 10)
  have hT10 : 10≤T := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1≤j by omega)
  have hTc : T=10 ∨ 100≤T := by
    by_cases he : j=1
    · left; simp [T,he]
    · right; exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 2≤j by omega)
  have hKH : K≤H := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le h e.z)
  have hδH : e.δ<H := Nat.lt_of_lt_of_le e.delta_bound hKH
  have hHU : H=U*K := by
    dsimp [H,U,K]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hKU : K=U*R := by
    dsimp [K,U,R]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hUs : U=1 ∨ 10≤U := by
    by_cases he : e.z=0
    · left; simp [U,he]
    · right; exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 1≤e.z by omega)
  have hUunits : U=1 ∨ U%10=0 := by
    by_cases he : e.z=0
    · left; simp [U,he]
    · right; exact ten_power_units e.z (by omega)
  have hHu := ten_power_units h hh
  have hTu := ten_power_units j hj
  have hKu := ten_power_units (h-e.z) (by omega)
  have hRu := ten_power_units (h-2*e.z) (by omega)
  change H%10=0 at hHu
  change T%10=0 at hTu
  change K%10=0 at hKu
  change R%10=0 at hRu
  obtain ⟨c,hc⟩ := e.C_div
  change e.C=U*c at hc
  have hp := e.P_factor
  change e.P=U*e.p at hp
  have hCP := e.C_balance
  change e.C+e.P=11*K at hCP
  have hcp : c+e.p=11*R := by
    apply Nat.mul_left_cancel hUpos
    calc
      U*(c+e.p) = e.C+e.P := by rw [Nat.mul_add,← hc,← hp]
      _ = 11*K := hCP
      _ = U*(11*R) := by rw [hKU]; ac_rfl
  have hcunit : c%10≠0 := by
    have hm := congrArg (fun x : Nat => x%10) hcp
    dsimp only at hm
    rw [Nat.add_mod,Nat.mul_mod,hRu] at hm
    have hu := e.P_unit_digit
    omega
  have hPδ := e.P_balance
  change e.P+e.δ=10*d at hPδ
  have hvalδ := e.delta_factor
  change e.δ=U*e.u at hvalδ
  have hZ : Z+H*e.P+e.C=11*H*H := by
    dsimp [Z,H]
    rw [e.first_step]
    exact actual_second_balance h e.δ e.z e.u e.P e.C e.width e.delta_pos
      hδH e.unit_pos e.unit_digit e.delta_factor e.P_balance e.C_balance
  have hZint := congrArg (fun n : Nat => (n : Int)) hZ
  simp only [Int.natCast_add,Int.natCast_mul] at hZint
  have heI := congrArg (fun n : Nat => (n : Int)) hret
  change (Z : Int)=(((H*T-1)*Q : Nat) : Int) at heI
  have hproduct : 0<H*T := Nat.mul_pos (by omega) (by omega)
  have hsub : ((H*T-1 : Nat) : Int)=(H : Int)*T-1 := by omega
  simp only [Int.natCast_mul,hsub] at heI
  have hHUI := congrArg (fun n : Nat => (n : Int)) hHU
  have hKUI := congrArg (fun n : Nat => (n : Int)) hKU
  have hCI := congrArg (fun n : Nat => (n : Int)) hc
  have hδI := congrArg (fun n : Nat => (n : Int)) hvalδ
  simp only [Int.natCast_mul] at hHUI hKUI hCI hδI
  have hlead := reverse_leading_scaled h e.δ hh
  have hloI := Int.ofNat_le.mpr hlead.1
  have hhiI := Int.ofNat_lt.mpr hlead.2
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one,Int.ofNat_emod] at hloI hhiI
  obtain ⟨hU1,hT1,hδ5,hQfinal,hCfinal⟩ := second_factor_constraints
    H K U R T Q e.δ d e.P e.C c e.u Z
    (by omega) (by omega) (by omega)
    (by rcases hTc with h | h; left; omega; right; omega)
    (by omega) (by have := e.P_pos; omega) (by have := e.C_lower; omega)
    (by have := e.C_bound; omega) (by have := e.delta_pos; omega) (by omega)
    (by omega) (by omega) hHUI hKUI
    (by rcases hUs with h | h; left; omega; right; omega)
    (by rcases hUunits with h | h; left; omega; right; omega)
    (by omega) (by omega) (by omega) (by omega) hCI (by omega) hδI
    (by have := e.unit_digit; omega) hloI hhiI
    (by intro hf; have hl := hdeltaLower (by omega); change 4*H<10*e.δ at hl; omega)
    hZint heI
  have hz0 : e.z=0 := by
    by_cases hz : e.z=0
    · exact hz
    · have hb : 10≤U := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1≤e.z by omega)
      omega
  have hj1 : j=1 := by
    by_cases he : j=1
    · exact he
    · have hb : 100≤T := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2≤j by omega)
      omega
  have hQeq : 9*Q=5*(10^h-1) := by change 9*Q=5*(H-1); omega
  have hCeq : 9*e.C=5*(10^(h+1)-1) := by
    rw [Nat.pow_succ]
    change 9*e.C=5*(H*10-1)
    omega
  have hmod : h%9=3 := width_mod9_from_C h e.C hh hCeq e.C_mod9
  exact ⟨hz0,hj1,by omega,hQeq,hCeq,hmod⟩

#print axioms ten_power_mod81
#print axioms second_factor_scale

end PaperX07SecondDivisors
