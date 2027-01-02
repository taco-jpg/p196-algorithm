import P196.Drafts.ModularDynamics.Autonomy.LeadingWitness

namespace FixedMultiplierBinary
open DecimalDigits Lychrel196
open ModularAutonomy (value_lt_pow canonical_pow_bounds canonical_of_pow_bounds canonical_lead_of_interval)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

def Binary (b : Nat) : Prop :=
  ∃ d L, Canonical b d L ∧ ∀ i, i < L → d i ≤ 1

def Class (c n : Nat) : Prop := ∃ b, Binary b ∧ n = c * b

def lead (n : Nat) : Nat := reverse10 n % 10

theorem binary_pos {b : Nat} (hb : Binary b) : 0 < b := by
  obtain ⟨d,L,hc,_⟩ := hb
  rw [←hc.2.2.2]
  exact value_positive d L hc.1 hc.2.2.1

theorem class_pos {c n : Nat} (hc : 0 < c) (hn : Class c n) : 0 < n := by
  obtain ⟨b,hb,rfl⟩ := hn
  exact Nat.mul_pos hc (binary_pos hb)

theorem binary_bound (d : Nat → Nat) (L : Nat)
    (hd : ∀ i, i < L → d i ≤ 1) : 9 * value d L < 10 ^ L := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    have hprev := ih (fun i hi => hd i (by omega))
    have htop := Nat.mul_le_mul_right (10 ^ L) (hd L (by omega))
    simp only [Nat.one_mul] at htop
    simp only [value, Nat.pow_succ, Nat.mul_add]
    omega

theorem binary_units {b : Nat} (hb : Binary b) : b % 10 = 0 ∨ b % 10 = 1 := by
  obtain ⟨d,L,hc,hb⟩ := hb
  have hL := hc.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have h0 := hb 0 (by omega)
  rw [←hc.2.2.2, value_shift]
  omega

theorem class_units {c n : Nat} (hn : Class c n) :
    n % 10 = 0 ∨ n % 10 = c % 10 := by
  obtain ⟨b,hb,rfl⟩ := hn
  rw [Nat.mul_mod]
  rcases binary_units hb with h|h
  · rw [h]; simp
  · rw [h]; simp

theorem lead_interval (n k a : Nat) (ha : 0 < a) (ha9 : a ≤ 9)
    (hlo : a * 10 ^ k ≤ n) (hhi : n < (a+1) * 10 ^ k) : lead n = a := by
  have hlo' := Nat.mul_le_mul_right (10 ^ k) (show 1 ≤ a by omega)
  have hhi' := Nat.mul_le_mul_right (10 ^ k) (show a+1 ≤ 10 by omega)
  simp only [Nat.one_mul] at hlo'
  obtain ⟨d,hc⟩ := canonical_of_pow_bounds n (k+1) (by omega)
    (by simp only [Nat.add_sub_cancel]; omega)
    (by rw [Nat.pow_succ, Nat.mul_comm]; omega)
  rw [lead, AstraModular.reverse10_mod10 n d (k+1) hc]
  simpa only [Nat.add_sub_cancel] using canonical_lead_of_interval n k a d hc hlo hhi

theorem lead_bounds {n : Nat} (hn : 0 < n) : 0 < lead n ∧ lead n ≤ 9 := by
  obtain ⟨d,L,hc⟩ := canonical_exists n hn
  have hL := hc.1
  rw [lead, AstraModular.reverse10_mod10 n d L hc]
  exact ⟨hc.2.2.1,hc.2.1 (L-1) (by omega)⟩

-- The fixed scalar permits adjacent leading digits, or the wrap 9/1.
theorem leading_envelope (c : Nat) (hc : 0 < c) :
    (∃ a, 1 ≤ a ∧ a ≤ 9 ∧
      ∀ n, Class c n → lead n = a ∨ lead n = a+1) ∨
    (∀ n, Class c n → lead n = 9 ∨ lead n = 1) := by
  obtain ⟨d,L,hcd⟩ := canonical_exists c hc
  have hL := hcd.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  let P := 10^k
  let a := d k
  have ha : 0 < a := by simpa [a] using hcd.2.2.1
  have ha9 : a ≤ 9 := hcd.2.1 k (by omega)
  have hp : 0 < P := Nat.pow_pos (by decide)
  have hval : c = value d k + a*P := hcd.2.2.2.symm
  have hrest : value d k < P := value_lt_pow d k (fun i hi => hcd.2.1 i (by omega))
  have hclo : a*P ≤ c := by omega
  have hchi : c < (a+1)*P := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hcmax : c < 10*P := by
    have h := Nat.mul_le_mul_right P (show a+1 ≤ 10 by omega)
    omega
  have common : ∀ n, Class c n → ∃ j, let X := 10^(k+j)
       ∃ z, 9*n < 10*z ∧ a*X ≤ z ∧ z < (a+1)*X ∧ z < 10*X ∧
         (c ≤ 9*P → z ≤ 9*X) ∧ (9*P < c → 9*X < z) ∧ z ≤ n := by
    intro n hn
    obtain ⟨b,⟨e,M,hbe,hbd⟩,rfl⟩ := hn
    have hM := hbe.1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    let Q := 10^j
    let X := 10^(k+j)
    have hq : 0 < Q := Nat.pow_pos (by decide)
    have hX : X = P*Q := Nat.pow_add 10 k j
    have hlo : Q ≤ b := by
      simpa [Q] using (canonical_pow_bounds b e (j+1) hbe).1
    have hhi : 9*b < 10*Q := by
      rw [←hbe.2.2.2]
      simpa [Q, Nat.pow_succ, Nat.mul_comm] using binary_bound e (j+1) hbd
    refine ⟨j,c*Q,?_ ,?_,?_,?_,?_,?_,?_⟩
    · have h := Nat.mul_lt_mul_of_pos_left hhi hc
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    · rw [Nat.pow_add,←Nat.mul_assoc]; exact Nat.mul_le_mul_right Q hclo
    · rw [Nat.pow_add,←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hchi hq
    · rw [Nat.pow_add,←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hcmax hq
    · intro h; rw [Nat.pow_add,←Nat.mul_assoc]; exact Nat.mul_le_mul_right Q h
    · intro h; rw [Nat.pow_add,←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h hq
    · exact Nat.mul_le_mul_left c hlo
  by_cases hcase : c ≤ 9*P
  · left
    refine ⟨a,by omega,ha9,?_⟩
    intro n hn
    obtain ⟨j,z,hnz,hlo,hhi,hmax,hz,_,hzn⟩ := common n hn
    let X := 10^(k+j)
    change 9*n < 10*z at hnz
    change a*X ≤ z at hlo
    change z < (a+1)*X at hhi
    change (c ≤ 9*P → z ≤ 9*X) at hz
    have hz9:=hz hcase
    have hNlo : a*X ≤ n := by omega
    have hNhi : n < (a+2)*X := by
      rw [Nat.add_mul]
      have hhi' : z < a*X+X := by simpa [Nat.add_mul] using hhi
      omega
    have hNmax : n < 10*X := by omega
    by_cases hh : n < (a+1)*X
    · exact Or.inl (lead_interval n (k+j) a ha ha9 hNlo hh)
    · have h1 : a+1 ≤ 9 := by
        by_cases he : a=9
        · rw [he] at hh
          omega
        · omega
      have h2 : n < (a+1+1)*X := by simpa [Nat.add_assoc] using hNhi
      have hlo2 : (a+1)*X ≤ n := by omega
      exact Or.inr (lead_interval n (k+j) (a+1) (by omega) h1 hlo2 h2)
  · right
    intro n hn
    obtain ⟨j,z,hnz,hlo,hhi,hmax,_,hz,hzn⟩ := common n hn
    let X := 10^(k+j)
    change z < 10*X at hmax
    change (9*P < c → 9*X < z) at hz
    have hNlo : 9*X ≤ n := by have h:=hz (by omega); omega
    have hNmax : n < 20*X := by omega
    by_cases hh : n < 10*X
    · exact Or.inl (lead_interval n (k+j) 9 (by decide) (by decide) hNlo hh)
    · apply Or.inr
      apply lead_interval n (k+j+1) 1 (by decide) (by decide)
      · simp only [Nat.pow_succ, Nat.one_mul]; omega
      · simp only [Nat.pow_succ]; omega

theorem step_units (n : Nat) :
    step n % 10 = (n % 10 + lead n) % 10 := by
  simp only [step,lead,Nat.add_mod,Nat.mod_mod]

theorem step_growth_head {n : Nat} (hn : 0 < n)
    (hs : n % 10 + lead n = 10) : lead (step n) = 1 := by
  obtain ⟨d,L,hc⟩ := canonical_exists n hn
  have hL:=hc.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hlead : lead n = d k := by
    rw [lead,AstraModular.reverse10_mod10 n d (k+1) hc]
    simp
  have hd0 := hc.2.1 0 (by omega)
  have hu : n % 10 = d 0 := by
    rw [←hc.2.2.2,value_shift]
    omega
  have hr : reverse10 n = value (reflected d (k+1)) (k+1) := by
    rw [←hc.2.2.2,reverse10_value d (k+1) hc.2.1 (Or.inr hc.2.2.1)]
  have hnv : n = value d k + d k * 10^k := hc.2.2.2.symm
  have hrv : reverse10 n = value (reflected d (k+1)) k + d 0 * 10^k := by
    rw [hr]
    simp [value,reflected]
  have htop : d k + d 0 = 10 := by omega
  have hm := congrArg (fun x : Nat => x*10^k) htop
  simp only [Nat.add_mul] at hm
  have h1 : 10*10^k ≤ step n := by
    unfold step
    omega
  have h2 := (canonical_pow_bounds n d (k+1) hc).2
  have h3 : reverse10 n < 10^(k+1) := by
    rw [hr]
    apply value_lt_pow
    intro i hi
    exact hc.2.1 (k+1-1-i) (by omega)
  apply lead_interval (step n) (k+1) 1 (by decide) (by decide)
  · simp only [Nat.one_mul,Nat.pow_succ]; omega
  · unfold step
    simp only [Nat.pow_succ] at h2 h3 ⊢
    omega

theorem step_low_head {n : Nat} (hn : 0 < n)
    (hu : n % 10 = 0) (hl : lead n = 1) :
    lead (step n) = 1 ∨ lead (step n) = 2 := by
  obtain ⟨d,L,hc⟩ := canonical_exists n hn
  have hL:=hc.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hlead : d k = 1 := by
    rw [lead,AstraModular.reverse10_mod10 n d (k+1) hc] at hl
    simpa using hl
  have hd0 := hc.2.1 0 (by omega)
  have hu0 : d 0 = 0 := by
    rw [←hc.2.2.2,value_shift] at hu
    omega
  have hr : reverse10 n = value (reflected d (k+1)) (k+1) := by
    rw [←hc.2.2.2,reverse10_value d (k+1) hc.2.1 (Or.inr hc.2.2.1)]
  have hnv : n = value d k + d k*10^k := hc.2.2.2.symm
  have hrv : reverse10 n = value (reflected d (k+1)) k := by
    rw [hr]; simp [value,reflected,hu0]
  have h1 := value_lt_pow d k (fun i hi => hc.2.1 i (by omega))
  have h2 := value_lt_pow (reflected d (k+1)) k
    (fun i hi => hc.2.1 (k+1-1-i) (by omega))
  have hlo : 10^k ≤ step n := by
    unfold step; rw [hnv,hlead,Nat.one_mul]; omega
  have hhi : step n < 3*10^k := by
    unfold step; rw [hrv,hnv,hlead,Nat.one_mul]; omega
  by_cases hh : step n < 2*10^k
  · exact Or.inl (lead_interval (step n) k 1 (by decide) (by decide) (by simpa) (by simpa))
  · exact Or.inr (lead_interval (step n) k 2 (by decide) (by decide) (by omega) (by simpa))

theorem edge_toggle {c n : Nat} (hc : 0 < c) (hn : Class c n)
    (hm : Class c (step n)) :
    0 < c % 10 ∧
    ((n % 10 = 0 ∧ lead n = c%10 ∧ step n %10 = c%10) ∨
    (n % 10 = c%10 ∧ lead n + c%10 = 10 ∧ step n %10 = 0)) := by
  have hl := lead_bounds (class_pos hc hn)
  have h := step_units n
  have hu := class_units hn
  have hv := class_units hm
  have hd := Nat.mod_lt c (by decide : 0<10)
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> omega

theorem no_three_edges (c n : Nat) (hc : 0 < c) (h0 : Class c n)
    (h1 : Class c (step n)) (h2 : Class c (step (step n)))
    (h3 : Class c (step (step (step n)))) : False := by
  have e0 := edge_toggle hc h0 h1
  have e1 := edge_toggle hc h1 h2
  have e2 := edge_toggle hc h2 h3
  have p0 := class_pos hc h0
  have p1 := class_pos hc h1
  have p2 := class_pos hc h2
  rcases leading_envelope c hc with ⟨a,ha,ha9,he⟩|he
  · have a0 := he n h0
    have a1 := he (step n) h1
    have a2 := he (step (step n)) h2
    have hd : c%10=5 := by
      rcases e0.2 with e0|e0 <;> rcases e1.2 with e1|e1 <;>
        rcases a0 with a0|a0 <;> rcases a1 with a1|a1 <;> omega
    have b0 : lead n=5 := by rcases e0.2 with e|e <;> omega
    have b1 : lead (step n)=5 := by rcases e1.2 with e|e <;> omega
    have b2 : lead (step (step n))=5 := by rcases e2.2 with e|e <;> omega
    rcases e0.2 with e|e
    · have hg := step_growth_head p1 (by omega : step n%10+lead (step n)=10)
      omega
    · have hg := step_growth_head p0 (by omega : n%10+lead n=10)
      omega
  · have a0 := he n h0
    have a1 := he (step n) h1
    have a2 := he (step (step n)) h2
    have hd : c%10=1 ∨ c%10=9 := by
      rcases e0.2 with e|e <;> rcases a0 with a0|a0 <;> omega
    rcases hd with hd|hd
    · rcases e0.2 with e|e
      · have hh := step_low_head p0 e.1 (by omega)
        rcases e1.2 with e1|e1 <;> omega
      · have hg := step_growth_head p0 (by omega : n%10+lead n=10)
        have hh := step_low_head p1 (by omega) hg
        rcases e1.2 with e1|e1 <;> rcases e2.2 with e2|e2 <;> omega
    · rcases e0.2 with e|e
      · have hsum : step n%10+lead (step n)=10 := by rcases e1.2 with e1|e1 <;> omega
        have hg := step_growth_head p1 hsum
        rcases e1.2 with e1|e1 <;> rcases e2.2 with e2|e2 <;> omega
      · have hg := step_growth_head p0 (by omega : n%10+lead n=10)
        rcases e1.2 with e1|e1 <;> omega

theorem not_closed (c : Nat) (hc : 0 < c) (n : Nat) (hn : Class c n)
    (hclosed : ∀ m, Class c m → Class c (step m)) : False :=
  no_three_edges c n hc hn (hclosed n hn)
    (hclosed _ (hclosed n hn)) (hclosed _ (hclosed _ (hclosed n hn)))

#print axioms no_three_edges
#print axioms not_closed

end FixedMultiplierBinary

