import P196.CarryPreimageTransducers.Repeated101100.Columns

/-! Complete binary carry words for arbitrary zero-overflow runs.  Both
directions use the existing exact carry-labelled canonical-root relation. -/

namespace P196.PaperParametricRoot

open PaperRepeated101100 PaperRootRun

def binary : List Bool → Nat
  | [] => 0
  | c :: cs => bit c * 2^cs.length + binary cs

theorem pow_pos (r : Nat) : 0 < 2^r := Nat.pow_pos (by decide)

theorem binary_bound (cs : List Bool) : binary cs < 2^cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have hp := pow_pos cs.length
    cases c <;> simp only [binary,bit,List.length_cons,Nat.pow_succ,
      Bool.false_eq_true,if_false,if_true,Nat.zero_mul,Nat.one_mul] <;> omega

theorem binary_injective (cs ds : List Bool) (hlen : cs.length=ds.length)
    (hval : binary cs=binary ds) : cs=ds := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all
  | cons c cs ih => cases ds with
    | nil => simp at hlen
    | cons d ds =>
      have hl : cs.length=ds.length := by simpa using hlen
      have hc := binary_bound cs
      have hd := binary_bound ds
      rw [← hl] at hd
      have hbits : c=d := by
        cases c <;> cases d <;> simp only [binary,bit,if_true,if_false,
          Bool.false_eq_true,Nat.zero_mul,Nat.one_mul,← hl] at hval
        all_goals first | rfl | omega
      subst d
      have hv : binary cs=binary ds := by
        simp only [binary,← hl] at hval
        omega
      rw [ih ds hl hv]

def bits : Nat → Nat → List Bool
  | 0,_ => []
  | r+1,u => decide (2^r ≤ u) :: bits r (u % 2^r)

theorem bits_length (r u : Nat) : (bits r u).length=r := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih => simp only [bits,List.length_cons,ih]

theorem bits_value (r u : Nat) (hu : u < 2^r) : binary (bits r u)=u := by
  induction r generalizing u with
  | zero =>
    have hz : u=0 := by simpa using hu
    subst u; rfl
  | succ r ih =>
    have hp := pow_pos r
    have hm := Nat.mod_lt u hp
    simp only [bits,binary,bits_length,ih _ hm]
    by_cases hle : 2^r ≤ u
    · simp only [hle,decide_true,bit,if_true,Nat.one_mul]
      rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (by
        rw [Nat.pow_succ] at hu
        omega)]
      omega
    · simp only [hle,decide_false,bit,Bool.false_eq_true,if_false,Nat.zero_mul,Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)

theorem bits_binary (cs : List Bool) : bits cs.length (binary cs)=cs :=
  binary_injective _ _ (bits_length _ _) (bits_value _ _ (binary_bound cs))

theorem zero_step_iff (b x y : Nat) (c : Bool) (hb : 2 ≤ b) :
    CarryStep b false x c y ↔ y=2*x+bit c ∧ y≤2*b-2 := by
  rw [carry_step_iff]
  constructor
  · rintro ⟨hx,hy,hd,he⟩
    change (x+bit c)/b=0 at hd
    have hlt : x+bit c<b := by
      have hq := (Nat.div_eq_iff (show 0<b by omega)).mp hd
      omega
    have hxl : x<b := by omega
    simp only [next,Bool.false_eq_true,if_false,Nat.mod_eq_of_lt hxl,
      Nat.mod_eq_of_lt hlt] at he
    exact ⟨by omega,hy⟩
  · rintro ⟨he,hy⟩
    have hc := bit_le c
    have hlt : x+bit c<b := by omega
    have hxl : x<b := by omega
    refine ⟨by omega,hy,?_,?_⟩
    · simpa only [bit,Bool.false_eq_true,if_false] using Nat.div_eq_of_lt hlt
    · simp only [next,Bool.false_eq_true,if_false,Nat.mod_eq_of_lt hxl,
        Nat.mod_eq_of_lt hlt]
      omega

theorem zero_run_affine (b q x y : Nat) (cs : List Bool)
    (hb : 2 ≤ b) (h : Run b (List.replicate q false) x cs y) :
    cs.length=q ∧ y=2^q*x+binary cs := by
  induction q generalizing x cs with
  | zero => cases cs with
    | nil => exact ⟨rfl,by simpa only [binary,Nat.pow_zero,Nat.one_mul,Nat.add_zero] using h.symm⟩
    | cons c cs => exact False.elim h
  | succ q ih => cases cs with
    | nil => exact False.elim h
    | cons c cs =>
      have hh : CarryStep b false x c (next b false x c) ∧
          Run b (List.replicate q false) (next b false x c) cs y := h
      have he := ((zero_step_iff b x _ c hb).mp hh.1).1
      obtain ⟨hl,hv⟩ := ih _ cs hh.2
      refine ⟨by simpa using congrArg Nat.succ hl,?_⟩
      rw [hv,he,binary,hl,Nat.pow_succ]
      simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      omega

theorem zero_run_of_affine (b x y : Nat) (cs : List Bool) (hb : 2 ≤ b)
    (hy : y≤2*b-2) (he : y=2^cs.length*x+binary cs) :
    Run b (List.replicate cs.length false) x cs y := by
  induction cs generalizing x with
  | nil => simpa only [Run,binary,List.length_nil,List.replicate_zero,Nat.pow_zero,
      Nat.one_mul,Nat.add_zero] using he.symm
  | cons c cs ih =>
    have hp : 1≤2^cs.length := pow_pos cs.length
    have hv : y=2^cs.length*(2*x+bit c)+binary cs := by
      simpa only [binary,List.length_cons,Nat.pow_succ,Nat.mul_add,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc] using he
    have hz : 2*x+bit c≤y := by
      have hm := Nat.mul_le_mul_right (2*x+bit c) hp
      simp only [Nat.one_mul] at hm
      omega
    have hs := (zero_step_iff b x (2*x+bit c) c hb).mpr ⟨rfl,by omega⟩
    have hn : next b false x c=2*x+bit c :=
      ((carry_step_iff _ _ _ _ _).mp hs).2.2.2.symm
    change CarryStep b false x c (next b false x c) ∧
      Run b (List.replicate cs.length false) (next b false x c) cs y
    rw [hn]
    exact ⟨hs,ih _ hv⟩

theorem zero_run_bits (b q x u : Nat) (hb : 2≤b) (hu : u<2^q)
    (hy : 2^q*x+u≤2*b-2) :
    Run b (List.replicate q false) x (bits q u) (2^q*x+u) := by
  have hh := zero_run_of_affine b x (2^q*x+u) (bits q u) hb hy
    (by rw [bits_length,bits_value q u hu])
  simpa only [bits_length] using hh

end P196.PaperParametricRoot
