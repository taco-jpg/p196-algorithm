import P196.Certificates.Graphs.FiniteArithmetic.Finite

/-! Signed integer rows, binary digit extraction, and the exact invariant
box. No coefficient sign or nonzero-dimension assumption is imposed. -/

namespace PaperFiniteArithmetic

def sumI : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + sumI (fun i : Fin n => f i.succ)

theorem sumI_ofFn {n : Nat} (f : Fin n → Int) : sumI f = (List.ofFn f).sum := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI,List.ofFn_succ,List.sum_cons,ih]

def dot {d : Nat} (a : Fin d → Int) (z : Fin d → Nat) : Int :=
  sumI (fun j => a j * (z j : Int))

def absMass : {d : Nat} → (Fin d → Int) → Nat
  | 0, _ => 0
  | d+1, a => (a 0).natAbs + absMass (fun j : Fin d => a j.succ)

theorem absMass_ofFn {d : Nat} (a : Fin d → Int) :
    absMass a = (List.ofFn (fun j => (a j).natAbs)).sum := by
  induction d with
  | zero => simp [absMass]
  | succ d ih => simp only [absMass,List.ofFn_succ,List.sum_cons,ih]

theorem dot_zero {d : Nat} (a : Fin d → Int) : dot a (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change a 0*0+dot (fun j => a j.succ) (fun _ => 0)=0
    rw [ih,Int.mul_zero,Int.add_zero]

def combine {d : Nat} (u z : Fin d → Nat) : Fin d → Nat := fun j => u j+2*z j

theorem dot_combine {d : Nat} (a : Fin d → Int) (u z : Fin d → Nat) :
    dot a (combine u z) = dot a u + 2*dot a z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change a 0*((u 0+2*z 0 : Nat) : Int)+
      dot (fun j => a j.succ) (combine (fun j => u j.succ) (fun j => z j.succ)) =
      a 0*(u 0 : Int)+dot (fun j => a j.succ) (fun j => u j.succ)+
      2*(a 0*(z 0 : Int)+dot (fun j => a j.succ) (fun j => z j.succ))
    rw [ih,Int.natCast_add,Int.natCast_mul]
    simp [Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,
      Int.add_assoc,Int.add_comm,Int.add_left_comm]

def bit {d : Nat} (z : Fin d → Nat) : Fin d → Nat := fun j => z j%2
def half {d : Nat} (z : Fin d → Nat) : Fin d → Nat := fun j => z j/2

theorem bit_lt_two {d : Nat} (z : Fin d → Nat) (j : Fin d) : bit z j < 2 :=
  Nat.mod_lt _ (by decide)

theorem combine_bit_half {d : Nat} (z : Fin d → Nat) : combine (bit z) (half z)=z := by
  funext j
  exact Nat.mod_add_div (z j) 2

theorem dot_split {d : Nat} (a : Fin d → Int) (z : Fin d → Nat) :
    dot a z = dot a (bit z)+2*dot a (half z) := by
  rw [← dot_combine,combine_bit_half]

theorem dot_binary_bounds {d : Nat} (a : Fin d → Int) (u : Fin d → Nat)
    (hu : ∀ j, u j<2) : -(absMass a : Int) ≤ dot a u ∧ dot a u ≤ (absMass a : Int) := by
  induction d with
  | zero => simp [dot,sumI,absMass]
  | succ d ih =>
    have ht := ih (fun j => a j.succ) (fun j => u j.succ) (fun j => hu j.succ)
    have hz := hu 0
    have ha := Int.natAbs_eq (a 0)
    have hb : -(a 0).natAbs ≤ a 0*(u 0 : Int) ∧
        a 0*(u 0 : Int) ≤ ((a 0).natAbs : Int) := by
      have hcases : u 0=0 ∨ u 0=1 := by omega
      rcases hcases with h | h <;> rw [h] <;> simp only [Int.natCast_zero,
        Int.natCast_one,Int.mul_zero,Int.mul_one] <;> omega
    change -((a 0).natAbs+absMass (fun j => a j.succ) : Nat) ≤
        a 0*(u 0 : Int)+dot (fun j => a j.succ) (fun j => u j.succ) ∧
      a 0*(u 0 : Int)+dot (fun j => a j.succ) (fun j => u j.succ) ≤
        ((a 0).natAbs+absMass (fun j => a j.succ) : Nat)
    simp only [Int.natCast_add]
    omega

def image {m d : Nat} (A : Fin m → Fin d → Int) (z : Fin d → Nat) : Fin m → Int :=
  fun i => dot (A i) z

def bounds {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) : Fin m → Nat :=
  fun i => max (b i).natAbs (absMass (A i))

theorem initial_in_box {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) :
    b ∈ box (bounds A b) := by
  apply (mem_box _ _).mpr
  intro i
  have ha := Int.natAbs_eq (b i)
  have hm : (b i).natAbs ≤ bounds A b i := Nat.le_max_left _ _
  omega

theorem zero_in_box {m : Nat} (M : Fin m → Nat) : (fun _ => (0 : Int)) ∈ box M := by
  apply (mem_box _ _).mpr
  intro i
  omega

def Step {m d : Nat} (A : Fin m → Fin d → Int) (p q : Fin m → Int) : Prop :=
  ∃ u : Fin d → Nat, (∀ j, u j<2) ∧ ∀ i, p i=dot (A i) u+2*q i

def binaryWords (d : Nat) : List (Fin d → Nat) := choices d (fun _ => [0,1])

theorem mem_binaryWords {d : Nat} (u : Fin d → Nat) :
    u ∈ binaryWords d ↔ ∀ j, u j<2 := by
  rw [binaryWords,mem_choices]
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
  constructor
  · intro h j
    rcases h j with hz | ho
    · omega
    · omega
  · intro h j
    have hh:=h j
    omega

def edge {m d : Nat} (A : Fin m → Fin d → Int) (p q : Fin m → Int) : Bool :=
  (binaryWords d).any (fun u => decide (∀ i, p i=dot (A i) u+2*q i))

theorem edge_iff {m d : Nat} (A : Fin m → Fin d → Int) (p q : Fin m → Int) :
    edge A p q = true ↔ Step A p q := by
  simp only [edge,List.any_eq_true,decide_eq_true_eq,mem_binaryWords,Step]

theorem step_division_iff {m d : Nat} (A : Fin m → Fin d → Int) (p q : Fin m → Int) :
    Step A p q ↔ ∃ u : Fin d → Nat, (∀ j, u j<2) ∧
      ∀ i, (p i-dot (A i) u)%2=0 ∧ q i=(p i-dot (A i) u)/2 := by
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,?_⟩
    intro i
    have hi:=h i
    omega
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,?_⟩
    intro i
    have hi:=h i
    omega

theorem step_stays_in_box {m d : Nat} (A : Fin m → Fin d → Int) (b p q : Fin m → Int)
    (hp : p ∈ box (bounds A b)) (h : Step A p q) : q ∈ box (bounds A b) := by
  obtain ⟨u,hu,he⟩:=h
  apply (mem_box _ _).mpr
  intro i
  have hp' := (mem_box _ _).mp hp i
  have hd := dot_binary_bounds (A i) u hu
  have hm : absMass (A i) ≤ bounds A b i := Nat.le_max_right _ _
  have hi := he i
  omega

theorem solution_split_step {m d : Nat} (A : Fin m → Fin d → Int) (z : Fin d → Nat) :
    Step A (image A z) (image A (half z)) :=
  ⟨bit z,bit_lt_two z,fun i => dot_split (A i) z⟩

end PaperFiniteArithmetic
