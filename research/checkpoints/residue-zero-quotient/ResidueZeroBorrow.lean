import Lean
namespace Fusion196.ResidueZeroBorrow
set_option autoImplicit false
set_option warningAsError true
def val : List Int → Int
  | [] => 0
  | a :: as => a + 10 * val as
def revVal : List Int → Int
  | [] => 0
  | a :: as => a * (10 : Int) ^ as.length + revVal as
def diffDigits (p b : Int) : List Int → List Int → List Int
  | d :: ds, c :: cs => (p - d - b + 10 * c) :: diffDigits d c ds cs
  | _, _ => []
theorem diff_length (p b : Int) (ds bs : List Int) (h : ds.length = bs.length) :
    (diffDigits p b ds bs).length = ds.length := by
  induction ds generalizing p b bs with
  | nil => cases bs <;> simp [diffDigits] at *
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.length_cons] at h ⊢
      simp only [diffDigits, List.length_cons]
      rw [ih d c cs (by omega)]

theorem rev_diff (p b e f : Int) (ds bs : List Int) (h : ds.length = bs.length) :
    revVal (diffDigits p b (ds ++ [e]) (bs ++ [f])) =
      (p-b)*(10:Int)^ds.length - 9*revVal ds - e + 99*revVal bs + 10*f := by
  induction ds generalizing p b bs with
  | nil =>
    cases bs with
    | nil => simp [diffDigits,revVal]; omega
    | cons c cs => simp at h
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons c cs =>
      have hl : ds.length = cs.length := by simpa using h
      have ht := diff_length d c (ds ++ [e]) (cs ++ [f]) (by simp [hl])
      simp only [List.cons_append, diffDigits, revVal, List.length_cons, List.length_append,
        List.length_singleton] at *
      rw [ih d c cs hl, ht]
      simp only [List.length_nil, Nat.zero_add, ← hl, Int.pow_succ]
      simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]
      have hD9 : d * (9 * (10:Int)^ds.length) = 9 * (d * (10:Int)^ds.length) := by rw [Int.mul_left_comm]
      have hD10 : d * (10 * (10:Int)^ds.length) = 10 * (d * (10:Int)^ds.length) := by rw [Int.mul_left_comm]
      have hC99 : c * ((10:Int)^ds.length * 99) = 99 * (c * (10:Int)^ds.length) := by
        rw [Int.mul_comm ((10:Int)^ds.length) 99, Int.mul_left_comm]
      have hC100 : c * (10 * (10 * (10:Int)^ds.length)) = 10 * (10 * (c * (10:Int)^ds.length)) := by
        rw [Int.mul_left_comm c 10, Int.mul_left_comm c 10]
      simp only [hD9,hD10,hC99,hC100]
      omega

theorem val_append_single (ds : List Int) (e : Int) :
    val (ds ++ [e]) = val ds + (10:Int)^ds.length * e := by
  induction ds with
  | nil => simp [val]
  | cons d ds ih =>
    simp only [List.cons_append, val, List.length_cons, ih, Int.mul_add, Int.pow_succ]
    rw [Int.mul_comm ((10:Int)^ds.length) 10, Int.mul_assoc]
    omega

theorem val_diff (p b e f : Int) (ds bs : List Int) (h : ds.length = bs.length) :
    val (diffDigits p b (ds ++ [e]) (bs ++ [f])) =
      9 * val (ds ++ [e]) + p-b + (10:Int)^(ds.length+1)*(f-e) := by
  induction ds generalizing p b bs with
  | nil =>
    cases bs with
    | nil => simp [diffDigits,val]; omega
    | cons c cs => simp at h
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons c cs =>
      have hl : ds.length = cs.length := by simpa using h
      simp only [List.cons_append, diffDigits, val, List.length_cons]
      rw [ih d c cs hl]
      simp only [Int.pow_succ, Int.mul_add, Int.mul_sub, Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]
      omega

theorem quotient_identity (ds bs : List Int) (e : Int) (h : ds.length = bs.length) :
    val (diffDigits 0 0 (ds ++ [e]) (bs ++ [e])) = 9*val (ds ++ [e]) ∧
    revVal (diffDigits 0 0 (ds ++ [e]) (bs ++ [e])) =
      9*(11*revVal bs + e - revVal ds) := by
  constructor
  · rw [val_diff 0 0 e e ds bs h]; simp
  · rw [rev_diff 0 0 e e ds bs h]
    simp only [Int.zero_sub, Int.zero_mul]
    omega

def borrowNext (p b d : Int) : Int := if p < d+b then 1 else 0
theorem borrow_range (p b d : Int) (hp : 0≤p ∧ p≤9) (hb : 0≤b ∧ b≤1) (hd : 0≤d ∧ d≤9) :
   0 ≤ p-d-b+10*borrowNext p b d ∧ p-d-b+10*borrowNext p b d ≤ 9 := by
  simp only [borrowNext]
  split <;> omega

def borrowAfter (p b : Int) : List Int → List Int
  | [] => []
  | d :: ds => let c := borrowNext p b d
               c :: borrowAfter d c ds

theorem borrowAfter_length (p b : Int) (ds : List Int) :
    (borrowAfter p b ds).length = ds.length := by
  induction ds generalizing p b with
  | nil => rfl
  | cons d ds ih => simp [borrowAfter, ih]

theorem borrowNext_bit (p b d : Int) : 0 ≤ borrowNext p b d ∧ borrowNext p b d ≤ 1 := by
  simp only [borrowNext]
  split <;> omega

def Digit (d : Int) : Prop := 0 ≤ d ∧ d ≤ 9
theorem generated_digits (p b : Int) (hp : Digit p) (hb : 0≤b ∧ b≤1)
    (ds : List Int) (hd : ∀ d ∈ ds, Digit d) :
    ∀ x ∈ diffDigits p b ds (borrowAfter p b ds), Digit x := by
  induction ds generalizing p b with
  | nil => simp [diffDigits,borrowAfter]
  | cons d ds ih =>
    have hD := hd d (by simp)
    have hc := borrowNext_bit p b d
    have htail : ∀ x ∈ ds, Digit x := by
      intro x hx
      exact hd x (List.mem_cons_of_mem d hx)
    simp only [borrowAfter,diffDigits,List.mem_cons]
    intro x hx
    rcases hx with h | h
    · subst x
      exact borrow_range p b d hp hb hD
    · exact ih d (borrowNext p b d) hD hc htail x h

theorem val_range (ds : List Int) (h : ∀ d ∈ ds, Digit d) :
    0 ≤ val ds ∧ val ds < (10:Int)^ds.length := by
  induction ds with
  | nil => simp [val]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (by intro x hx; exact h x (List.mem_cons_of_mem d hx))
    simp only [Digit] at hd
    simp only [val,List.length_cons,Int.pow_succ]
    omega

theorem split_last {α : Type} (xs : List α) (h : xs ≠ []) :
    ∃ ys x, xs = ys ++ [x] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨[],a,rfl⟩
    | cons b bs =>
      obtain ⟨ys,x,he⟩ := ih (by simp)
      exact ⟨a :: ys,x,by rw [List.cons_append,he]⟩

theorem generated_quotient (ds : List Int) (e : Int)
    (hd : ∀ d ∈ ds ++ [e], Digit d)
    (hn : 0 ≤ 9*val (ds ++ [e]) ∧ 9*val (ds ++ [e]) < (10:Int)^(ds.length+1)) :
    ∃ bs : List Int, bs.length = ds.length ∧
      borrowAfter 0 0 (ds ++ [e]) = bs ++ [e] ∧
      val (diffDigits 0 0 (ds ++ [e]) (borrowAfter 0 0 (ds ++ [e]))) =
        9*val (ds ++ [e]) ∧
      revVal (diffDigits 0 0 (ds ++ [e]) (borrowAfter 0 0 (ds ++ [e]))) =
        9*(11*revVal bs + e - revVal ds) := by
  have bl := borrowAfter_length 0 0 (ds ++ [e])
  have hne : borrowAfter 0 0 (ds ++ [e]) ≠ [] := by
    intro h
    rw [h] at bl
    simp at bl
  obtain ⟨bs,f,hb⟩ := split_last _ hne
  rw [hb] at bl
  have hlen : bs.length=ds.length := by simp at bl; omega
  have hgd := generated_digits 0 0 (by simp [Digit]) (by decide) (ds ++ [e]) hd
  have hr := val_range _ hgd
  have hdl := diff_length 0 0 (ds ++ [e]) (borrowAfter 0 0 (ds ++ [e]))
    (by rw [borrowAfter_length])
  rw [hdl,hb,val_diff 0 0 e f ds bs hlen.symm] at hr
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hr
  have hpow : 0 ≤ (10:Int)^(ds.length+1) := by exact Int.pow_nonneg (by decide)
  have hef : f=e := by
    by_cases h : f=e
    · exact h
    · by_cases hlt : f<e
      · have hm := Int.mul_le_mul_of_nonneg_left (show f-e≤-1 by omega) hpow
        simp at hm
        omega
      · have hm := Int.mul_le_mul_of_nonneg_left (show 1≤f-e by omega) hpow
        simp at hm
        omega
  subst f
  refine ⟨bs,hlen,hb,?_,?_⟩
  · rw [hb]; exact (quotient_identity ds bs e hlen.symm).1
  · rw [hb]; exact (quotient_identity ds bs e hlen.symm).2
#print axioms generated_quotient

#print axioms quotient_identity
#print axioms borrow_range
end Fusion196.ResidueZeroBorrow
