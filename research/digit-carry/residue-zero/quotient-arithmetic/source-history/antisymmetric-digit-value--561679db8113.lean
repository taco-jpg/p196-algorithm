import Lean
namespace Fusion196.AntisymmetricDigitValue
set_option autoImplicit false
set_option warningAsError true

def val : List Int → Int
  | [] => 0
  | a :: as => a + 10*val as

theorem val_append_single (xs : List Int) (a : Int) :
    val (xs++[a])=val xs+(10:Int)^xs.length*a := by
  induction xs with
  | nil => simp [val]
  | cons d ds ih =>
    simp only [List.cons_append,val,List.length_cons,ih,Int.mul_add,Int.pow_succ]
    rw [Int.mul_comm ((10:Int)^ds.length) 10,Int.mul_assoc]
    omega

theorem val_bound (xs : List Int) (h : ∀ a∈xs,-18≤a ∧ a≤18) :
    -2*((10:Int)^xs.length-1)≤val xs ∧ val xs≤2*((10:Int)^xs.length-1) := by
  induction xs with
  | nil => simp [val]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (List.mem_cons_of_mem a hb))
    simp only [val,List.length_cons,Int.pow_succ]
    omega

inductive Anti : List Int → Prop
  | nil : Anti []
  | zero : Anti [0]
  | wrap (a : Int) (xs : List Int) (h : Anti xs) : Anti (a::(xs++[-a]))

theorem anti_zero {xs : List Int} (hA : Anti xs)
    (hB : ∀ a∈xs,-18≤a ∧ a≤18) (hV : val xs=0) :
    ∀ a∈xs,a=0 := by
  induction hA with
  | nil => simp
  | zero => simp
  | wrap a xs hA ih =>
    have hB' : ∀ b∈xs,-18≤b ∧ b≤18 := by
      intro b hb
      exact hB b (List.mem_cons_of_mem a (List.mem_append_left [-a] hb))
    have hb := val_bound xs hB'
    have hp : 0<(10:Int)^xs.length := Int.pow_pos (by decide)
    simp only [val,val_append_single,Int.mul_neg,Int.mul_sub,Int.mul_add,Int.mul_assoc] at hV
    have ha10 : a%10=0 := by omega
    have heq : 10*val xs=a*(10*(10:Int)^xs.length-1) := by
      simp only [Int.mul_sub,Int.mul_one,Int.mul_left_comm a 10,Int.mul_comm a ((10:Int)^xs.length)]
      omega
    have hq : 0≤10*(10:Int)^xs.length-1 := by omega
    have ha : a=0 := by
      by_cases hn : a=0
      · exact hn
      · exfalso
        by_cases hpos : 0<a
        · have hh : 10≤a := by omega
          have hm := Int.mul_le_mul_of_nonneg_right hh hq
          rw [← heq] at hm
          omega
        · have hh : a≤-10 := by omega
          have hm := Int.mul_le_mul_of_nonneg_right hh hq
          rw [← heq] at hm
          omega
    subst a
    simp only [Int.zero_mul,Int.mul_zero,Int.neg_zero,Int.add_zero,Int.zero_add] at hV
    have hz : val xs=0 := by omega
    have hh := ih hB' hz
    intro b hb
    simp [List.mem_cons,List.mem_append,Int.neg_zero] at hb
    rcases hb with rfl|hb|rfl
    · rfl
    · exact hh b hb
    · rfl

def subList (xs ys : List Int) : List Int := List.zipWith (·-·) xs ys

theorem sub_val (xs ys : List Int) (h : xs.length=ys.length) :
    val (subList xs ys)=val xs-val ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [subList,val] at *
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have hl : xs.length=ys.length := by simpa using h
      simp only [subList,List.zipWith_cons_cons,val]
      have h0 : val (List.zipWith (·-·) xs ys)=val xs-val ys := ih ys hl
      rw [h0]
      omega

theorem sub_bound (xs ys : List Int)
    (hx : ∀ a∈xs,-9≤a ∧ a≤9) (hy : ∀ a∈ys,-9≤a ∧ a≤9) :
    ∀ d∈subList xs ys,-18≤d ∧ d≤18 := by
  induction xs generalizing ys with
  | nil => simp [subList]
  | cons a xs ih =>
    cases ys with
    | nil => simp [subList]
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have hx' : ∀ d∈xs,-9≤d ∧ d≤9 := by
        intro d hd
        exact hx d (List.mem_cons_of_mem a hd)
      have hy' : ∀ d∈ys,-9≤d ∧ d≤9 := by
        intro d hd
        exact hy d (List.mem_cons_of_mem b hd)
      intro d hd
      simp only [subList,List.zipWith_cons_cons,List.mem_cons] at hd
      rcases hd with rfl | hd
      · omega
      · exact ih ys hx' hy' d hd

theorem sub_anti {xs ys : List Int} (hx : Anti xs) (hy : Anti ys)
    (h : xs.length=ys.length) : Anti (subList xs ys) := by
  induction hx generalizing ys with
  | nil =>
    cases hy with
    | nil => exact .nil
    | zero => simp at h
    | wrap b ys _ => simp at h
  | zero =>
    cases hy with
    | nil => simp at h
    | zero => exact .zero
    | wrap b ys _ => simp at h
  | wrap a xs hx ih =>
    cases hy with
    | nil => simp at h
    | zero => simp at h
    | wrap b ys hy =>
      have hl : xs.length=ys.length := by
        simp at h
        omega
      have ha := ih hy hl
      simp only [subList,List.zipWith_cons_cons,List.zipWith_append hl]
      change Anti ((a-b)::(List.zipWith (·-·) xs ys++[-a - -b]))
      have hsign : -a - -b=-(a-b) := by omega
      rw [hsign]
      exact .wrap _ _ ha

theorem sub_zero_eq (xs ys : List Int) (h : xs.length=ys.length)
    (hz : ∀ a∈subList xs ys,a=0) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at *
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have hl : xs.length=ys.length := by simpa using h
      have h0 : a-b=0 := hz _ (by simp [subList])
      have ht : ∀ d∈subList xs ys,d=0 := by
        intro d hd
        exact hz d (by simp [subList] at *; exact Or.inr hd)
      have he := ih ys hl ht
      have hab : a=b := by omega
      rw [hab,he]

theorem anti_value_unique {xs ys : List Int}
    (hx : Anti xs) (hy : Anti ys) (hl : xs.length=ys.length)
    (hBx : ∀ a∈xs,-9≤a ∧ a≤9) (hBy : ∀ a∈ys,-9≤a ∧ a≤9)
    (hv : val xs=val ys) : xs=ys := by
  apply sub_zero_eq xs ys hl
  apply anti_zero (sub_anti hx hy hl) (sub_bound xs ys hBx hBy)
  rw [sub_val xs ys hl,hv]
  omega

#print axioms anti_zero
#print axioms anti_value_unique
end Fusion196.AntisymmetricDigitValue
