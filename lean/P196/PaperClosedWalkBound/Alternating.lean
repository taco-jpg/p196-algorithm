import Std

/-! Alternating deletion, with the integer algebra needed for the determinant
argument. All lists retain their order; no permutation oracle is used. -/

namespace PaperClosedWalkBound

def contract {α : Type} (f : α → Int) (z : List α → Int) : List α → Int
  | [] => 0
  | a::as => f a*z as - contract f (fun bs => z (a::bs)) as

theorem contract_zero {α : Type} (f : α → Int) (xs : List α) :
    contract f (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [contract,Int.mul_zero,ih,Int.sub_self]

theorem contract_zero_coeff {α : Type} (z : List α → Int) (xs : List α) :
    contract (fun _ => 0) z xs = 0 := by
  induction xs generalizing z with
  | nil => rfl
  | cons a as ih => simp only [contract,Int.zero_mul,ih,Int.sub_self]

theorem contract_add {α : Type} (f : α → Int) (z w : List α → Int)
    (xs : List α) :
    contract f (fun ys => z ys+w ys) xs = contract f z xs+contract f w xs := by
  induction xs generalizing z w with
  | nil => rfl
  | cons a as ih => simp only [contract,Int.mul_add,ih]; omega

theorem contract_sub {α : Type} (f : α → Int) (z w : List α → Int)
    (xs : List α) :
    contract f (fun ys => z ys-w ys) xs = contract f z xs-contract f w xs := by
  induction xs generalizing z w with
  | nil => rfl
  | cons a as ih => simp only [contract,Int.mul_sub,ih]; omega

theorem contract_scale {α : Type} (f : α → Int) (z : List α → Int)
    (c : Int) (xs : List α) :
    contract f (fun ys => c*z ys) xs = c*contract f z xs := by
  induction xs generalizing z with
  | nil => simp only [contract,Int.mul_zero]
  | cons a as ih =>
    simp only [contract,ih,Int.mul_sub]
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem contract_add_coeff {α : Type} (f g : α → Int) (z : List α → Int)
    (xs : List α) :
    contract (fun a => f a+g a) z xs = contract f z xs+contract g z xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons a as ih => simp only [contract,Int.add_mul,ih]; omega

theorem contract_scale_coeff {α : Type} (f : α → Int) (z : List α → Int)
    (c : Int) (xs : List α) :
    contract (fun a => c*f a) z xs = c*contract f z xs := by
  induction xs generalizing z with
  | nil => simp only [contract,Int.mul_zero]
  | cons a as ih => simp only [contract,ih,Int.mul_sub,Int.mul_assoc]

theorem contract_congr_coeff {α : Type} (f g : α → Int) (z : List α → Int)
    (xs : List α) (h : ∀ a, a∈xs → f a=g a) :
    contract f z xs = contract g z xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons a as ih =>
    rw [contract,contract,h a (by simp),ih _ (fun b hb => h b (by simp [hb]))]

theorem contract_congr_body {α : Type} (f : α → Int) (z w : List α → Int)
    (xs : List α)
    (h : ∀ as a bs, xs=as++a::bs → z (as++bs)=w (as++bs)) :
    contract f z xs = contract f w xs := by
  induction xs generalizing z w with
  | nil => rfl
  | cons a as ih =>
    have hh := h [] a as rfl
    simp only [List.nil_append] at hh
    rw [contract,contract,hh]
    congr 1
    apply ih
    intro pre b post hp
    have ht := h (a::pre) b post (by simp only [List.cons_append,hp])
    simpa only [List.cons_append] using ht

theorem contract_commute {α β : Type} (f : α → Int) (g : β → Int)
    (z : List α → List β → Int) (xs : List α) (ys : List β) :
    contract f (fun as => contract g (z as) ys) xs =
      contract g (fun bs => contract f (fun as => z as bs) xs) ys := by
  induction xs generalizing z with
  | nil => simp only [contract,contract_zero]
  | cons a as ih =>
    simp only [contract]
    rw [ih]
    rw [contract_sub,contract_scale]

theorem contract_anticommute {α : Type} (f g : α → Int)
    (z : List α → Int) (xs : List α) :
    contract f (contract g z) xs = -contract g (contract f z) xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons a as ih =>
    simp only [contract]
    rw [contract_sub,contract_scale,contract_sub,contract_scale,ih]
    omega

def det {α β : Type} (A : α → β → Int) : List α → List β → Int
  | [], cs => if cs.isEmpty then 1 else 0
  | r::rs, cs => contract (A r) (det A rs) cs

theorem det_empty_columns {α β : Type} (A : α → β → Int) (rs : List α) :
    det A rs [] = if rs.isEmpty then 1 else 0 := by
  cases rs <;> rfl

theorem det_column_laplace {α β : Type} (A : α → β → Int)
    (rs : List α) (c : β) (cs : List β) :
    det A rs (c::cs) = contract (fun r => A r c) (fun ts => det A ts cs) rs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih =>
    simp only [det,contract]
    have hh : (fun ts => det A rs (c::ts)) =
        (fun ts => contract (fun i => A i c) (fun us => det A us ts) rs) := by
      funext ts
      exact ih ts
    rw [hh,contract_commute]

theorem det_transpose {α β : Type} (A : α → β → Int)
    (rs : List α) (cs : List β) :
    det A rs cs = det (fun c r => A r c) cs rs := by
  induction rs generalizing cs with
  | nil => rw [det,det_empty_columns]
  | cons r rs ih =>
    rw [det,det_column_laplace]
    congr 1
    funext ts
    exact ih ts

theorem det_swap_first {α β : Type} (A : α → β → Int)
    (r s : α) (rs : List α) (cs : List β) :
    det A (r::s::rs) cs = -det A (s::r::rs) cs := by
  exact contract_anticommute (A r) (A s) (det A rs) cs

theorem det_repeat_first {α β : Type} (A : α → β → Int)
    (r : α) (middle tail : List α) (cs : List β) :
    det A (r::(middle++r::tail)) cs = 0 := by
  induction middle generalizing cs with
  | nil =>
    have hh := det_swap_first A r r tail cs
    simp only [List.nil_append] at *
    omega
  | cons s middle ih =>
    simp only [List.cons_append]
    rw [det_swap_first,det]
    have hz : det A (r::(middle++r::tail)) = fun _ => 0 := by
      funext ts
      exact ih ts
    rw [hz,contract_zero,Int.neg_zero]

theorem det_repeat {α β : Type} (A : α → β → Int)
    (pre middle tail : List α) (r : α) (cs : List β) :
    det A (pre++r::(middle++r::tail)) cs = 0 := by
  induction pre generalizing cs with
  | nil => exact det_repeat_first A r middle tail cs
  | cons s pre ih =>
    simp only [List.cons_append,det]
    have hz : det A (pre++r::(middle++r::tail)) = fun _ => 0 := by
      funext ts
      exact ih ts
    rw [hz,contract_zero]

end PaperClosedWalkBound
