import P196.CarryArithmetic.PhysicalModulo101.Arithmetic

/-! Exact signed even/odd moments, their position-shift law and both
parities of the folded polynomial endpoint. No width bound is used. -/

namespace PaperPhysical101

open PaperBulkLinearCharges

abbrev Moment := Int×Int
def addM (u v : Moment) : Moment := (u.1+v.1,u.2+v.2)
def subM (u v : Moment) : Moment := (u.1-v.1,u.2-v.2)

def rotate : Nat→Moment→Moment
  | 0,v => v
  | n+1,v => (-(rotate n v).2,(rotate n v).1)

def moment : List Nat→Moment
  | [] => (0,0)
  | a::w => ((a:Int)-(moment w).2,(moment w).1)

theorem rotate_add (n m : Nat) (v : Moment) : rotate (n+m) v=rotate n (rotate m v) := by
  induction n with
  | zero => simp only [Nat.zero_add,rotate]
  | succ n ih => simp only [Nat.succ_add,rotate,ih]

theorem rotate_four (v : Moment) : rotate 4 v=v := by
  rcases v with ⟨e,o⟩
  simp [rotate]

theorem rotate_mod (n : Nat) (v : Moment) : rotate n v=rotate (n%4) v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<4
    · rw [Nat.mod_eq_of_lt hn]
    · have he : n=(n-4)+4 := by omega
      have hm : (n-4)%4=n%4 := by omega
      calc
        _=rotate ((n-4)+4) v := congrArg (fun j=>rotate j v) he
        _=rotate (n-4) v := by rw [rotate_add,rotate_four]
        _=rotate ((n-4)%4) v := ih (n-4) (by omega)
        _=_ := by rw [hm]

theorem rotate_addM (n : Nat) (u v : Moment) :
    rotate n (addM u v)=addM (rotate n u) (rotate n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rotate]
    rw [ih]
    simp [addM,Int.neg_add]

theorem rotate_subM (n : Nat) (u v : Moment) :
    rotate n (subM u v)=subM (rotate n u) (rotate n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rotate]
    rw [ih]
    simp only [subM]
    congr 1 <;> omega

@[simp] theorem rotate_zero (n : Nat) : rotate n (0,0)=(0,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rotate,ih]

theorem moment_append (u v : List Nat) :
    moment (u++v)=addM (moment u) (rotate u.length (moment v)) := by
  induction u with
  | nil => simp [moment,addM,rotate]
  | cons a u ih =>
    simp only [List.cons_append,moment,ih,List.length_cons,rotate,addM]
    congr 1 <;> omega

theorem value_moment (x : Int) (hx : Eq101 (x^2) (-1)) (w : List Nat) :
    Eq101 (value x w) ((moment w).1+x*(moment w).2) := by
  induction w with
  | nil => simpa only [value_nil,moment,Int.mul_zero,Int.add_zero] using Cong.refl 101 0
  | cons a w ih =>
    have h1 := (Cong.refl 101 (a:Int)).add (ih.mul_left x)
    have h2 := (Cong.refl 101 ((a:Int)+x*(moment w).1)).add (hx.mul_right (moment w).2)
    have he : (a:Int)+x*((moment w).1+x*(moment w).2)=
        (a:Int)+x*(moment w).1+x^2*(moment w).2 := by
      simp only [Int.mul_add,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc]
      omega
    rw [he] at h1
    exact (h1.trans h2).trans (cong_of_eq (by simp only [moment]; omega))

theorem value_ten_moment (w : List Nat) : Eq101 (value 10 w) ((moment w).1+10*(moment w).2) :=
  value_moment 10 (by decide) w

theorem value_negten_moment (w : List Nat) : Eq101 (value (-10) w) ((moment w).1-10*(moment w).2) := by
  simpa only [Int.neg_mul,Int.sub_eq_add_neg] using value_moment (-10) (by decide) w

def reflectedMoment (n : Nat) (v : Moment) : Moment :=
  if n%4=0 then (-v.2,-v.1) else if n%4=1 then (v.1,-v.2)
  else if n%4=2 then (v.2,v.1) else (-v.1,v.2)

theorem moment_reverse (w : List Nat) : moment w.reverse=reflectedMoment w.length (moment w) := by
  induction w with
  | nil => simp [moment,reflectedMoment]
  | cons a w ih =>
    rw [List.reverse_cons,moment_append,ih,List.length_reverse,rotate_mod]
    have hm : w.length%4=0 ∨ w.length%4=1 ∨ w.length%4=2 ∨ w.length%4=3 := by omega
    rcases hm with hm|hm|hm|hm <;>
      simp [reflectedMoment,List.length_cons,Nat.add_mod,hm,moment,rotate,addM] <;> omega

theorem folded_even (w : List Nat) :
    Eq101 (value 10 (w++w.reverse))
      (if w.length%2=0 then 9*((moment w).2-(moment w).1)
       else 11*((moment w).1+(moment w).2)) := by
  have h := value_ten_moment (w++w.reverse)
  rw [moment_append,moment_reverse,rotate_mod] at h
  have hm : w.length%4=0 ∨ w.length%4=1 ∨ w.length%4=2 ∨ w.length%4=3 := by omega
  rcases hm with hm|hm|hm|hm
  all_goals
    simp [reflectedMoment,hm,rotate,addM] at h
    apply h.trans
    apply cong_of_eq
    split <;> omega

def oddEndpoint (n : Nat) (v : Moment) (c : Nat) : Int :=
  if n%4=0 then 2*v.1+c else if n%4=1 then 20*v.2+10*c
  else if n%4=2 then 2*v.1-c else 20*v.2-10*c

theorem folded_odd (w : List Nat) (c : Nat) :
    Eq101 (value 10 (w++[c]++w.reverse)) (oddEndpoint w.length (moment w) c) := by
  have h := value_ten_moment (w++[c]++w.reverse)
  rw [moment_append,moment_append,moment_reverse,List.length_append] at h
  rw [rotate_mod w.length,rotate_mod (w.length+[c].length)] at h
  have hm : w.length%4=0 ∨ w.length%4=1 ∨ w.length%4=2 ∨ w.length%4=3 := by omega
  rcases hm with hm|hm|hm|hm
  all_goals
    simp [reflectedMoment,Nat.add_mod,hm,moment,rotate,addM] at h
    simp only [List.append_assoc,List.singleton_append]
    apply h.trans
    apply cong_of_eq
    simp [oddEndpoint,hm]
    omega

theorem odd_midpoint_even (D : List Nat) (m : Nat) (h : D.length=2*m+1) :
    (Agent120.Neutral.pairs D).getD m 0=2*D.getD m 0 := by
  have hi : m<D.length := by omega
  simp only [Agent120.Neutral.pairs,List.getD_eq_getElem?_getD,List.getElem?_zipWith,
    List.getElem?_reverse,hi,if_true]
  have hm : D.length-1-m=m := by omega
  rw [hm]
  cases he : D[m]? with
  | none => simp
  | some d => simp; omega

end PaperPhysical101
