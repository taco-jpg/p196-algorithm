import P196.Boundaries.UniformCaps.UniformCapGluing.First228

/-! First nonzero fronts for actual two-stream decimal normalization.
These local lemmas support the moving-right-cap zero-bulk obstruction. -/
namespace N76UniformZeroCap
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

inductive Front : List Nat → Nat → Prop where
  | here {a : Nat} {T : List Nat} : 0<a → Front (a::T) 0
  | zero {T : List Nat} {i : Nat} : Front T i → Front (0::T) (i+1)

def zeros : List Nat → Nat
  | [] => 0
  | a::T => if a=0 then zeros T+1 else 0

theorem Front.zeros {R : List Nat} {i : Nat} (h : Front R i) : zeros R=i := by
  induction h with
  | here hp => simp [N76UniformZeroCap.zeros, Nat.ne_of_gt hp]
  | zero h ih => simp [N76UniformZeroCap.zeros, ih]

theorem Front.lt_length {R : List Nat} {i : Nat} (h : Front R i) : i<R.length := by
  induction h with
  | here hp => simp
  | zero h ih => simp only [List.length_cons]; omega

theorem front_or_zero (R : List Nat) : (∃ i, Front R i) ∨ R=List.replicate R.length 0 := by
  induction R with
  | nil => exact Or.inr rfl
  | cons a R ih =>
    by_cases ha : a=0
    · subst a
      rcases ih with ⟨i,hi⟩ | hz
      · exact Or.inl ⟨i+1,Front.zero hi⟩
      · apply Or.inr
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (List.cons 0) hz
    · exact Or.inl ⟨0,Front.here (by omega)⟩

theorem front_append_left (A B : List Nat) (i : Nat)
    (h : Front (A++B) i) (hi : i<A.length) : Front A i := by
  induction A generalizing i with
  | nil => simp at hi
  | cons a A ih =>
    cases h with
    | here hp => exact Front.here hp
    | zero hh => exact Front.zero (ih _ hh (by simpa using hi))

private theorem bound_tail (a : Nat) (R : List Nat) (hb : bounded (a::R)) : bounded R :=
  fun x hx => hb x (List.mem_cons_of_mem a hx)

theorem reverse_exit_cons (a : Nat) (R : List Nat) (h : Nat) :
    exitCarry (a::R).reverse h = (a+exitCarry R.reverse h)/10 := by
  rw [List.reverse_cons, exit_append]
  rfl

theorem reverse_digits_cons (a : Nat) (R : List Nat) (h : Nat) :
    (digits (a::R).reverse h).reverse =
      ((a+exitCarry R.reverse h)%10) :: (digits R.reverse h).reverse := by
  simp only [List.reverse_cons, digits_append, digits, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

def body1 (R : List Nat) (h l : Nat) : List Nat :=
  List.zipWith (·+·) (digits R 0++[l])
    (exitCarry R.reverse h :: (digits R.reverse h).reverse)

def body0 (R : List Nat) (h l r : Nat) : List Nat :=
  List.zipWith (·+·) (digits R 0++[l]) ((digits R.reverse h).reverse++[r])

theorem body1_zero (R : List Nat) (h l : Nat) (hh : h≤1) (hR : bounded R) :
    body1 (0::R) h l = 0 :: body1 R h l := by
  have hg := exit_bound R.reverse h hh (by simpa [bounded] using hR)
  have hdiv : exitCarry R.reverse h/10=0 := by omega
  have hmod : exitCarry R.reverse h%10=exitCarry R.reverse h := by omega
  simp only [body1, digits, Nat.zero_add, Nat.zero_mod, Nat.zero_div,
    List.cons_append, reverse_exit_cons, reverse_digits_cons, Nat.zero_add,
    hdiv, hmod, List.zipWith_cons_cons]

theorem body0_zero (R : List Nat) (h l r : Nat) (hh : h≤1) (hR : bounded R) :
    body0 (0::R) h l r = exitCarry R.reverse h :: body0 R h l r := by
  have hg := exit_bound R.reverse h hh (by simpa [bounded] using hR)
  have hmod : exitCarry R.reverse h%10=exitCarry R.reverse h := by omega
  simp only [body0, digits, Nat.zero_add, Nat.zero_mod, Nat.zero_div,
    List.cons_append, reverse_digits_cons, Nat.zero_add,
    hmod, List.zipWith_cons_cons]

theorem body1_front (R : List Nat) (h l i : Nat) (hh : h≤1)
    (hR : bounded R) (hf : Front R i) : Front (body1 R h l) i := by
  induction hf with
  | @here a R hp =>
    have ha := hR a (by simp)
    have hT := bound_tail a R hR
    have hg := exit_bound R.reverse h hh (by simpa [bounded] using hT)
    simp only [body1, digits, Nat.add_zero, List.cons_append,
      reverse_exit_cons, List.zipWith_cons_cons]
    exact Front.here (by omega)
  | @zero R i hf ih =>
    have hT := bound_tail 0 R hR
    rw [body1_zero R h l hh hT]
    exact Front.zero (ih hT)

theorem body0_front (R : List Nat) (h l r i : Nat) (hh : h≤1)
    (hR : bounded R) (hz : exitCarry R.reverse h=0) (hf : Front R i) :
    ∃ j, j≤i ∧ Front (body0 R h l r) j := by
  induction hf with
  | @here a R hp =>
    have ha := hR a (by simp)
    have hT := bound_tail a R hR
    have hg := exit_bound R.reverse h hh (by simpa [bounded] using hT)
    rw [reverse_exit_cons] at hz
    simp only [body0, digits, Nat.add_zero, List.cons_append,
      reverse_digits_cons, List.zipWith_cons_cons]
    exact ⟨0,Nat.le_refl _,Front.here (by omega)⟩
  | @zero R i hf ih =>
    have hT := bound_tail 0 R hR
    rw [body0_zero R h l r hh hT]
    by_cases he : exitCarry R.reverse h=0
    · obtain ⟨j,hj,hf'⟩ := ih hT he
      exact ⟨j+1,by omega,by simpa only [he] using Front.zero hf'⟩
    · exact ⟨0,by omega,Front.here (by omega)⟩

#print axioms body1_front
#print axioms body0_front
end N76UniformZeroCap
