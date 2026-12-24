import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! Exact temporal tail equations for a finite left cap, retaining the actual
incoming normalization carry. No periodic cap is asserted to exist. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem normalize_reset_tail (P : List Nat) (u x l c d : Nat)
    (hx : x≤18) (hl : l≤1) (hc : c≤1) (hp : ∀ y∈P, y≤18)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d) :
    (digits (P++[x,u,u]) l).reverse =
      d::((u+(x+exitCarry P l)/10)%10)::((x+exitCarry P l)%10)::
        (digits P l).reverse ∧
    digits (P++[x,u,u]).reverse c =
      d::d::((x+c)%10)::digits P.reverse ((x+c)/10) := by
  have ha := exit_bound P l hl hp
  have h1 : (u+(x+exitCarry P l)/10)/10=c := hreset _ (by omega)
  have h2 : (u+c)/10=c := hreset c hc
  constructor
  · simp only [digits_append,digits,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,h1,h2,hd]
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,digits,h2,hd]

/-- When the target has a left border, its final noncollar cell is the sum
of the two actual normalized cells adjacent to the collar. -/
theorem shifted_moving_tail (P Z : List Nat) (u x l c d p q x' : Nat)
    (hx : x≤18) (hl : l≤1) (hc : c≤1) (hp : ∀ y∈P, y≤18)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (h : window (P++[x,u,u]) l c [d] [p] [] =
      q::(Z++[x',d+d,d+d])) :
    x'=(u+(x+exitCarry P l)/10)%10+(x+c)%10 := by
  have ht := normalize_reset_tail P u x l c d hx hl hc hp hreset hd
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at ht
  have hh := congrArg (fun A : List Nat => A.reverse.take 3) h
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,ht.1,ht.2,
    List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
  exact hh.2.2.1.symm

/-- Unshifted moving frames use the actual low outgoing carry next to the
uniform collar; no independently selected carry is introduced. -/
theorem unshifted_moving_tail (P Z : List Nat) (u x l c d q x' : Nat)
    (hx : x≤18) (hl : l≤1) (hc : c≤1) (hp : ∀ y∈P, y≤18)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (h : window (P++[x,u,u]) l c [d] [] [d] =
      q::(Z++[x',d+d,d+d])) :
    x'=(u+(x+exitCarry P l)/10)%10+d := by
  have ht := normalize_reset_tail P u x l c d hx hl hc hp hreset hd
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at ht
  have hh := congrArg (fun A : List Nat => A.reverse.take 3) h
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,ht.1,ht.2,
    List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
  exact hh.2.2.1.symm

/-- With no crop and no high shift, the last noncollar coefficient evolves
by the sum of its actual two normalized digits. -/
theorem unshifted_stationary_tail (P Z : List Nat) (u x l c d x' : Nat)
    (hx : x≤18) (hl : l≤1) (hc : c≤1) (hp : ∀ y∈P, y≤18)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (h : window (P++[x,u,u]) l c [d] [] [d] =
      Z++[x',d+d,d+d,d+d]) :
    x'=(x+exitCarry P l)%10+(x+c)%10 := by
  have ht := normalize_reset_tail P u x l c d hx hl hc hp hreset hd
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at ht
  have hh := congrArg (fun A : List Nat => A.reverse.take 4) h
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,ht.1,ht.2,
    List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
  exact hh.2.2.2.1.symm

/-- The shifted stationary target tail also contains the preceding actual
high-normalization digit, including the physical pad when the prefix is empty. -/
theorem shifted_stationary_tail (P Z : List Nat) (u x l c d p x' : Nat)
    (hx : x≤18) (hl : l≤1) (hc : c≤1) (hp : ∀ y∈P, y≤18)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (h : window (P++[x,u,u]) l c [d] [p] [] =
      Z++[x',d+d,d+d,d+d]) :
    x'=(x+exitCarry P l)%10+
      (digits P.reverse ((x+c)/10)++[p]).headD 0 := by
  have ht := normalize_reset_tail P u x l c d hx hl hc hp hreset hd
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at ht
  have hh := congrArg (fun A : List Nat => A.reverse.take 4) h
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,ht.1,ht.2,
    List.append_assoc,List.take_succ_cons,List.take_zero,
    List.zipWith_cons_cons,List.cons.injEq] at hh
  cases he : digits P.reverse ((x+c)/10) with
  | nil =>
    simp only [he,List.nil_append,List.zipWith_cons_cons,List.take_succ_cons,
      List.take_zero,List.cons.injEq] at hh
    simpa only [he,List.nil_append,List.headD_cons] using hh.2.2.2.1.symm
  | cons y Y =>
    simp only [he,List.cons_append,List.zipWith_cons_cons,List.take_succ_cons,
      List.take_zero,List.cons.injEq] at hh
    simpa only [he,List.cons_append,List.headD_cons] using hh.2.2.2.1.symm

/-- The actual high digit is decimal; for an empty prefix the same bound
requires only that the retained physical pad is a decimal digit. -/
theorem shifted_stationary_tail_bounded (P Z : List Nat) (u x l c d p x' : Nat)
    (hx : x≤18) (hl : l≤1) (hc : c≤1) (hp : ∀ y∈P, y≤18)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (hpad : p≤9)
    (h : window (P++[x,u,u]) l c [d] [p] [] =
      Z++[x',d+d,d+d,d+d]) :
    ∃ q, q≤9 ∧ x'=(x+exitCarry P l)%10+q := by
  refine ⟨(digits P.reverse ((x+c)/10)++[p]).headD 0,?_,
    shifted_stationary_tail P Z u x l c d p x' hx hl hc hp hreset hd h⟩
  cases he : P.reverse with
  | nil => simpa only [he,digits,List.nil_append,List.headD_cons] using hpad
  | cons y Y =>
    simp only [he,digits,List.cons_append,List.headD_cons]
    have := Nat.mod_lt (y+(x+c)/10) (by decide : 0<10)
    omega

/- The moving row differs from the next bulk by at most one. A following
stationary shifted row supplies the modulo-nine hypothesis through LeftTail. -/
theorem moving_residue_arithmetic (u c d x a x' : Nat)
    (hx : x≤18) (ha : a≤1) (hc : c≤1)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (he : x'=(u+(x+a)/10)%10+d) (hm : x'%9=(d+d)%9) :
    x'=d+d ∧ (x+a)/10=c := by
  have hb : (x+a)/10≤1 := by omega
  have h1 := hreset ((x+a)/10) hb
  have h2 := hreset c hc
  omega

/-- The next stationary shifted row's residue law forces both exact bulk
value and actual outgoing carry in an unshifted moving predecessor. -/
theorem unshifted_moving_residue_pin (P Z : List Nat) (u x l c d q x' : Nat)
    (hx : x≤18) (hl : l≤1) (hc : c≤1) (hp : ∀ y∈P, y≤18)
    (hreset : ∀ b, b≤1 → (u+b)/10=c) (hd : (u+c)%10=d)
    (h : window (P++[x,u,u]) l c [d] [] [d] =
      q::(Z++[x',d+d,d+d])) (hm : x'%9=(d+d)%9) :
    x'=d+d ∧ (x+exitCarry P l)/10=c := by
  exact moving_residue_arithmetic u c d x (exitCarry P l) x' hx
    (exit_bound P l hl hp) hc hreset hd
    (unshifted_moving_tail P Z u x l c d q x' hx hl hc hp hreset hd h) hm

#print axioms shifted_moving_tail
#print axioms unshifted_moving_tail
#print axioms unshifted_stationary_tail
#print axioms shifted_stationary_tail
#print axioms shifted_stationary_tail_bounded
#print axioms moving_residue_arithmetic
#print axioms unshifted_moving_residue_pin
end UniformCapLeftTailDynamics
