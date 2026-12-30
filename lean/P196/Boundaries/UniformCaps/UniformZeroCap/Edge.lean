import P196.Boundaries.UniformCaps.UniformZeroCap.Front

namespace N76UniformZeroCap
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem reverse_two_zeros (R : List Nat) (h : Nat) (hh : h≤1) (hR : bounded R) :
    (digits (0::0::R).reverse h).reverse =
      0 :: exitCarry R.reverse h :: (digits R.reverse h).reverse := by
  have hg := exit_bound R.reverse h hh (by simpa [bounded] using hR)
  have hd : exitCarry R.reverse h/10=0 := by omega
  have hm : exitCarry R.reverse h%10=exitCarry R.reverse h := by omega
  simp only [reverse_digits_cons, reverse_exit_cons, Nat.zero_add, hd, hm, Nat.zero_mod]

theorem raw_one (f : CapFrame) (l : Nat) (R : List Nat)
    (hf : Shape f) (hH : f.highLeft0.length=1) (hR : bounded R)
    (hL : (if exitCarry R 0=0 then f.lowHead0 else f.lowHead1)=[l]) :
    frameWindow (rightFrame f 0 0 0) (0::0::R) =
      0 :: 0 :: body1 R f.highIn l := by
  have e0 : f.highRight0=[] := List.length_eq_zero_iff.mp (by have := hf.highSum; omega)
  have e1 : f.highRight1=[] := List.length_eq_zero_iff.mp (by rw [hf.highRight,e0]; rfl)
  have hd := reverse_two_zeros R f.highIn hf.highIn hR
  simp only [frameWindow_operands, lowOperand, highOperand, loPad, hiPad, endPad,
    rightFrame, body1, hH, List.replicate_succ, List.replicate_zero,
    digits, exitCarry, Nat.zero_add, Nat.zero_mod, Nat.zero_div,
    ite_self, List.cons_append, hL, hd, e0, e1, List.append_nil,
    List.nil_append, List.zipWith_cons_cons]

theorem raw_zero (f : CapFrame) (l r : Nat) (R : List Nat)
    (hf : Shape f) (hH : f.highLeft0.length=0) (hR : bounded R)
    (hL : (if exitCarry R 0=0 then f.lowHead0 else f.lowHead1)=[l])
    (hRpad : (if exitCarry R 0=0 then f.highRight0 else f.highRight1)=[r]) :
    frameWindow (rightFrame f 0 0 0) (0::0::R) =
      0 :: exitCarry R.reverse f.highIn :: body0 R f.highIn l r := by
  have hd := reverse_two_zeros R f.highIn hf.highIn hR
  simp only [frameWindow_operands, lowOperand, highOperand, loPad, hiPad, endPad,
    rightFrame, body0, hH, List.replicate_zero,
    digits, exitCarry, Nat.zero_add, Nat.zero_mod, Nat.zero_div,
    ite_self, List.cons_append, hL, hd, hRpad, List.append_nil,
    List.nil_append, List.zipWith_cons_cons]

private theorem body1_length (R : List Nat) (h l : Nat) :
    (body1 R h l).length=R.length+1 := by
  simp [body1, List.length_zipWith, digits_length]

private theorem body0_length (R : List Nat) (h l r : Nat) :
    (body0 R h l r).length=R.length+1 := by
  simp [body0, List.length_zipWith, digits_length]

private theorem extract_front (R Z T B : List Nat) (m i j : Nat)
    (hm : m≤1) (hT : m+T.length=1) (hLen : B.length=R.length+1)
    (hEq : B=List.replicate m 0++Z++T)
    (hf : Front B j) (hj : j≤i) (hi : i<R.length) :
    ∃ s, Front Z s ∧ s+m≤i := by
  have hmm : m=0 ∨ m=1 := by omega
  rcases hmm with rfl | rfl
  · simp only [List.replicate_zero, List.nil_append] at hEq
    have he := congrArg List.length hEq
    simp only [List.length_append] at he
    have hz : Z.length=R.length := by omega
    have hf' : Front (Z++T) j := hEq ▸ hf
    exact ⟨j,front_append_left Z T j hf' (by omega),by omega⟩
  · simp only [List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append] at hEq
    have he := congrArg List.length hEq
    simp only [List.length_cons, List.length_append] at he
    have hz : Z.length=R.length := by omega
    have hf' : Front (0::(Z++T)) j := hEq ▸ hf
    cases hf' with
    | here hp => omega
    | @zero Q s hs =>
      exact ⟨s,front_append_left Z T s hs (by omega),by omega⟩

/-- For the actual synthetic zero-bulk right edge, a nonzero front never
moves right. Every original left crop advances it by an additional cell. -/
theorem cap_front (f : CapFrame) (R Z : List Nat) (i : Nat)
    (hf : Shape f)
    (ha : Accept (rightFrame f 0 0 0) (0::0::R) (0::0::Z))
    (hfront : Front R i) :
    ∃ j, Front Z j ∧ j+f.targetLeft.length≤i := by
  have hR : bounded R := by
    intro x hx
    exact ha.1 x (by simp [hx])
  have hLlen : (if exitCarry R 0=0 then f.lowHead0 else f.lowHead1).length=1 := by
    split <;> first | exact hf.lowHead0 | exact hf.lowHead1
  obtain ⟨l,hL⟩ := List.length_eq_one_iff.mp hLlen
  have hH : f.highLeft0.length=0 ∨ f.highLeft0.length=1 := by have := hf.highSum; omega
  have hm : f.targetLeft.length=0 ∨ f.targetLeft.length=1 := by have := hf.targetSum; omega
  have hmle : f.targetLeft.length≤1 := by have := hf.targetSum; omega
  have hi := hfront.lt_length
  rcases hH with hH | hH
  · have hrlen : (if exitCarry R 0=0 then f.highRight0 else f.highRight1).length=1 := by
      split
      · have := hf.highSum; omega
      · rw [hf.highRight]; have := hf.highSum; omega
    obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp hrlen
    have he := ha.2.2.1
    rw [raw_zero f l r R hf hH hR hL hr] at he
    have hz : exitCarry R.reverse f.highIn=0 := by
      rcases hm with hm | hm <;>
        simp only [rightFrame, hm, List.replicate_succ, List.replicate_zero,
          List.cons_append, List.nil_append, List.cons.injEq] at he <;>
        exact he.2.1
    have hbody : body0 R f.highIn l r=
        List.replicate f.targetLeft.length 0++Z++f.targetRight := by
      rcases hm with hm | hm <;>
        simpa only [rightFrame, hm, List.replicate_succ, List.replicate_zero, hz,
          List.cons_append, List.nil_append, List.cons.injEq, true_and] using he
    obtain ⟨j,hj,hfj⟩ := body0_front R f.highIn l r i hf.highIn hR hz hfront
    exact extract_front R Z f.targetRight _ f.targetLeft.length i j hmle hf.targetSum
      (body0_length R f.highIn l r) hbody hfj hj hi
  · have he := ha.2.2.1
    rw [raw_one f l R hf hH hR hL] at he
    have hbody : body1 R f.highIn l=
        List.replicate f.targetLeft.length 0++Z++f.targetRight := by
      rcases hm with hm | hm <;>
        simpa only [rightFrame, hm, List.replicate_succ, List.replicate_zero,
          List.cons_append, List.nil_append, List.cons.injEq, true_and] using he
    exact extract_front R Z f.targetRight _ f.targetLeft.length i i hmle hf.targetSum
      (body1_length R f.highIn l) hbody (body1_front R f.highIn l i hf.highIn hR hfront)
      (Nat.le_refl _) hi

#print axioms cap_front
end N76UniformZeroCap
