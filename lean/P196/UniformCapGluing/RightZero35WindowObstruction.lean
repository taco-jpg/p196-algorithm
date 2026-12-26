import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED. INERT RESEARCH OBSTRUCTION.

The exact seven finite words below satisfy the three alternating suffix
window identities used in the zero35 investigation, including their real
terminal digits 5, 5 and 2 and the displayed computed exit carries. Thus
those identities alone do not give a finite-suffix contradiction.

This is not a Right228 witness: no phase30 predecessor, remaining phase
edges, periodic closure, or natural-number entry is asserted. The second
theorem proves that its prefix [2,0] cannot follow fourth coefficient9
through the particular complete shifted window supplied by the C14
moving30 adapter. It identifies a required predecessor constraint rather
than claiming a cap or excluding the whole zero35 branch.

No registry entry or native selection accompanies this diagnostic.
-/
namespace N76RightZero35WindowObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- A literal compatibility witness for the stated finite-word relaxation.
Every exit is computed from the same word used in its window identity. -/
theorem exact_finite_window_witness :
    let A : List Nat := [2,0,14,16,0,5]
    let B : List Nat := [5,1,9,13,1,10]
    let C : List Nat := [14,6,11,3,5,2]
    let D : List Nat := [9,14,2,7,10,4]
    let U : List Nat := [9,5,7,9,8,5]
    let V : List Nat := [9,11,14,18,16,10]
    let W : List Nat := [2,2,7,14,16,8]
    (∀ T ∈ [A,B,C,D,U,V,W],∀ x ∈ T,x≤18) ∧
    exitCarry A.reverse 0=0 ∧ exitCarry A 1=0 ∧
    aligned A 1 0=B ∧ exitCarry B.reverse 0=0 ∧
    window B 0 0 [4+exitCarry B 0] [9] []=C++[5] ∧
    exitCarry C.reverse 0=1 ∧ exitCarry C 1=0 ∧
    aligned C 1 0=D ∧
    window D 1 1 [exitCarry D 1]
      [8+exitCarry D.reverse 1] []=U++[5] ∧
    exitCarry U.reverse 0=0 ∧ exitCarry U 1=0 ∧
    aligned U 1 0=V ∧
    window V 1 1 [exitCarry V 1]
      [1+exitCarry V.reverse 1] []=W++[2] ∧
    exitCarry W.reverse 0=0 ∧ A.take 2=[2,0] := by
  decide +kernel

/- Exact generic list support already used by the pending C14 coupling.
   This private copy has zero new mathematical credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem shifted_head_lower (T : List Nat) (l i L b : Nat) :
    b≤(window T l i [L] [b] []).headD 0 := by
  cases T with
  | nil =>
    change b≤L+b
    omega
  | cons q T =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons]
    change b≤(q+l)%10+b
    omega

/-- The C14 moving30 suffix equation cannot produce [9,2,0].
The shifted border includes its actual source-word reverse exit.
The argument also covers empty and singleton source words. -/
theorem shifted_prefix920_impossible
    (T X : List Nat) (L : Nat)
    (bound : ∀ x ∈ T,x≤18) :
    window T 1 1 [L] [8+exitCarry T.reverse 1] []≠9::2::0::X := by
  intro whole
  cases T with
  | nil =>
    have hn := congrArg List.length whole
    simp [window,digits] at hn
  | cons a T =>
    have abound : a≤18 := bound a (by simp)
    have tbound : ∀ x ∈ T,x≤18 :=
      fun x hx => bound x (by simp [hx])
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at whole
    have first := (List.cons.inj whole).1
    have tail := (List.cons.inj whole).2
    cases T with
    | nil =>
      have hn := congrArg List.length tail
      simp [window,digits] at hn
    | cons b B =>
      have bbound : b≤18 := tbound b (by simp)
      have btail : ∀ x ∈ B,x≤18 :=
        fun x hx => tbound x (by simp [hx])
      let r : Nat := exitCarry B.reverse 1
      have rbound : r≤1 :=
        exit_bound B.reverse 1 (by decide) (by simpa using btail)
      simp only [reverse_exit] at first tail
      change (a+1)%10+(8+(a+(b+r)/10)/10)=9 at first
      rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at tail
      have second := (List.cons.inj tail).1
      have rest := (List.cons.inj tail).2
      change (b+(a+1)/10)%10+(a+(b+r)/10)%10=2 at second
      change window B ((b+(a+1)/10)/10) 1 [L] [(b+r)%10] []=0::X at rest
      have lower := shifted_head_lower B ((b+(a+1)/10)/10) 1 L ((b+r)%10)
      rw [rest] at lower
      change (b+r)%10≤0 at lower
      have qcases : (b+r)/10=0 ∨ (b+r)/10=1 := by omega
      rcases qcases with zero|one
      · rw [zero] at first second
        have azero : a=0 := by
          simp only [Nat.add_zero] at first
          have quotient_bound : a/10≤1 := by omega
          have quotient_cases : a/10=0 ∨ a/10=1 := by omega
          rcases quotient_cases with hq | hq
          · rw [hq] at first
            omega
          · rw [hq] at first
            omega
        rw [azero] at second
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
          at second
        omega
      · rw [one] at first second
        have acases : a=0 ∨ a=9 := by omega
        rcases acases with azero|anine
        · rw [azero] at second
          simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
            at second
          omega
        · rw [anine] at second
          simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
            at second
          omega

end N76RightZero35WindowObstruction
#print axioms N76RightZero35WindowObstruction.exact_finite_window_witness
#print axioms N76RightZero35WindowObstruction.shifted_prefix920_impossible
