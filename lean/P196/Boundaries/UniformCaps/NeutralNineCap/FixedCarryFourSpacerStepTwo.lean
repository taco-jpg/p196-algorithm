import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerOpening

/-!
Exact first-two-edge words for the surviving head-four spacer alternatives.
The spacer length is symbolic. Both exterior target cells are retained in
the window equalities. No root enumeration or returned peeled tail is used.
-/
namespace NeutralNineCap.FixedCarryFourSpacerStepTwo

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def W0 (n d u : Nat) : List Nat := pad [9,9,4,9] 9 n [d,u,4]
private def W1 (n d u : Nat) : List Nat := pad [9,9,14,14] 9 n [d,u,5]
private def W2 (n d u : Nat) : List Nat := pad [9,9,9,9] 9 n [d,u,10]

private theorem low0_twelve (n : Nat) :
    digits (W0 n 12 10) 1=pad [0,0,5,9] 9 n [2,1,5] := by
  unfold W0
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl

private theorem low0_fourteen (n : Nat) :
    digits (W0 n 14 1) 1=pad [0,0,5,9] 9 n [4,2,4] := by
  unfold W0
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl

private theorem lowExit0_twelve (n : Nat) : exitCarry (W0 n 12 10) 1=0 := by
  unfold W0
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl

private theorem lowExit0_fourteen (n : Nat) : exitCarry (W0 n 14 1) 1=0 := by
  unfold W0
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl

private theorem high0_twelve (n : Nat) :
    (digits (W0 n 12 10).reverse 1).reverse=pad [9,9,5,0] 0 n [3,0,5] := by
  unfold W0
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [pad,List.reverse_append,List.reverse_replicate,List.append_assoc] <;> rfl

private theorem high0_fourteen (n : Nat) :
    (digits (W0 n 14 1).reverse 1).reverse=pad [9,9,5,0] 0 n [4,1,5] := by
  unfold W0
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [pad,List.reverse_append,List.reverse_replicate,List.append_assoc] <;> rfl

private theorem window0_twelve (n : Nat) :
    frameWindow (rightFrame (tableFrame 0) 1 9 9) (W0 n 12 10)=
      W1 n 2 4++[5] := by
  unfold frameWindow window
  simp only [rightFrame,frame0_eq,f0,lowExit0_twelve,ite_self,if_pos rfl]
  simp only [if_true,List.append_nil]
  change List.zipWith (·+·) (digits (W0 n 12 10) 1++[0])
    ([9]++(digits (W0 n 12 10).reverse 1).reverse)=_
  rw [low0_twelve,high0_twelve]
  simp only [W1,pad,List.append_assoc,List.cons_append,List.nil_append]
  rw [← rep_slide 0 n [3,0,5]]
  change List.zipWith (·+·) (pad [0,0,5,9] 9 n [2,1,5,0])
    (pad [9,9,9,5] 0 n [0,3,0,5])=pad [9,9,14,14] 9 n [2,4,5,5]
  exact zip_pad [0,0,5,9] [9,9,9,5] [2,1,5,0] [0,3,0,5] 9 0 n (by decide)

private theorem window0_fourteen (n : Nat) :
    frameWindow (rightFrame (tableFrame 0) 1 9 9) (W0 n 14 1)=
      W1 n 4 6++[5] := by
  unfold frameWindow window
  simp only [rightFrame,frame0_eq,f0,lowExit0_fourteen,ite_self,if_pos rfl]
  simp only [if_true,List.append_nil]
  change List.zipWith (·+·) (digits (W0 n 14 1) 1++[0])
    ([9]++(digits (W0 n 14 1).reverse 1).reverse)=_
  rw [low0_fourteen,high0_fourteen]
  simp only [W1,pad,List.append_assoc,List.cons_append,List.nil_append]
  rw [← rep_slide 0 n [4,1,5]]
  change List.zipWith (·+·) (pad [0,0,5,9] 9 n [4,2,4,0])
    (pad [9,9,9,5] 0 n [0,4,1,5])=pad [9,9,14,14] 9 n [4,6,5,5]
  exact zip_pad [0,0,5,9] [9,9,9,5] [4,2,4,0] [0,4,1,5] 9 0 n (by decide)

private theorem low1_twelve (n : Nat) :
    digits (W1 n 2 4) 0=pad [9,9,4,5] 0 n [3,4,5] := by
  unfold W1
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl

private theorem low1_fourteen (n : Nat) :
    digits (W1 n 4 6) 0=pad [9,9,4,5] 0 n [5,6,5] := by
  unfold W1
  rw [digits_pad _ _ _ _ _ (by decide)]
  rfl

private theorem lowExit1_twelve (n : Nat) : exitCarry (W1 n 2 4) 0=0 := by
  unfold W1
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl

private theorem lowExit1_fourteen (n : Nat) : exitCarry (W1 n 4 6) 0=0 := by
  unfold W1
  rw [exit_pad _ _ _ _ _ (by decide)]
  rfl

private theorem high1_twelve (n : Nat) :
    (digits (W1 n 2 4).reverse 0).reverse=pad [0,0,5,4] 9 n [2,4,5] := by
  unfold W1
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [pad,List.reverse_append,List.reverse_replicate,List.append_assoc] <;> rfl

private theorem high1_fourteen (n : Nat) :
    (digits (W1 n 4 6).reverse 0).reverse=pad [0,0,5,4] 9 n [4,6,5] := by
  unfold W1
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [pad,List.reverse_append,List.reverse_replicate,List.append_assoc] <;> rfl

private theorem window1_twelve (n : Nat) :
    frameWindow (rightFrame (tableFrame 1) 0 0 9) (W1 n 2 4)=
      W2 n 5 8++[10] := by
  unfold frameWindow window
  simp only [rightFrame,frame1_eq,f1,lowExit1_twelve,ite_self,if_pos rfl]
  change List.zipWith (·+·) (digits (W1 n 2 4) 0++[5])
    ((digits (W1 n 2 4).reverse 0).reverse++[5])=_
  rw [low1_twelve,high1_twelve]
  simp only [W2,pad,List.append_assoc]
  change List.zipWith (·+·) (pad [9,9,4,5] 0 n [3,4,5,5])
    (pad [0,0,5,4] 9 n [2,4,5,5])=pad [9,9,9,9] 9 n [5,8,10,10]
  exact zip_pad [9,9,4,5] [0,0,5,4] [3,4,5,5] [2,4,5,5] 0 9 n (by decide)

private theorem window1_fourteen (n : Nat) :
    frameWindow (rightFrame (tableFrame 1) 0 0 9) (W1 n 4 6)=
      W2 n 9 12++[10] := by
  unfold frameWindow window
  simp only [rightFrame,frame1_eq,f1,lowExit1_fourteen,ite_self,if_pos rfl]
  change List.zipWith (·+·) (digits (W1 n 4 6) 0++[5])
    ((digits (W1 n 4 6).reverse 0).reverse++[5])=_
  rw [low1_fourteen,high1_fourteen]
  simp only [W2,pad,List.append_assoc]
  change List.zipWith (·+·) (pad [9,9,4,5] 0 n [5,6,5,5])
    (pad [0,0,5,4] 9 n [4,6,5,5])=pad [9,9,9,9] 9 n [9,12,10,10]
  exact zip_pad [9,9,4,5] [0,0,5,4] [5,6,5,5] [4,6,5,5] 0 9 n (by decide)

private theorem second_row_twelve (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q) (n : Nat)
    (hr : Q 0=4::(List.replicate (n+1) 9++[12,10,4])) :
    9::9::Q 2=W2 n 5 8 := by
  have e0 := (h 0 (by decide)).2.2.2.1
  change frameWindow (rightFrame (tableFrame 0) 1 9 9) (9::9::Q 0)=
    (9::9::Q 1)++[5] at e0
  rw [hr] at e0
  change frameWindow (rightFrame (tableFrame 0) 1 9 9) (W0 n 12 10)=
    (9::9::Q 1)++[5] at e0
  rw [window0_twelve] at e0
  have r1 : 9::9::Q 1=W1 n 2 4 := (List.append_cancel_right e0).symm
  have e1 := (h 1 (by decide)).2.2.2.1
  change frameWindow (rightFrame (tableFrame 1) 0 0 9) (9::9::Q 1)=
    (9::9::Q 2)++[10] at e1
  rw [r1,window1_twelve] at e1
  exact (List.append_cancel_right e1).symm

private theorem second_row_fourteen (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q) (n : Nat)
    (hr : Q 0=4::(List.replicate (n+1) 9++[14,1,4])) :
    9::9::Q 2=W2 n 9 12 := by
  have e0 := (h 0 (by decide)).2.2.2.1
  change frameWindow (rightFrame (tableFrame 0) 1 9 9) (9::9::Q 0)=
    (9::9::Q 1)++[5] at e0
  rw [hr] at e0
  change frameWindow (rightFrame (tableFrame 0) 1 9 9) (W0 n 14 1)=
    (9::9::Q 1)++[5] at e0
  rw [window0_fourteen] at e0
  have r1 : 9::9::Q 1=W1 n 4 6 := (List.append_cancel_right e0).symm
  have e1 := (h 1 (by decide)).2.2.2.1
  change frameWindow (rightFrame (tableFrame 1) 0 0 9) (9::9::Q 1)=
    (9::9::Q 2)++[10] at e1
  rw [r1,window1_fourteen] at e1
  exact (List.append_cancel_right e1).symm

private theorem no_twelve_suffix (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q) (n : Nat) :
    Q 0≠4::(List.replicate (n+1) 9++[12,10,4]) := by
  intro hr
  have r2 := second_row_twelve Q h n hr
  have r2' : Q 2=9::9::(List.replicate n 9++[5,8,10]) := by
    exact (List.cons.inj (List.cons.inj r2).2).2
  have hz : exitCarry (Q 2).reverse (tableFrame 2).highIn=0 := by
    rw [r2']
    change exitCarry (pad [9,9] 9 n [5,8,10]).reverse 1=0
    rw [pad_reverse,exit_pad _ _ _ _ _ (by decide)]
    rfl
  have hop := returning_neutral_actual_opposition (fixedCarry 0) Q h 2 (by decide)
  change 0+exitCarry (Q 2).reverse (tableFrame 2).highIn=1 at hop
  rw [hz] at hop
  contradiction

/-- The original full return eliminates the twelve-ten suffix for every
positive spacer length. The only remaining charge alternative is fourteen-one. -/
theorem fixed_zero_four_spacer_only_suffix (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (m d u : Nat) (hm : 0<m)
    (hu : u=1 ∨ u=10)
    (hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14)
    (hroot : Q 0=4::(List.replicate m 9++[d,u,4])) :
    m%2=1 ∧ d=14 ∧ u=1 := by
  obtain ⟨hodd,hchoices⟩ :=
    FixedCarryFourSpacerOpening.fixed_zero_four_spacer_suffix_options Q h m d u hm hu hd hroot
  refine ⟨hodd,?_⟩
  rcases hchoices with ⟨rfl,rfl⟩ | hlarge
  · cases m with
    | zero => omega
    | succ n => exact False.elim (no_twelve_suffix Q h n hroot)
  · exact hlarge

/-- The surviving suffix regenerates a long leading-nine run after the
first two actual edges. This is an exact row identity, not a returned tail. -/
theorem fixed_zero_four_spacer_phase_two (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (m : Nat) (hm : 0<m)
    (hroot : Q 0=4::(List.replicate m 9++[14,1,4])) :
    Q 2=List.replicate (m+2) 9++[12,10] := by
  cases m with
  | zero => omega
  | succ n =>
    have r2 := second_row_fourteen Q h n hroot
    have r2' : Q 2=9::9::(List.replicate n 9++[9,12,10]) := by
      exact (List.cons.inj (List.cons.inj r2).2).2
    rw [r2',rep_slide 9 n [12,10]]
    rfl

#print axioms fixed_zero_four_spacer_only_suffix
#print axioms fixed_zero_four_spacer_phase_two

end NeutralNineCap.FixedCarryFourSpacerStepTwo
