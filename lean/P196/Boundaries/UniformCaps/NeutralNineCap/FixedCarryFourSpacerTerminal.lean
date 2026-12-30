import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerStepTwo

/-!
An exact original-right-border obstruction for the head-four spacer family.
All spacer lengths remain symbolic. The complete windows at phases two,
three and four retain both neutral collars and the original target borders.
No finite root search, mirrored cap, or returned peeled tail is used.
-/
namespace NeutralNineCap.FixedCarryFourSpacerTerminal

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.RepairedUniform
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def V (k a b : Nat) : List Nat := pad [9,9] 9 k [a,b]

private theorem low2 (k : Nat) :
    digits (V k 12 10) 0=pad [9,9] 9 k [2,1] :=
  digits_pad [9,9] [12,10] 9 0 k (by decide)

private theorem lowExit2 (k : Nat) : exitCarry (V k 12 10) 0=1 :=
  exit_pad [9,9] [12,10] 9 0 k (by decide)

private theorem high2 (k : Nat) :
    (digits (V k 12 10).reverse 1).reverse=pad [0,0] 0 k [3,1] := by
  unfold V
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [pad,List.reverse_append,List.reverse_replicate,List.append_assoc] <;> rfl

private theorem window2 (k : Nat) :
    frameWindow (rightFrame (tableFrame 2) 0 0 9) (V k 12 10)=V k 2 4++[2] := by
  unfold frameWindow window
  simp only [rightFrame,frame2_eq,f2,lowExit2,ite_self,Nat.one_ne_zero,if_false]
  simp only [if_true,List.append_nil]
  change List.zipWith (·+·) (digits (V k 12 10) 0++[1])
    ([0]++(digits (V k 12 10).reverse 1).reverse)=_
  rw [low2,high2]
  simp only [V,pad,List.append_assoc,List.cons_append,List.nil_append]
  rw [← rep_slide 0 k [3,1]]
  change List.zipWith (·+·) (pad [9,9] 9 k [2,1,1])
    (pad [0,0] 0 k [0,3,1])=pad [9,9] 9 k [2,4,2]
  exact zip_pad [9,9] [0,0] [2,1,1] [0,3,1] 9 0 k (by decide)

private theorem low3 (k : Nat) :
    digits (V k 2 4) 1=pad [0,0] 0 k [3,4] :=
  digits_pad [9,9] [2,4] 9 1 k (by decide)

private theorem lowExit3 (k : Nat) : exitCarry (V k 2 4) 1=0 :=
  exit_pad [9,9] [2,4] 9 1 k (by decide)

private theorem high3 (k : Nat) :
    (digits (V k 2 4).reverse 0).reverse=pad [9,9] 9 k [2,4] := by
  unfold V
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [pad,List.reverse_append,List.reverse_replicate,List.append_assoc] <;> rfl

private theorem window3 (k : Nat) :
    frameWindow (rightFrame (tableFrame 3) 1 9 9) (V k 2 4)=V k 5 8++[4] := by
  unfold frameWindow window
  simp only [rightFrame,frame3_eq,f3,lowExit3,ite_self,if_pos rfl]
  change List.zipWith (·+·) (digits (V k 2 4) 1++[2])
    ((digits (V k 2 4).reverse 0).reverse++[2])=_
  rw [low3,high3]
  simp only [V,pad,List.append_assoc]
  change List.zipWith (·+·) (pad [0,0] 0 k [3,4,2])
    (pad [9,9] 9 k [2,4,2])=pad [9,9] 9 k [5,8,4]
  exact zip_pad [0,0] [9,9] [3,4,2] [2,4,2] 0 9 k (by decide)

private theorem low4 (k : Nat) :
    digits (V k 5 8) 1=pad [0,0] 0 k [6,8] :=
  digits_pad [9,9] [5,8] 9 1 k (by decide)

private theorem lowExit4 (k : Nat) : exitCarry (V k 5 8) 1=0 :=
  exit_pad [9,9] [5,8] 9 1 k (by decide)

private theorem high4 (k : Nat) :
    (digits (V k 5 8).reverse 0).reverse=pad [9,9] 9 k [5,8] := by
  unfold V
  rw [pad_reverse,digits_pad _ _ _ _ _ (by decide)]
  simp only [pad,List.reverse_append,List.reverse_replicate,List.append_assoc] <;> rfl

private theorem window4 (k : Nat) :
    frameWindow (rightFrame (tableFrame 4) 1 9 9) (V k 5 8)=V k 15 13++[12] := by
  unfold frameWindow window
  simp only [rightFrame,frame4_eq,f4,lowExit4,ite_self,if_pos rfl]
  simp only [if_true,List.append_nil]
  change List.zipWith (·+·) (digits (V k 5 8) 1++[4])
    ([9]++(digits (V k 5 8).reverse 0).reverse)=_
  rw [low4,high4]
  simp only [V,pad,List.append_assoc,List.cons_append,List.nil_append]
  rw [← rep_slide 9 k [5,8]]
  change List.zipWith (·+·) (pad [0,0] 0 k [6,8,4])
    (pad [9,9] 9 k [9,5,8])=pad [9,9] 9 k [15,13,12]
  exact zip_pad [0,0] [9,9] [6,8,4] [9,5,8] 0 9 k (by decide)

/-- The sole suffix surviving the first two edges cannot meet the original
phase-four right border. The full return, not a shifted substitute, is used. -/
theorem fixed_zero_fourteen_suffix_impossible (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (m : Nat) (hm : 0<m) :
    Q 0≠4::(List.replicate m 9++[14,1,4]) := by
  intro hr
  have r2 := FixedCarryFourSpacerStepTwo.fixed_zero_four_spacer_phase_two Q h m hm hr
  have e2 := (h 2 (by decide)).2.2.2.1
  change frameWindow (rightFrame (tableFrame 2) 0 0 9) (9::9::Q 2)=
    (9::9::Q 3)++[2] at e2
  rw [r2] at e2
  change frameWindow (rightFrame (tableFrame 2) 0 0 9) (V (m+2) 12 10)=
    (9::9::Q 3)++[2] at e2
  rw [window2] at e2
  have r3 : 9::9::Q 3=V (m+2) 2 4 := (List.append_cancel_right e2).symm
  have e3 := (h 3 (by decide)).2.2.2.1
  change frameWindow (rightFrame (tableFrame 3) 1 9 9) (9::9::Q 3)=
    (9::9::Q 4)++[4] at e3
  rw [r3,window3] at e3
  have r4 : 9::9::Q 4=V (m+2) 5 8 := (List.append_cancel_right e3).symm
  have e4 := (h 4 (by decide)).2.2.2.1
  change frameWindow (rightFrame (tableFrame 4) 1 9 9) (9::9::Q 4)=
    (9::9::Q 5)++[5] at e4
  rw [r4,window4] at e4
  have he := congrArg List.getLast? e4
  simp only [List.getLast?_concat] at he
  contradiction

/-- No spacer length in this explicit suffix family returns under the exact
fixedCarry 0 stream. Charge handles zero and even lengths; the symbolic
original-edge obstruction handles every remaining length. -/
theorem fixed_zero_four_spacer_no_returning (Q : Nat → List Nat)
    (m d u : Nat) (hu : u=1 ∨ u=10)
    (hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14)
    (hroot : Q 0=4::(List.replicate m 9++[d,u,4])) :
    ¬ ReturningNeutralRightCap (fixedCarry 0) Q := by
  intro h
  have hcharge := FourSpacerReturn.returning_four_spacer_root_choices
    (fixedCarry 0) Q h ⟨0,by decide⟩ m d u hu hd hroot
  have hm : 0<m := by
    have hodd := hcharge.1
    omega
  obtain ⟨_,rfl,rfl⟩ :=
    FixedCarryFourSpacerStepTwo.fixed_zero_four_spacer_only_suffix Q h m d u hm hu hd hroot
  exact fixed_zero_fourteen_suffix_impossible Q h m hm hroot

#print axioms fixed_zero_fourteen_suffix_impossible
#print axioms fixed_zero_four_spacer_no_returning

end NeutralNineCap.FixedCarryFourSpacerTerminal
