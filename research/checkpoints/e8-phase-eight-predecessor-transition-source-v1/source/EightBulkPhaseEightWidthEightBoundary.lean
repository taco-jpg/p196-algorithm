import P196.NeutralNineCap.EightBulkPhaseEightPredecessorTransition

/-! SOURCE ONLY; uncompiled. Finite width8 boundary test of the SAME
z10 exceptional return. All displayed caps are forced by original
full-window equalities; none is independently asserted to satisfy Accept.
The finite source table covers exactly19*5*2*2*2 coefficient choices. -/
namespace NeutralNineCap.EightBulkPhaseEightWidthEightBoundary

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseEightSuffixRestriction
open NeutralNineCap.EightBulkPhaseEightFifthCellRestriction
open NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction
open NeutralNineCap.EightBulkPhaseEightSeventhPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingEighthListExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightSeventhPredecessor
    `NeutralNineCap.EightBulkPhaseEightSeventhPredecessor.nat_list_getD_ext))

private def pChoice (i : Fin 5) : Nat := [4,5,13,14,18].getD i.val 0
private def binaryChoice (lo hi : Nat) (i : Fin 2) : Nat :=
  if i.val=0 then lo else hi

private def phaseNineProjection (r p : Nat) : List Nat :=
  [r%10+(r+(p+1)/10)/10,
   (p+r/10)%10+(r+(p+1)/10)%10,
   (18+p/10)%10+(p+1)%10,10,7,11,10,6]

private def possibleNine : List (List Nat) := [
  [0,4,13,10,7,11,10,6],
  [0,5,14,10,7,11,10,6],
  [0,9,18,10,7,11,10,6],
  [1,5,13,10,7,11,10,6],
  [1,6,14,10,7,11,10,6],
  [1,10,18,10,7,11,10,6],
  [2,6,13,10,7,11,10,6],
  [2,7,14,10,7,11,10,6],
  [2,11,18,10,7,11,10,6],
  [3,7,13,10,7,11,10,6],
  [3,8,14,10,7,11,10,6],
  [3,12,18,10,7,11,10,6],
  [4,8,13,10,7,11,10,6],
  [4,9,14,10,7,11,10,6],
  [4,13,18,10,7,11,10,6],
  [5,9,13,10,7,11,10,6],
  [5,10,14,10,7,11,10,6],
  [5,14,18,10,7,11,10,6],
  [6,10,13,10,7,11,10,6],
  [6,11,14,10,7,11,10,6],
  [6,15,18,10,7,11,10,6],
  [7,11,13,10,7,11,10,6],
  [7,12,14,10,7,11,10,6],
  [7,16,18,10,7,11,10,6],
  [8,12,13,10,7,11,10,6],
  [8,13,14,10,7,11,10,6],
  [8,17,18,10,7,11,10,6],
  [9,13,13,10,7,11,10,6],
  [9,14,14,10,7,11,10,6],
  [10,3,13,10,7,11,10,6],
  [10,4,14,10,7,11,10,6],
  [10,8,18,10,7,11,10,6],
  [9,18,18,10,7,11,10,6]
]

/-- Exact original window, including the fixed bulk and terminal.
This theorem does not independently supply the other Accept fields. -/
private theorem width_eight_first_window_table :
    ∀ r : Fin 19, ∀ p : Fin 5, ∀ a b c : Fin 2,
      frameWindow (rightFrameAt 8)
        (word 8++[r.val,pChoice p,18,10,binaryChoice 6 15 a,
          binaryChoice 5 14 b,binaryChoice 5 14 c,10])=
      (rightFrameAt 8).targetLeft++
        (word 9++phaseNineProjection r.val (pChoice p))++
        (rightFrameAt 8).targetRight := by
  decide

private theorem projection_cover :
    ∀ r : Fin 19, ∀ p : Fin 5,
      phaseNineProjection r.val (pChoice p)∈possibleNine := by
  decide

private theorem eight_expansion (Q : List Nat) (hlen : Q.length=8) :
    Q=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,
       Q.getD 4 0,Q.getD 5 0,Q.getD 6 0,Q.getD 7 0] := by
  apply existingEighthListExt
  · simpa only [List.length_cons,List.length_nil] using hlen
  · intro i hi
    have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem width_eight_next_cap
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8) (u : Nat) (C D : List Nat)
    (hC : periodicRow (304*k) R u=C) (hD : D.length=8)
    (heval : frameWindow (rightFrameAt u) (word u++C)=
      (rightFrameAt u).targetLeft++(word (u+1)++D)++(rightFrameAt u).targetRight) :
    periodicRow (304*k) R (u+1)=D := by
  have hh := (existingFifthEdge k R hk h u).2.2.1
  rw [hC] at hh
  have he := hh.symm.trans heval
  simp only [List.append_assoc] at he
  have h1 := List.append_inj_right he
    (show (rightFrameAt u).targetLeft.length=(rightFrameAt u).targetLeft.length from rfl)
  have h2 := List.append_inj_right h1
    (show (word (u+1)).length=(word (u+1)).length from rfl)
  exact List.append_inj_left h2
    ((existingFifthWidth k R hk h (u+1)).trans (hw.trans hD.symm))

private theorem boundary_case_00
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[0,4,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[1,9,7,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[1,10,16,8,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[4,1,13,17,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[4,5,5,12,16,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[9,10,11,5,13,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[10,0,3,7,9,13,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_01
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[0,5,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[1,11,9,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[1,3,1,11,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[3,6,3,2,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[3,9,9,5,11,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[7,18,18,11,3,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,16,18,11,5,3,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have h16 : periodicRow (304*k) R 16=[13,18,3,11,6,2,4,10] :=
    width_eight_next_cap k R hk h hw 15 _ _ h15 rfl (by rfl)
  have h17 : periodicRow (304*k) R 17=[11,13,12,5,8,8,6,5] :=
    width_eight_next_cap k R hk h hw 16 _ _ h16 rfl (by rfl)
  have h18 : periodicRow (304*k) R 18=[3,8,5,11,16,16,12,10] :=
    width_eight_next_cap k R hk h hw 17 _ _ h17 rfl (by rfl)
  have h19 : periodicRow (304*k) R 19=[10,11,13,7,9,14,10,4] :=
    width_eight_next_cap k R hk h hw 18 _ _ h18 rfl (by rfl)
  have h20 : periodicRow (304*k) R 20=[1,4,7,16,9,9,1,9] :=
    width_eight_next_cap k R hk h hw 19 _ _ h19 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 20).2.2.1
  rw [h20] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 16 0) he
  have hl : (word 21++periodicRow (304*k) R 21).length=16 := by
    have hw0 := (existingFifthPorts 21).1
    have hr := existingFifthWidth k R hk h 21
    simp only [List.length_append,hw0,hr,hw]
  have ht := existingFifthAppendGet
    (word 21++periodicRow (304*k) R 21) [5] 0
  have ht' : ((word 21++periodicRow (304*k) R 21)++[5]).getD 16 0=5 := by
    simpa only [hl,Nat.add_zero] using ht
  change (0 : Nat)=
    ((word 21++periodicRow (304*k) R 21)++[5]).getD 16 0 at hh
  rw [ht'] at hh
  omega

private theorem boundary_case_02
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[0,9,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[2,9,17,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[2,12,7,9,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[6,4,15,18,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[6,10,10,15,17,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[14,1,2,12,15,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[5,6,3,5,9,15,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (11 : Nat)=16 at hh
  omega

private theorem boundary_case_03
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[1,5,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[3,11,7,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[3,5,9,8,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[7,10,18,16,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,8,10,16,15,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[15,17,1,14,11,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[6,14,9,6,7,11,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (14 : Nat)=16 at hh
  omega

private theorem boundary_case_04
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[1,6,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[3,13,9,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[3,7,3,11,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[7,14,7,2,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,12,12,9,11,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[16,5,6,0,4,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,12,11,6,4,4,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have h16 : periodicRow (304*k) R 16=[5,3,13,8,8,2,4,10] :=
    width_eight_next_cap k R hk h hw 15 _ _ h15 rfl (by rfl)
  have h17 : periodicRow (304*k) R 17=[12,8,7,12,16,10,6,5] :=
    width_eight_next_cap k R hk h hw 16 _ _ h16 rfl (by rfl)
  have h18 : periodicRow (304*k) R 18=[4,17,15,5,14,1,13,10] :=
    width_eight_next_cap k R hk h hw 17 _ _ h17 rfl (by rfl)
  have h19 : periodicRow (304*k) R 19=[11,12,14,11,10,6,5,5] :=
    width_eight_next_cap k R hk h hw 18 _ _ h18 rfl (by rfl)
  have h20 : periodicRow (304*k) R 20=[3,6,10,4,1,13,10,10] :=
    width_eight_next_cap k R hk h hw 19 _ _ h19 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 20).2.2.1
  rw [h20] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 16 0) he
  have hl : (word 21++periodicRow (304*k) R 21).length=16 := by
    have hw0 := (existingFifthPorts 21).1
    have hr := existingFifthWidth k R hk h 21
    simp only [List.length_append,hw0,hr,hw]
  have ht := existingFifthAppendGet
    (word 21++periodicRow (304*k) R 21) [5] 0
  have ht' : ((word 21++periodicRow (304*k) R 21)++[5]).getD 16 0=5 := by
    simpa only [hl,Nat.add_zero] using ht
  change (2 : Nat)=
    ((word 21++periodicRow (304*k) R 21)++[5]).getD 16 0 at hh
  rw [ht'] at hh
  omega

private theorem boundary_case_05
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[1,10,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[4,1,18,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[4,5,10,10,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[9,11,1,1,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[10,1,3,2,10,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 13).2.2.1
  rw [h13] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_06
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[2,6,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[5,13,7,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[5,9,11,8,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[12,9,2,17,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[3,2,12,10,16,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[7,5,5,2,13,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,12,10,7,6,13,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have h16 : periodicRow (304*k) R 16=[5,1,15,13,6,9,3,10] :=
    width_eight_next_cap k R hk h hw 15 _ _ h15 rfl (by rfl)
  have h17 : periodicRow (304*k) R 17=[12,6,7,10,10,15,12,4] :=
    width_eight_next_cap k R hk h hw 16 _ _ h16 rfl (by rfl)
  have h18 : periodicRow (304*k) R 18=[4,13,15,1,2,12,5,9] :=
    width_eight_next_cap k R hk h hw 17 _ _ h17 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 18).2.2.1
  rw [h18] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 16 0) he
  have hl : (word 19++periodicRow (304*k) R 19).length=16 := by
    have hw0 := (existingFifthPorts 19).1
    have hr := existingFifthWidth k R hk h 19
    simp only [List.length_append,hw0,hr,hw]
  have ht := existingFifthAppendGet
    (word 19++periodicRow (304*k) R 19) [5] 0
  have ht' : ((word 19++periodicRow (304*k) R 19)++[5]).getD 16 0=5 := by
    simpa only [hl,Nat.add_zero] using ht
  change (13 : Nat)=
    ((word 19++periodicRow (304*k) R 19)++[5]).getD 16 0 at hh
  rw [ht'] at hh
  omega

private theorem boundary_case_07
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[2,7,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[5,15,9,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[5,11,5,11,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[12,2,12,2,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[3,5,5,5,11,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[7,10,10,11,3,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,8,2,3,5,3,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (15 : Nat)=16 at hh
  omega

private theorem boundary_case_08
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[2,11,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[6,3,18,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[6,9,12,10,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[14,9,5,1,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[5,4,15,6,10,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[11,9,10,14,1,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[2,2,1,6,6,1,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (5 : Nat)=16 at hh
  omega

private theorem boundary_case_09
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[3,7,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[7,15,7,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[7,13,13,8,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[16,7,7,17,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,14,14,15,16,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[16,9,10,12,13,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,7,1,4,7,13,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (15 : Nat)=16 at hh
  omega

private theorem boundary_case_10
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[3,8,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[7,17,9,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[7,15,7,11,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[16,10,16,2,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,8,8,9,11,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[15,16,17,9,3,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[6,13,15,7,13,3,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (14 : Nat)=16 at hh
  omega

private theorem boundary_case_11
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[3,12,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[8,5,18,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[8,13,14,10,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[18,7,10,1,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[9,16,8,2,10,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 13).2.2.1
  rw [h13] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_12
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[4,8,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[9,17,7,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[10,7,15,8,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 11).2.2.1
  rw [h11] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_13
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[4,9,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[10,9,9,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[1,0,9,11,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[3,1,9,2,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[3,4,10,11,11,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[7,9,1,4,4,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,16,10,5,8,4,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have h16 : periodicRow (304*k) R 16=[13,1,11,16,8,2,4,10] :=
    width_eight_next_cap k R hk h hw 15 _ _ h15 rfl (by rfl)
  have h17 : periodicRow (304*k) R 17=[11,5,3,9,15,10,6,5] :=
    width_eight_next_cap k R hk h hw 16 _ _ h16 rfl (by rfl)
  have h18 : periodicRow (304*k) R 18=[2,11,7,9,11,1,13,10] :=
    width_eight_next_cap k R hk h hw 17 _ _ h17 rfl (by rfl)
  have h19 : periodicRow (304*k) R 19=[9,4,9,17,1,3,5,5] :=
    width_eight_next_cap k R hk h hw 18 _ _ h18 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 19).2.2.1
  rw [h19] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (15 : Nat)=16 at hh
  omega

private theorem boundary_case_14
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[4,13,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[10,7,18,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[1,8,16,10,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[3,17,13,1,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[3,11,12,5,10,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[8,3,5,12,1,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[8,11,8,8,4,1,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (18 : Nat)=16 at hh
  omega

private theorem boundary_case_15
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[5,9,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[12,9,7,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[3,2,17,8,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[7,5,14,17,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,12,10,13,16,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[16,5,2,8,13,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,12,7,10,12,13,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have h16 : periodicRow (304*k) R 16=[4,16,1,6,7,9,3,10] :=
    width_eight_next_cap k R hk h hw 15 _ _ h15 rfl (by rfl)
  have h17 : periodicRow (304*k) R 17=[11,11,8,7,13,16,12,4] :=
    width_eight_next_cap k R hk h hw 16 _ _ h16 rfl (by rfl)
  have h18 : periodicRow (304*k) R 18=[3,3,17,15,7,14,5,9] :=
    width_eight_next_cap k R hk h hw 17 _ _ h17 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 18).2.2.1
  rw [h18] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 16 0) he
  have hl : (word 19++periodicRow (304*k) R 19).length=16 := by
    have hw0 := (existingFifthPorts 19).1
    have hr := existingFifthWidth k R hk h 19
    simp only [List.length_append,hw0,hr,hw]
  have ht := existingFifthAppendGet
    (word 19++periodicRow (304*k) R 19) [5] 0
  have ht' : ((word 19++periodicRow (304*k) R 19)++[5]).getD 16 0=5 := by
    simpa only [hl,Nat.add_zero] using ht
  change (13 : Nat)=
    ((word 19++periodicRow (304*k) R 19)++[5]).getD 16 0 at hh
  rw [ht'] at hh
  omega

private theorem boundary_case_16
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[5,10,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[12,1,10,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[3,4,2,2,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[7,8,4,4,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,15,12,8,12,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[16,11,5,18,4,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,9,7,14,13,13,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (15 : Nat)=16 at hh
  omega

private theorem boundary_case_17
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[5,14,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[12,9,18,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[3,3,9,10,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[7,7,9,0,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,14,16,9,9,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[16,9,14,0,0,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,7,5,5,0,0,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (15 : Nat)=16 at hh
  omega

private theorem boundary_case_18
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[6,10,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[14,1,8,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[5,6,9,9,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[11,12,18,18,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[2,5,12,18,17,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[5,11,5,18,15,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[5,7,7,14,15,15,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (11 : Nat)=16 at hh
  omega

private theorem boundary_case_19
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[6,11,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[14,3,10,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[5,8,4,2,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[11,16,8,4,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[2,9,15,12,12,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[6,9,11,6,5,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[6,16,1,8,11,14,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (14 : Nat)=16 at hh
  omega

private theorem boundary_case_20
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[6,15,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[14,11,18,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[5,7,11,10,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[11,15,3,1,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[2,8,9,4,10,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[5,16,18,9,1,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[5,12,16,8,11,1,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (12 : Nat)=16 at hh
  omega

private theorem boundary_case_21
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[7,11,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[16,3,8,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[7,10,11,9,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[16,1,3,9,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,8,4,13,8,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[15,16,9,6,18,9,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[6,13,6,16,15,8,10,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (14 : Nat)=16 at hh
  omega

private theorem boundary_case_22
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[7,12,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[16,5,10,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[7,12,6,2,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[16,4,13,4,17,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,11,8,8,12,8,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[16,2,17,17,4,18,0,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,9,10,16,12,13,9,1] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have h16 : periodicRow (304*k) R 16=[9,1,14,6,7,9,3,10] :=
    width_eight_next_cap k R hk h hw 15 _ _ h15 rfl (by rfl)
  have h17 : periodicRow (304*k) R 17=[6,11,6,11,13,16,12,4] :=
    width_eight_next_cap k R hk h hw 16 _ _ h16 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 17).2.2.1
  rw [h17] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (15 : Nat)=16 at hh
  omega

private theorem boundary_case_23
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[7,16,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[16,13,18,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[7,11,13,10,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have h12 : periodicRow (304*k) R 12=[16,3,8,1,18,0,9,10] :=
    width_eight_next_cap k R hk h hw 11 _ _ h11 rfl (by rfl)
  have h13 : periodicRow (304*k) R 13=[7,10,11,9,10,9,10,0] :=
    width_eight_next_cap k R hk h hw 12 _ _ h12 rfl (by rfl)
  have h14 : periodicRow (304*k) R 14=[16,1,4,0,2,0,1,1] :=
    width_eight_next_cap k R hk h hw 13 _ _ h13 rfl (by rfl)
  have h15 : periodicRow (304*k) R 15=[7,8,5,4,2,2,1,2] :=
    width_eight_next_cap k R hk h hw 14 _ _ h14 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 15).2.2.1
  rw [h15] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 8 0) he
  change (15 : Nat)=16 at hh
  omega

private theorem boundary_case_24
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[8,12,13,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[18,5,8,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[9,14,13,9,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 11).2.2.1
  rw [h11] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_25
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[8,13,14,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[18,7,10,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[9,16,8,2,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 11).2.2.1
  rw [h11] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_26
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[8,17,18,10,7,11,10,6]) : False := by
  have h10 : periodicRow (304*k) R 10=[18,15,18,1,16,3,1,13] :=
    width_eight_next_cap k R hk h hw 9 _ _ h9 rfl (by rfl)
  have h11 : periodicRow (304*k) R 11=[9,15,15,10,8,10,4,5] :=
    width_eight_next_cap k R hk h hw 10 _ _ h10 rfl (by rfl)
  have he := (existingFifthEdge k R hk h 11).2.2.1
  rw [h11] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_27
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[9,13,13,10,7,11,10,6]) : False := by
  have he := (existingFifthEdge k R hk h 9).2.2.1
  rw [h9] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_28
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[9,14,14,10,7,11,10,6]) : False := by
  have he := (existingFifthEdge k R hk h 9).2.2.1
  rw [h9] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_29
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[10,3,13,10,7,11,10,6]) : False := by
  have he := (existingFifthEdge k R hk h 9).2.2.1
  rw [h9] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_30
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[10,4,14,10,7,11,10,6]) : False := by
  have he := (existingFifthEdge k R hk h 9).2.2.1
  rw [h9] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_31
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[10,8,18,10,7,11,10,6]) : False := by
  have he := (existingFifthEdge k R hk h 9).2.2.1
  rw [h9] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem boundary_case_32
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (h9 : periodicRow (304*k) R 9=[9,18,18,10,7,11,10,6]) : False := by
  have he := (existingFifthEdge k R hk h 9).2.2.1
  rw [h9] at he
  have hh := congrArg (fun Q : List Nat => Q.getD 7 0) he
  change (1 : Nat)=0 at hh
  omega

private theorem possible_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8) (C : List Nat)
    (hm : C∈possibleNine) (h9 : periodicRow (304*k) R 9=C) : False := by
  simp [possibleNine] at hm
  rcases hm with hc0 | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7 | hc8 | hc9 | hc10 | hc11 | hc12 | hc13 | hc14 | hc15 | hc16 | hc17 | hc18 | hc19 | hc20 | hc21 | hc22 | hc23 | hc24 | hc25 | hc26 | hc27 | hc28 | hc29 | hc30 | hc31 | hc32
  · rw [hc0] at h9
    exact boundary_case_00 k R hk h hw h9
  · rw [hc1] at h9
    exact boundary_case_01 k R hk h hw h9
  · rw [hc2] at h9
    exact boundary_case_02 k R hk h hw h9
  · rw [hc3] at h9
    exact boundary_case_03 k R hk h hw h9
  · rw [hc4] at h9
    exact boundary_case_04 k R hk h hw h9
  · rw [hc5] at h9
    exact boundary_case_05 k R hk h hw h9
  · rw [hc6] at h9
    exact boundary_case_06 k R hk h hw h9
  · rw [hc7] at h9
    exact boundary_case_07 k R hk h hw h9
  · rw [hc8] at h9
    exact boundary_case_08 k R hk h hw h9
  · rw [hc9] at h9
    exact boundary_case_09 k R hk h hw h9
  · rw [hc10] at h9
    exact boundary_case_10 k R hk h hw h9
  · rw [hc11] at h9
    exact boundary_case_11 k R hk h hw h9
  · rw [hc12] at h9
    exact boundary_case_12 k R hk h hw h9
  · rw [hc13] at h9
    exact boundary_case_13 k R hk h hw h9
  · rw [hc14] at h9
    exact boundary_case_14 k R hk h hw h9
  · rw [hc15] at h9
    exact boundary_case_15 k R hk h hw h9
  · rw [hc16] at h9
    exact boundary_case_16 k R hk h hw h9
  · rw [hc17] at h9
    exact boundary_case_17 k R hk h hw h9
  · rw [hc18] at h9
    exact boundary_case_18 k R hk h hw h9
  · rw [hc19] at h9
    exact boundary_case_19 k R hk h hw h9
  · rw [hc20] at h9
    exact boundary_case_20 k R hk h hw h9
  · rw [hc21] at h9
    exact boundary_case_21 k R hk h hw h9
  · rw [hc22] at h9
    exact boundary_case_22 k R hk h hw h9
  · rw [hc23] at h9
    exact boundary_case_23 k R hk h hw h9
  · rw [hc24] at h9
    exact boundary_case_24 k R hk h hw h9
  · rw [hc25] at h9
    exact boundary_case_25 k R hk h hw h9
  · rw [hc26] at h9
    exact boundary_case_26 k R hk h hw h9
  · rw [hc27] at h9
    exact boundary_case_27 k R hk h hw h9
  · rw [hc28] at h9
    exact boundary_case_28 k R hk h hw h9
  · rw [hc29] at h9
    exact boundary_case_29 k R hk h hw h9
  · rw [hc30] at h9
    exact boundary_case_30 k R hk h hw h9
  · rw [hc31] at h9
    exact boundary_case_31 k R hk h hw h9
  · rw [hc32] at h9
    exact boundary_case_32 k R hk h hw h9

/-- Conditional width8 exclusion. Every finite cap is a necessary
projection of the SAME complete return, not an Accept witness. -/
theorem no_returning_exceptional_fifth_ten_width_eight
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : (R 0).length=8)
    (hz : capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) : False := by
  have ex := returning_phase_eight_exceptional_fifth_ten_predecessor
    k R hk h (by omega) hz ha hb hc
  have q8 : capCell k R 8 6=18 := ex.1
  have last8 : capCell k R 8 1=10 :=
    (returning_phase_eight_suffix_alternatives k R hk h (by omega)).1
  have old := returning_exceptional_ten_seventh_predecessor
    k R hk h (by omega) hz ha hb hc
  have hp : capCell k R 8 7=4 ∨ capCell k R 8 7=5 ∨
      capCell k R 8 7=13 ∨ capCell k R 8 7=14 ∨ capCell k R 8 7=18 := by
    rcases old with ⟨he,hn,hs,ht,hd,hcases⟩
    omega
  have rmap : cell (fullRow k R 8) 8=capCell k R 8 8 := by
    have hh := existingFifthAppendGet (word 8) (periodicRow (304*k) R 8) 0
    simpa only [cell,fullRow,capCell,hw,Nat.sub_self,Nat.add_zero] using hh
  have hr : capCell k R 8 8≤18 := by
    rw [←rmap]
    exact existingFifthCellBound (fullRow k R 8)
      (existingFifthEdge k R hk h 8).1 8
  have shape : periodicRow (304*k) R 8=
      [capCell k R 8 8,capCell k R 8 7,18,10,capCell k R 8 4,
        capCell k R 8 3,capCell k R 8 2,10] := by
    have hh := eight_expansion (periodicRow (304*k) R 8)
      ((existingFifthWidth k R hk h 8).trans hw)
    have hq : (periodicRow (304*k) R 8).getD 2 0=18 := by
      simpa only [capCell,hw] using q8
    have hz' : (periodicRow (304*k) R 8).getD 3 0=10 := by
      simpa only [capCell,hw] using hz
    have hl : (periodicRow (304*k) R 8).getD 7 0=10 := by
      simpa only [capCell,hw] using last8
    simpa only [capCell,hw,hq,hz',hl] using hh
  obtain ⟨ip,hip⟩ : ∃ i : Fin 5, capCell k R 8 7=pChoice i := by
    rcases hp with hp | hp | hp | hp | hp
    · exact ⟨⟨0,by decide⟩,hp⟩
    · exact ⟨⟨1,by decide⟩,hp⟩
    · exact ⟨⟨2,by decide⟩,hp⟩
    · exact ⟨⟨3,by decide⟩,hp⟩
    · exact ⟨⟨4,by decide⟩,hp⟩
  obtain ⟨ia,hia⟩ : ∃ i : Fin 2, capCell k R 8 4=binaryChoice 6 15 i := by
    rcases ha with ha | ha
    · exact ⟨⟨0,by decide⟩,ha⟩
    · exact ⟨⟨1,by decide⟩,ha⟩
  obtain ⟨ib,hib⟩ : ∃ i : Fin 2, capCell k R 8 3=binaryChoice 5 14 i := by
    rcases hb with hb | hb
    · exact ⟨⟨0,by decide⟩,hb⟩
    · exact ⟨⟨1,by decide⟩,hb⟩
  obtain ⟨ic,hic⟩ : ∃ i : Fin 2, capCell k R 8 2=binaryChoice 5 14 i := by
    rcases hc with hc | hc
    · exact ⟨⟨0,by decide⟩,hc⟩
    · exact ⟨⟨1,by decide⟩,hc⟩
  rw [hip,hia,hib,hic] at shape
  let ir : Fin 19 := ⟨capCell k R 8 8,by omega⟩
  have h9 : periodicRow (304*k) R 9=phaseNineProjection ir.val (pChoice ip) := by
    apply width_eight_next_cap k R hk h hw 8 _ _ shape
    · rfl
    · exact width_eight_first_window_table ir ip ia ib ic
  exact possible_nine_impossible k R hk h hw _ (projection_cover ir ip) h9

#print axioms no_returning_exceptional_fifth_ten_width_eight
end NeutralNineCap.EightBulkPhaseEightWidthEightBoundary
