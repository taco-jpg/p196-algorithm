import P196.NeutralNineCap.EightBulkTwoNinesClosing
import P196.NeutralNineCap.EightBulkTwoNinesFirstCarry

/-! The same returned family supplies the last two physical rows and its
first successor. Their actual prefix maps retain the closing crop.
The prefix before the final even edge and the root prefix have equal
length: this extraction by itself is not a strict length descent. -/
namespace NeutralNineCap.EightBulkTwoNinesPrefixBoundary
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem closing_prefix_raw (U : List Nat) (hU : exitCarry U 0=1) :
    window (U++[9,13,4,4,12,12,0]) 0 0
      [2+exitCarry (U++[9,13,4,4,12,12,0]) 0] [] [2]=
      NeutralRunInverse.aligned U 0 1++[0,7,9,9,5,5,1,4] := by
  have hr : exitCarry [9,13,4,4,12,12,0].reverse 0=1 := by rfl
  have hs : NeutralRunInverse.aligned [9,13,4,4,12,12,0] 1 0=
      [0,7,9,9,5,5,1] := by rfl
  have he : exitCarry [9,13,4,4,12,12,0] 1=0 := by rfl
  rw [odd_window,aligned_append,exit_append,hU,hr,hs,he]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd,
    List.append_assoc,List.cons_append,List.nil_append]

/-- Every row belongs to the original cyclic family. The actual middle
prefix has exit1, the actual first-successor prefix has exit0, and the
closing crop remains the literal leading9. -/
theorem returning_zero_seven_prefix_boundary
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[0,7,9,9,5,5,1,4]) :
    ∃ Q U P1 a,
      word (304*k-2)++R (304*k-2)=Q++[a,3,9,14,9,2,9,10] ∧
      word (304*k-1)++R (304*k-1)=U++[9,13,4,4,12,12,0] ∧
      word 1++R 1=P1++[7,16,18,14,10,6,5] ∧
      (a=6 ∨ a=15) ∧ exitCarry U 0=1 ∧ exitCarry P1 0=0 ∧
      window Q 1 (a/10) [(a+exitCarry Q 1)%10] [highA 302] []=U ∧
      NeutralRunInverse.aligned U 0 1=[9]++P0 ∧
      U.length=P0.length+1 ∧ Q.length=P0.length ∧ P1.length=P0.length+1 := by
  have hs : word 0++R 0=(P0++[0,7])++[9,9,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q,U,a,hX,hY,ha,hU,hQU⟩ :=
    EightBulkTwoNinesClosing.returning_full_two_nines_closing_profile
      k R hk h (P0++[0,7]) hs
  obtain ⟨P1,_P3,h1,hc1,_h3,_hc3⟩ :=
    EightBulkTwoNinesFirstCarry.returning_full_zero_seven_first_carry
      k R hk h P0 hroot
  obtain ⟨_hXb,_hYb,_hZb,_he,ho⟩ := existingClosingActualWindows k R hk h
  have halign : NeutralRunInverse.aligned U 0 1=[9]++P0 := by
    have hw := ho
    rw [hY,closing_prefix_raw U hU,hroot] at hw
    have hh : (NeutralRunInverse.aligned U 0 1)++[0,7,9,9,5,5,1,4]=
        ([9]++P0)++[0,7,9,9,5,5,1,4] := by
      simpa only [List.append_assoc] using hw
    exact List.append_cancel_right hh
  have hlenU : U.length=P0.length+1 := by
    have hl := congrArg List.length halign
    simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm] using hl
  have hlenQ : Q.length=P0.length := by
    have hl := congrArg List.length hQU
    have hq : Q.length+1=U.length := by
      simpa [window,digits_length,Nat.add_comm] using hl
    omega
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hsame : (word 0++R 0).length=(word 1++R 1).length := by
    have hl := congrArg List.length hW.window0
    have hboth : 1+(word 0++R 0).length=1+(word 1++R 1).length := by
      simpa [X,window,digits_length,Nat.add_comm,Nat.add_assoc] using hl
    exact Nat.add_left_cancel hboth
  have hlen1 : P1.length=P0.length+1 := by
    rw [hroot,h1] at hsame
    simp only [List.length_append,List.length_cons,List.length_nil] at hsame
    omega
  exact ⟨Q,U,P1,a,hX,hY,h1,ha,hU,hc1,hQU,halign,hlenU,hlenQ,hlen1⟩

/-- The fixed zero-seven entry is extracted from the same full root.
No auxiliary returned family or temporal reset is introduced. -/
theorem returning_full_two_nines_prefix_boundary
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,9,5,5,1,4]) :
    ∃ P0 Q U P1 a,
      P=P0++[0,7] ∧
      word (304*k-2)++R (304*k-2)=Q++[a,3,9,14,9,2,9,10] ∧
      word (304*k-1)++R (304*k-1)=U++[9,13,4,4,12,12,0] ∧
      word 1++R 1=P1++[7,16,18,14,10,6,5] ∧
      (a=6 ∨ a=15) ∧ exitCarry U 0=1 ∧ exitCarry P1 0=0 ∧
      window Q 1 (a/10) [(a+exitCarry Q 1)%10] [highA 302] []=U ∧
      NeutralRunInverse.aligned U 0 1=[9]++P0 ∧
      U.length=P0.length+1 ∧ Q.length=P0.length ∧ P1.length=P0.length+1 := by
  obtain ⟨P0,hP⟩ :=
    EightBulkTwoNinesEntry.returning_full_two_nines_preceded_by_zero_seven
      k R hk h P hroot
  have h0 : word 0++R 0=P0++[0,7,9,9,5,5,1,4] := by
    simpa only [hP,List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q,U,P1,a,hb⟩ := returning_zero_seven_prefix_boundary k R hk h P0 h0
  exact ⟨P0,Q,U,P1,a,hP,hb⟩

#print axioms returning_zero_seven_prefix_boundary
#print axioms returning_full_two_nines_prefix_boundary
end NeutralNineCap.EightBulkTwoNinesPrefixBoundary
