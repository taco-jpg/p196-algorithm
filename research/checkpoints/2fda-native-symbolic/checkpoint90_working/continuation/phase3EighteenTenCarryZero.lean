import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! The original phase5 reset fixes the genuine carry immediately
before an extra18 in the phase3 ten-one-one row. -/
namespace NeutralNineCap.EightBulkPhaseThreeEighteenTenCarryZero
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem image3 (c : Nat) (hc : c≤1) :
    oddTail [18,10,1,1,9,14,10,5,2,5,5] c 2=
      [17+c,1,3,3,9,9,1,11,4,10,10,4] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image4 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [17+c,1,3,3,9,9,1,11,4,10,10] d 0 4=
      [9+c,4,6,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem reset_select (c d : Nat) (h : (9+c+d)/10=0) :
    c=0 ∧ d=0 := by omega

theorem phase3_eighteen_ten_carry_zero
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (N Q5 : List Nat)
    (hrow3 : X 3=N++[18,10,1,1,9,14,10,5,2,5,5])
    (hrow5 : X 5=Q5++[4,6,12,18,10,3,6,5,2])
    (hzero5 : exitCarry Q5 (C 5)=0) :
    exitCarry N (C 3)=0 ∧
      ∃ P5 : List Nat, Q5=P5++[9] ∧ exitCarry P5 (C 5)=0 := by
  let c3 := exitCarry N (C 3)
  have hc3 : c3≤1 := prefix_bound X C J hW 3 (by decide)
    N [18,10,1,1,9,14,10,5,2,5,5] hrow3
  obtain ⟨P4,hs3⟩ := odd_window_split N [18,10,1,1,9,14,10,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[17+c3,1,3,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hs3.symm.trans hw
    rw [image3 c3 hc3] at hh
    have he : (P4++[17+c3,1,3,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [17+c3,1,3,3,9,9,1,11,4,10,10] h4
  obtain ⟨P5,hs4⟩ := even_window_split P4 [1,3,3,9,9,1,11,4,10,10] (17+c3)
    (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[9+c3,4,6,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [h4] at hw
    have hh := hs4.symm.trans hw
    rw [image4 c3 c4 hc3 hc4] at hh
    have he : (P5++[9+c3,4,6,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hQ5 : Q5=P5++[9+c3] := by
    have hh : Q5++[4,6,12,18,10,3,6,5,2]=
        (P5++[9+c3])++[4,6,12,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans h5
    exact List.append_cancel_right hh
  have hsmall : (9+c3+exitCarry P5 (C 5))/10=0 := by
    have hh := hzero5
    rw [hQ5,exit_append] at hh
    exact hh
  have hz := reset_select c3 (exitCarry P5 (C 5)) hsmall
  exact ⟨hz.1,P5,by simpa only [hz.1,Nat.add_zero] using hQ5,hz.2⟩

#print axioms phase3_eighteen_ten_carry_zero
end NeutralNineCap.EightBulkPhaseThreeEighteenTenCarryZero
