import P196.NeutralNineCap.EightBulkCorridorPredecessors

/-! An arbitrary-prefix obstruction for the zero-fourteen ten-branch suffix.
Three complete actual opening windows force phase3 predecessor10, contrary
to the established actual later-crop predecessor bound. No returned family
is changed, and no transition census or finite suffix table is regenerated. -/
namespace NeutralNineCap.EightBulkZeroFourteenTenTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem first_tail (c : Nat) (hc : c≤1) :
    evenTail [0,14,9,0,1,10,4] c 1 0=[5,4,10,1,2,5,5] := by
  have he : c=0 ∨ c=1 := by omega
  rcases he with rfl|rfl <;> rfl

private theorem second_tail (c : Nat) (hc : c≤1) :
    oddTail [5,4,10,1,2,5] c 5=[10+c,9,0,3,4,10,10] := by
  have he : c=0 ∨ c=1 := by omega
  rcases he with rfl|rfl <;> rfl

private theorem third_tail (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [10+c,9,0,3,4,10] d 1 0=[c,10,3,7,5,2] := by
  have he : c=0 ∨ c=1 := by omega
  have hf : d=0 ∨ d=1 := by omega
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> rfl

/-- Every prefix is retained; the predecessor bound uses the same returned
stream and its later actual crop, rather than an independent carry choice. -/
theorem returning_full_not_zero_fourteen_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) : word 0++R 0≠P++[0,14,9,0,1,10,4] := by
  intro hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[0,14,9,0,1,10,4] at hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro a ha
    apply hW.source_bounded 0 (by decide) a
    rw [hroot]
    exact List.mem_append_left [0,14,9,0,1,10,4] ha)
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [14,9,0,1,10,4] 0 (C 0) 1 0 9
  have h1 : X 1=P1++[5,4,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [0,14,9,0,1,10,4] c0 1 0=X 1++[5] at he
    rw [first_tail c0 hc0] at he
    have hh : (P1++[5,4,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [h1]
    exact List.mem_append_left [5,4,10,1,2,5] ha)
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [5,4,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[10+c1,9,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [5,4,10,1,2,5] c1 5=X 2++[10] at he
    rw [second_tail c1 hc1] at he
    have hh : (P2++[10+c1,9,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [10+c1,9,0,3,4,10] ha)
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [9,0,3,4,10] (10+c1) (C 2) 1 0 9
  have h3 : X 3=P3++[c1,10,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [10+c1,9,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [third_tail c1 c2 hc1 hc2] at he
    have hh : (P3++[c1,10,3,7,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs : word 3++R 3=(P3++[c1])++[10,3,7,5] := by
    simpa only [List.append_assoc,List.singleton_append] using h3
  have hb := (EightBulkCorridorPredecessors.phase_three_predecessor
    k R hk h (P3++[c1]) 10 hs).1
  omega

/-- The free-cap statement retains the known full collar in its prefix. -/
theorem returning_cap_not_zero_fourteen_ten_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) : R 0≠P++[0,14,9,0,1,10,4] := by
  intro hroot
  apply returning_full_not_zero_fourteen_ten_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_full_not_zero_fourteen_ten_tail
#print axioms returning_cap_not_zero_fourteen_ten_tail
end NeutralNineCap.EightBulkZeroFourteenTenTail
