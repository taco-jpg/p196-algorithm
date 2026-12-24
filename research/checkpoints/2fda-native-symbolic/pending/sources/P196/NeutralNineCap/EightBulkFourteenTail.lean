import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourteenPredecessors
import P196.NeutralNineCap.EightBulkCorridorAdvance

/-! Exclude the actual phase1 suffix [14,4,10,1,2,5], then the root
suffix [14,9,0,1,1,4]. Every displayed carry belongs to its actual
source prefix. No finite table or modified returned family is introduced. -/
namespace NeutralNineCap.EightBulkFourteenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkCorridorPredecessors
open NeutralNineCap.EightBulkFourteenPredecessors

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFourteenTailOddOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenPredecessors
    `NeutralNineCap.EightBulkFourteenPredecessors.odd_one))
macro "existingFourteenTailEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenPredecessors
    `NeutralNineCap.EightBulkFourteenPredecessors.even_ten))
macro "existingFourteenTailActualEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.actual_edge))

private theorem even_four (c : Nat) (hc : c≤1) :
    evenTail [9,3,6,14,10] c 0 4=[12+c,9,11,6,5] := by
  have hq : (9+c)/10=c := by omega
  have hm : (3+c)%10=3+c := Nat.mod_eq_of_lt (by omega)
  have hz : (3+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : (3+c)+9=12+c := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hz,hs]

private theorem odd_five (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [12+c,9,11,6] d 5=[5+2*c+d,0,3,13,10] := by
  have hq : (12+c+d)/10=1 := by omega
  have hm : (12+c+d)%10=2+c+d := by omega
  have hm' : (12+c+1)%10=3+c := by omega
  have hs : (2+c+d)+(3+c)=5+2*c+d := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm',hs]

private theorem even_six (n c : Nat) (hn : n≤8) (hc : c≤1) :
    evenTail [n,0,3,13] c 1 0=[n,3,7,5] := by
  have hq : (n+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : n%10=n := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm]

/-- This obstruction starts at the actual phase1 row, so it does not
assume any replacement of the returned family or a special root prefix. -/
theorem returning_phase_one_not_fourteen_four_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (V1 : List Nat) :
    word 1++R 1≠V1++[14,4,10,1,2,5] := by
  intro h1
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 1=V1++[14,4,10,1,2,5] at h1
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [14,4,10,1,2,5] hx)
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [14,4,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[8+c1,10,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [14,4,10,1,2,5] c1 5=X 2++[10] at he
    have hq : (14+c1)/10=1 := by omega
    have hm : (14+c1)%10=4+c1 := by omega
    have hs : (4+c1)+4=8+c1 := by omega
    have hf : oddTail [14,4,10,1,2,5] c1 5=
        [8+c1,10,0,3,4,10,10] := by
      have hh := existingFourteenTailOddOne 14 c1 (by omega)
      simpa only [hq,hm,Nat.reduceMod,Nat.reduceAdd,hs] using hh
    rw [hf] at he
    have hh : (V2++[8+c1,10,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [8+c1,10,0,3,4,10] hx)
  let L := (8+c1+c2)/10+(8+c1+1)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [10,0,3,4,10] (8+c1) (C 2) 1 0 9
  have h3 : X 3=V3++[L,1,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [8+c1,10,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingFourteenTailEvenTwo (8+c1) c2 (by omega) hc2] at he
    have hh : (V3++[L,1,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry V3 (C 3)
  have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [L,1,3,7,5] hx)
  have hsource3 : word 3++R 3=(V3++[L])++[1,3,7,5] := by
    simpa only [List.append_assoc,List.singleton_append] using h3
  have hp3 := phase_three_predecessor k R hk h (V3++[L]) 1 hsource3
  have hcarry : (L+c3)/10=1 := by
    have hh := hp3.2.2.2 rfl
    simpa only [exit_append,exitCarry,c3] using hh
  have hc10 : c1=0 := by
    by_cases hh : c1=0
    · exact hh
    · have hc11 : c1=1 := by omega
      have hd : (8+c1+c2)/10≤1 := by omega
      have hm : (8+c1+1)%10=0 := by omega
      dsimp only [L] at hcarry
      omega
  have hL : L=9 := by
    have hd : (8+c1+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hd' : (8+c2)/10=0 := by
      simpa only [hc10,Nat.add_zero] using hd
    simp only [L,hc10,Nat.add_zero,hd',Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
  have hc31 : c3=1 := by rw [hL] at hcarry; omega
  have h3' : X 3=V3++[9,1,3,7,5] := by simpa only [hL] using h3
  have hw3 := hW.window3
  rw [h3'] at hw3
  obtain ⟨V4,hV4⟩ := odd_window_split V3 [9,1,3,7,5] (C 3) 2
  have h4 : X 4=V4++[9,3,6,14,10] := by
    have he := hV4.symm.trans hw3
    change V4++oddTail [9,1,3,7,5] c3 2=X 4++[4] at he
    have hf : oddTail [9,1,3,7,5] c3 2=[9,3,6,14,10,4] := by
      rw [hc31] <;> rfl
    rw [hf] at he
    have hh : (V4++[9,3,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry V4 (C 4)
  have hc4 : c4≤1 := exit_bound V4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro x hx
    apply hW.source_bounded 4 (by decide) x
    rw [h4]
    exact List.mem_append_left [9,3,6,14,10] hx)
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨V5,hV5⟩ := even_window_split V4 [3,6,14,10] 9 (C 4) 0 4 9
  have h5 : X 5=V5++[12+c4,9,11,6] := by
    have he := hV5.symm.trans hw4
    change V5++evenTail [9,3,6,14,10] c4 0 4=X 5++[5] at he
    rw [even_four c4 hc4] at he
    have hh : (V5++[12+c4,9,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry V5 (C 5)
  have hc5 : c5≤1 := exit_bound V5 (C 5) (hW.low_binary 5 (by decide)) (by
    intro x hx
    apply hW.source_bounded 5 (by decide) x
    rw [h5]
    exact List.mem_append_left [12+c4,9,11,6] hx)
  let n := 5+2*c4+c5
  have hn : n≤8 := by dsimp only [n]; omega
  have hw5 := hW.window5
  rw [h5] at hw5
  obtain ⟨V6,hV6⟩ := odd_window_split V5 [12+c4,9,11,6] (C 5) 5
  have h6 : X 6=V6++[n,0,3,13] := by
    have he := hV6.symm.trans hw5
    change V6++oddTail [12+c4,9,11,6] c5 5=X 6++[10] at he
    rw [odd_five c4 c5 hc4 hc5] at he
    have hh : (V6++[n,0,3,13])++[10]=X 6++[10] := by
      simpa only [n,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry V6 (C 6)
  have hc6 : c6≤1 := exit_bound V6 (C 6) (hW.low_binary 6 (by decide)) (by
    intro x hx
    apply hW.source_bounded 6 (by decide) x
    rw [h6]
    exact List.mem_append_left [n,0,3,13] hx)
  have hw6 := hW.window6
  rw [h6] at hw6
  obtain ⟨V7,hV7⟩ := even_window_split V6 [0,3,13] n (C 6) 1 0 9
  have h7 : X 7=V7++[n,3,7] := by
    have he := hV7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change V7++evenTail [n,0,3,13] c6 1 0=X 7++[5] at he
    rw [even_six n c6 hn hc6] at he
    have hh : (V7++[n,3,7])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have e7 := existingFourteenTailActualEdge k R hk h 7 (by decide)
  have e8 := existingFourteenTailActualEdge k R hk h 8 (by decide)
  have e9 := existingFourteenTailActualEdge k R hk h 9 (by decide)
  have e10 := existingFourteenTailActualEdge k R hk h 10 (by decide)
  have e11 := existingFourteenTailActualEdge k R hk h 11 (by decide)
  have e12 := existingFourteenTailActualEdge k R hk h 12 (by decide)
  have hroot7 : wordAt 0 7++R 7=(V7++[n,3])++[7] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7
  have hf := EightBulkCorridorAdvance.first_crop_seven_extension 0
    (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
    (V7++[n,3]) hroot7 e7 e8 e9 e10 e11 e12
  obtain ⟨W,a,_,_,_,hWa,haopts,_,_,_,_⟩ := hf
  have hsuffix : W++[a,7]=V7++[n,3,7] := hWa.symm.trans h7
  have hreversed := congrArg List.reverse hsuffix
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append] at hreversed
  have ha3 : a=3 := (List.cons.inj (List.cons.inj hreversed).2).1
  rcases haopts with ⟨ha2,_⟩|⟨ha7,_⟩ <;> omega

/-- The physical bulk supplies the predecessor to the root suffix.
Its forced value18 sends the actual first edge into the excluded phase1 row. -/
theorem returning_full_not_fourteen_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) : word 0++R 0≠P++[14,9,0,1,1,4] := by
  intro hroot
  have hbulk : (word 0).length=8 := rfl
  have hn : P≠[] := by
    intro hp
    have hl := congrArg List.length hroot
    simp only [List.length_append,hbulk,hp,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨U,a,hP⟩
  · exact hn hz
  · rw [List.concat_eq_append] at hP
    have he : word 0++R 0=U++[a,14,9,0,1,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have ha := returning_full_fourteen_predecessor k R hk h U a he
    rw [ha] at he
    let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    change X 0=U++[18,14,9,0,1,1,4] at he
    let c0 := exitCarry U (C 0)
    have hc0 : c0≤1 := exit_bound U (C 0) (hW.low_binary 0 (by decide)) (by
      intro x hx
      apply hW.source_bounded 0 (by decide) x
      rw [he]
      exact List.mem_append_left [18,14,9,0,1,1,4] hx)
    have hw0 := hW.window0
    rw [he] at hw0
    obtain ⟨V1,hV1⟩ := even_window_split U [14,9,0,1,1,4] 18 (C 0) 1 0 9
    have h1 : X 1=V1++[14,4,10,1,2,5] := by
      have hh := hV1.symm.trans (by simpa only [Nat.zero_add] using hw0)
      change V1++evenTail [18,14,9,0,1,1,4] c0 1 0=X 1++[5] at hh
      have hd : (18+c0)/10=1 := by omega
      have hf : evenTail [18,14,9,0,1,1,4] c0 1 0=
          [14,4,10,1,2,5,5] := by
        have hf' := existingFourteenFirstPair 18 4 c0 (by decide) (by decide) hc0
        simpa only [hd,Nat.reduceAdd,Nat.reduceMod] using hf'
      rw [hf] at hh
      have hh' : (V1++[14,4,10,1,2,5])++[5]=X 1++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right hh').symm
    exact returning_phase_one_not_fourteen_four_tail k R hk h V1 h1

/-- The free-cap form retains the complete physical bulk in its prefix. -/
theorem returning_cap_not_fourteen_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) : R 0≠P++[14,9,0,1,1,4] := by
  intro hroot
  apply returning_full_not_fourteen_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_phase_one_not_fourteen_four_tail
#print axioms returning_full_not_fourteen_tail
#print axioms returning_cap_not_fourteen_tail
end NeutralNineCap.EightBulkFourteenTail
