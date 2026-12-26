import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! An actual seventeen/eighteen extension in phase3 forces the
same phase7 prefix to have carry one. The phase5 reset is retained. -/
namespace NeutralNineCap.EightBulkPhaseThreeSeventeenEighteenCarryOne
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

private theorem image3 (j c : Nat) (hj : j≤1) (hc : c≤1) :
    oddTail [17+j,10,1,1,9,14,10,5,2,5,5] c 2=
      [15+2*j+c,1,3,3,9,9,1,11,4,10,10,4] := by
  rcases bit j hj with rfl|rfl <;> rcases bit c hc with rfl|rfl <;> rfl

private theorem image4 (j c d : Nat) (hj : j≤1) (hc : c≤1) (hd : d≤1) :
    evenTail [15+2*j+c,1,3,3,9,9,1,11,4,10,10] d 0 4=
      [7+2*j+c,4,6,12,18,10,3,6,5,2,5] := by
  rcases bit j hj with rfl|rfl <;> rcases bit c hc with rfl|rfl <;>
    rcases bit d hd with rfl|rfl <;> rfl

private theorem reset_ranges (j c e : Nat)
    (hzero : (7+2*j+c+e)/10=0) :
    7≤7+2*j+c ∧ 7+2*j+c≤9 ∧
      14≤2*(7+2*j+c)+e ∧ 2*(7+2*j+c)+e≤18 := by omega

private theorem image5 (a c : Nat) (ha7 : 7≤a) (ha9 : a≤9) (hc : c≤1)
    (hzero : (a+c)/10=0) :
    oddTail [a,4,6,12,18,10,3,6,5,2] c 5=
      [2*a+c,8,13,5,18,1,7,12,10,4,10] := by
  have ha : a=7 ∨ a=8 ∨ a=9 := by omega
  rcases ha with rfl|rfl|rfl
  · rcases bit c hc with rfl|rfl <;> rfl
  · rcases bit c hc with rfl|rfl <;> rfl
  · have hc0 : c=0 := by omega
    rw [hc0]
    rfl

private theorem image6 (a c : Nat) (ha14 : 14≤a) (ha18 : a≤18) (hc : c≤1) :
    evenTail [a,8,13,5,18,1,7,12,10,4] c 1 0=
      [a-1,12,9,14,10,8,10,4,5,5] := by
  have ha : a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases bit c hc with rfl|rfl <;> rfl

private theorem last_range (a : Nat) (hlo : 14≤a) (hhi : a≤18) :
    13≤a-1 ∧ a-1≤17 := by omega

private theorem large_exit (a c : Nat) (hlo : 13≤a) (hhi : a≤17) (hc : c≤1) :
    (a+c)/10=1 := by omega

theorem phase3_seventeen_eighteen_carry_one
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (N Q5 P7 : List Nat) (j l7 : Nat) (hj : j≤1) (hl7 : l7≤1)
    (hb7 : bounded (X 7))
    (hrow3 : X 3=N++[17+j,10,1,1,9,14,10,5,2,5,5])
    (hrow5 : X 5=Q5++[4,6,12,18,10,3,6,5,2])
    (hzero5 : exitCarry Q5 (C 5)=0)
    (hrow7 : X 7=P7++[12,9,14,10,8,10,4,5]) :
    ∃ U7 : List Nat, ∃ a : Nat,
      P7=U7++[a] ∧ 13≤a ∧ a≤17 ∧ exitCarry P7 l7=1 := by
  let c3 := exitCarry N (C 3)
  have hc3 : c3≤1 := prefix_bound X C J hW 3 (by decide)
    N [17+j,10,1,1,9,14,10,5,2,5,5] hrow3
  obtain ⟨P4,hs3⟩ := odd_window_split N [17+j,10,1,1,9,14,10,5,2,5,5] (C 3) 2
  have h4 : X 4=P4++[15+2*j+c3,1,3,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hs3.symm.trans hw
    rw [image3 j c3 hj hc3] at hh
    have he : (P4++[15+2*j+c3,1,3,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [15+2*j+c3,1,3,3,9,9,1,11,4,10,10] h4
  obtain ⟨U5,hs4⟩ := even_window_split P4 [1,3,3,9,9,1,11,4,10,10] (15+2*j+c3)
    (C 4) 0 4 (J 4)
  let a5 := 7+2*j+c3
  have h5 : X 5=U5++[a5,4,6,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [h4] at hw
    have hh := hs4.symm.trans hw
    rw [image4 j c3 c4 hj hc3 hc4] at hh
    have he : (U5++[a5,4,6,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [a5,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hQ5 : Q5=U5++[a5] := by
    have hh : Q5++[4,6,12,18,10,3,6,5,2]=
        (U5++[a5])++[4,6,12,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans h5
    exact List.append_cancel_right hh
  let c5 := exitCarry U5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    U5 [a5,4,6,12,18,10,3,6,5,2] h5
  have hz : (a5+c5)/10=0 := by
    simpa only [hQ5,exit_append,exitCarry,c5] using hzero5
  have hr := reset_ranges j c3 c5 hz
  obtain ⟨P6,hs5⟩ := odd_window_split U5 [a5,4,6,12,18,10,3,6,5,2] (C 5) 5
  let a6 := 2*a5+c5
  have h6 : X 6=P6++[a6,8,13,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [h5] at hw
    have hh := hs5.symm.trans hw
    rw [image5 a5 c5 hr.1 hr.2.1 hc5 hz] at hh
    have he : (P6++[a6,8,13,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [a6,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide)
    P6 [a6,8,13,5,18,1,7,12,10,4] h6
  obtain ⟨U7,hs6⟩ := even_window_split P6 [8,13,5,18,1,7,12,10,4] a6
    (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hs6
  have h7 : X 7=U7++[a6-1,12,9,14,10,8,10,4,5] := by
    have hw := hW.window6
    rw [h6] at hw
    have hh := hs6.symm.trans hw
    rw [image6 a6 c6 hr.2.2.1 hr.2.2.2 hc6] at hh
    have he : (U7++[a6-1,12,9,14,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hP7 : P7=U7++[a6-1] := by
    have hh : P7++[12,9,14,10,8,10,4,5]=(U7++[a6-1])++[12,9,14,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow7.symm.trans h7
    exact List.append_cancel_right hh
  have hlast := last_range a6 hr.2.2.1 hr.2.2.2
  have hc7 : exitCarry U7 l7≤1 := exit_bound U7 l7 hl7 (fun a ha => hb7 a (by
    rw [h7]
    exact List.mem_append_left _ ha))
  have hP7one : exitCarry P7 l7=1 := by
    simpa only [hP7,exit_append,exitCarry] using
      large_exit (a6-1) (exitCarry U7 l7) hlast.1 hlast.2 hc7
  exact ⟨U7,a6-1,hP7,hlast.1,hlast.2,hP7one⟩

#print axioms phase3_seventeen_eighteen_carry_one
end NeutralNineCap.EightBulkPhaseThreeSeventeenEighteenCarryOne
