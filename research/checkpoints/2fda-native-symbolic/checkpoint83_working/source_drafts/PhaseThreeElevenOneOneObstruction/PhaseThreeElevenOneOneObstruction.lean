import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! The actual phase3 eleven-before-one-one tail cannot reach the
same phase7 prefix with carry one. All four intervening rows are retained. -/
namespace NeutralNineCap.EightBulkPhaseThreeElevenOneOneObstruction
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
    oddTail [11,1,1,9,14,10,5,2,5,5] c 2=
      [2+c,3,3,9,9,1,11,4,10,10,4] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image4 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [2+c,3,3,9,9,1,11,4,10,10] d 0 4=
      [5+c,6,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem image5 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [5+c,6,12,18,10,3,6,5,2] d 5=
      [10+2*c+d,13,5,18,1,7,12,10,4,10] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem image6 (c d e : Nat) (hc : c≤1) (hd : d≤1) (he : e≤1) :
    evenTail [10+2*c+d,13,5,18,1,7,12,10,4] e 1 0=
      [5+2*c+d,9,14,10,8,10,4,5,5] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;>
    rcases bit e he with rfl|rfl <;> rfl

private theorem small_nine_carry (c d e : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hone : (9+(5+2*c+d+e)/10)/10=1) : False := by
  have hsmall : 5+2*c+d+e<10 := by omega
  have hdiv : (5+2*c+d+e)/10=0 := Nat.div_eq_of_lt hsmall
  rw [hdiv] at hone
  exact (by decide : (0:Nat)≠1) hone

/-- The prefix carry belongs to the same phase7 row obtained by the
four actual windows. No cropped or replacement prefix is used. -/
theorem phase3_eleven_one_one_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (U Q7 : List Nat) (l7 : Nat) (hl7 : l7≤1) (hb7 : bounded (X 7))
    (hrow3 : X 3=U++[11,1,1,9,14,10,5,2,5,5])
    (hrow7 : X 7=Q7++[14,10,8,10,4,5])
    (hcarry7 : exitCarry Q7 l7=1) : False := by
  let c3 := exitCarry U (C 3)
  have hc3 : c3≤1 := prefix_bound X C J hW 3 (by decide)
    U [11,1,1,9,14,10,5,2,5,5] hrow3
  obtain ⟨P4,hw4⟩ := odd_window_split U [11,1,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=P4++[2+c3,3,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hw4.symm.trans hw
    rw [image3 c3 hc3] at hh
    have he : (P4++[2+c3,3,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [2+c3,3,3,9,9,1,11,4,10,10] hX4
  obtain ⟨P5,hw5⟩ := even_window_split P4 [3,3,9,9,1,11,4,10,10]
    (2+c3) (C 4) 0 4 (J 4)
  have hX5 : X 5=P5++[5+c3,6,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [image4 c3 c4 hc3 hc4] at hh
    have he : (P5++[5+c3,6,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    P5 [5+c3,6,12,18,10,3,6,5,2] hX5
  obtain ⟨P6,hw6⟩ := odd_window_split P5 [5+c3,6,12,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=P6++[10+2*c3+c5,13,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [hX5] at hw
    have hh := hw6.symm.trans hw
    rw [image5 c3 c5 hc3 hc5] at hh
    have he : (P6++[10+2*c3+c5,13,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide)
    P6 [10+2*c3+c5,13,5,18,1,7,12,10,4] hX6
  obtain ⟨P7,hw7⟩ := even_window_split P6 [13,5,18,1,7,12,10,4]
    (10+2*c3+c5) (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hw7
  have hX7 : X 7=P7++[5+2*c3+c5,9,14,10,8,10,4,5] := by
    have hw := hW.window6
    rw [hX6] at hw
    have hh := hw7.symm.trans hw
    rw [image6 c3 c5 c6 hc3 hc5 hc6] at hh
    have he : (P7++[5+2*c3+c5,9,14,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hQ7 : Q7=P7++[5+2*c3+c5,9] := by
    have hh : Q7++[14,10,8,10,4,5]=
        (P7++[5+2*c3+c5,9])++[14,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow7.symm.trans hX7
    exact List.append_cancel_right hh
  have hc7 : exitCarry P7 l7≤1 := exit_bound P7 l7 hl7 (fun a ha => hb7 a (by
    rw [hX7]
    exact List.mem_append_left _ ha))
  have hone : (9+(5+2*c3+c5+exitCarry P7 l7)/10)/10=1 := by
    have hh := hcarry7
    rw [hQ7,exit_append] at hh
    exact hh
  exact small_nine_carry c3 c5 (exitCarry P7 l7) hc3 hc5 hc7 hone

#print axioms phase3_eleven_one_one_impossible
end NeutralNineCap.EightBulkPhaseThreeElevenOneOneObstruction
