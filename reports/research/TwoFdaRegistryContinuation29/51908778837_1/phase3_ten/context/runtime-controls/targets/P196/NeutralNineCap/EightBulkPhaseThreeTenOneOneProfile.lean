import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! The actual phase3 ten-before-one-one profile forces its genuine
phase5 carry to zero, and retains the two-cell prefix through crop7.
The resulting actual phase9 predecessor is5 or6 before1. -/
namespace NeutralNineCap.EightBulkPhaseThreeTenOneOneProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PrefixProfile (X : Nat → List Nat) (C : Nat → Nat)
    (Q7 Q8 P9 : List Nat) (l7 : Nat) : Prop :=
  ∃ P5 P6 P7 P8 V9 : List Nat, ∃ c : Nat,
    c=exitCarry P7 l7 ∧ c≤1 ∧
    X 5=P5++[4,6,12,18,10,3,6,5,2] ∧ exitCarry P5 (C 5)=0 ∧
    X 6=P6++[8,13,5,18,1,7,12,10,4] ∧
    X 7=P7++[12,9,14,10,8,10,4,5] ∧ Q7=P7++[12,9] ∧
    Q8=P8++[5+c,0] ∧ aligned P7 l7 1=[0]++P8 ∧
    X 9=V9++[5+c,1,2,10,9,10,0,2] ∧ P9=V9++[5+c,1]

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private def seventh (c d : Nat) : Nat := if c=0 then 12 else 3+d

private theorem image3 :
    oddTail [10,1,1,9,14,10,5,2,5,5] 1 2=
      [1,3,3,9,9,1,11,4,10,10,4] := rfl

private theorem image4 (c : Nat) (hc : c≤1) :
    evenTail [1,3,3,9,9,1,11,4,10,10] c 0 4=
      [4,6,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image5 (c : Nat) (hc : c≤1) :
    oddTail [4,6,12,18,10,3,6,5,2] c 5=
      [8+c,13,5,18,1,7,12,10,4,10] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image6 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [8+c,13,5,18,1,7,12,10,4] d 1 0=
      [seventh c d,9,14,10,8,10,4,5,5] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem seventh_one_select (c d e : Nat)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hone : (9+(seventh c d+e)/10)/10=1) : c=0 := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;>
    rcases bit e he with rfl|rfl <;> simp_all [seventh]

private theorem crop_pair (P : List Nat) (l : Nat) (hc : exitCarry P l≤1) :
    aligned (P++[12,9]) l 1=
      aligned P l 1++[5+exitCarry P l,0] := by
  rw [aligned_append]
  rcases bit (exitCarry P l) hc with h0|h1
  · simp [NeutralRunInverse.aligned,digits,exitCarry,h0]
  · simp [NeutralRunInverse.aligned,digits,exitCarry,h1]

private theorem image8 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [5+c,0,10,1,18,0,9,10,10] d 0 4=
      [5+c,1,2,10,9,10,0,2,5] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

/-- The crop retains its actual first coefficient zero and reverse
inlet one. Both cells in the resulting phase9 prefix are genuine. -/
theorem phase3_ten_one_one_profile
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (N Q7 Q8 P9 : List Nat) (l7 l8 J8 : Nat)
    (hl7 : l7≤1) (hl8 : l8≤1) (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (hrow3 : X 3=N++[10,1,1,9,14,10,5,2,5,5])
    (hcN : exitCarry N (C 3)=1)
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcarry7 : exitCarry Q7 l7=1)
    (hcrop : aligned Q7 l7 1=[0]++Q8)
    (hrow8 : X 8=Q8++[10,1,18,0,9,10,10])
    (hwindow8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [J8] []=X 9++[5])
    (hrow9 : X 9=P9++[2,10,9,10,0,2]) :
    PrefixProfile X C Q7 Q8 P9 l7 := by
  obtain ⟨P4,hw4⟩ := odd_window_split N [10,1,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=P4++[1,3,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hw4.symm.trans hw
    rw [hcN,image3] at hh
    have he : (P4++[1,3,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [1,3,3,9,9,1,11,4,10,10] hX4
  obtain ⟨P5,hw5⟩ := even_window_split P4 [3,3,9,9,1,11,4,10,10] 1 (C 4) 0 4 (J 4)
  have hX5 : X 5=P5++[4,6,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [image4 c4 hc4] at hh
    have he : (P5++[4,6,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    P5 [4,6,12,18,10,3,6,5,2] hX5
  obtain ⟨P6,hw6⟩ := odd_window_split P5 [4,6,12,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=P6++[8+c5,13,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [hX5] at hw
    have hh := hw6.symm.trans hw
    rw [image5 c5 hc5] at hh
    have he : (P6++[8+c5,13,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide)
    P6 [8+c5,13,5,18,1,7,12,10,4] hX6
  obtain ⟨P7,hw7⟩ := even_window_split P6 [13,5,18,1,7,12,10,4] (8+c5)
    (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hw7
  have hX7 : X 7=P7++[seventh c5 c6,9,14,10,8,10,4,5] := by
    have hw := hW.window6
    rw [hX6] at hw
    have hh := hw7.symm.trans hw
    rw [image6 c5 c6 hc5 hc6] at hh
    have he : (P7++[seventh c5 c6,9,14,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hQ7 : Q7=P7++[seventh c5 c6,9] := by
    have hh : Q7++[14,10,8,10,4,5]=(P7++[seventh c5 c6,9])++[14,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow7.symm.trans hX7
    exact List.append_cancel_right hh
  let c7 := exitCarry P7 l7
  have hc7 : c7≤1 := exit_bound P7 l7 hl7 (fun a ha => hb7 a (by
    rw [hX7]
    exact List.mem_append_left _ ha))
  have hone : (9+(seventh c5 c6+c7)/10)/10=1 := by
    have hh := hcarry7
    rw [hQ7,exit_append] at hh
    exact hh
  have hc5zero : c5=0 := seventh_one_select c5 c6 c7 hc5 hc6 hc7 hone
  have hQ7exact : Q7=P7++[12,9] := by
    simpa only [hc5zero,seventh,if_pos rfl] using hQ7
  have hcroppair : aligned P7 l7 1++[5+c7,0]=[0]++Q8 := by
    have hh := hcrop
    rw [hQ7exact,crop_pair P7 l7 hc7] at hh
    exact hh
  have hQ8ne : Q8≠[] := by
    intro hn
    have hh := congrArg List.length hcroppair
    simp only [hn,List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd,Nat.add_zero] at hh
    omega
  rcases List.eq_nil_or_concat Q8 with hn|⟨T8,z,hQ8old⟩
  · exact False.elim (hQ8ne hn)
  rw [List.concat_eq_append] at hQ8old
  have hpair0 : (aligned P7 l7 1++[5+c7])++[0]=([0]++T8)++[z] := by
    simpa only [hQ8old,List.append_assoc,List.cons_append,List.nil_append] using hcroppair
  have hz : z=0 := (last_cell_eq (aligned P7 l7 1++[5+c7]) ([0]++T8) 0 z hpair0).symm
  have hpair1 : aligned P7 l7 1++[5+c7]=[0]++T8 := by
    rw [hz] at hpair0
    exact List.append_cancel_right hpair0
  have hT8ne : T8≠[] := by
    intro hn
    have he : aligned P7 l7 1++[5+c7]=[]++[0] := by
      simpa only [hn,List.append_nil,List.nil_append] using hpair1
    have hh := last_cell_eq (aligned P7 l7 1) [] (5+c7) 0 he
    omega
  rcases List.eq_nil_or_concat T8 with hn|⟨P8,y,hT8old⟩
  · exact False.elim (hT8ne hn)
  rw [List.concat_eq_append] at hT8old
  have hpair2 : aligned P7 l7 1++[5+c7]=([0]++P8)++[y] := by
    simpa only [hT8old,List.append_assoc] using hpair1
  have hy : y=5+c7 := (last_cell_eq (aligned P7 l7 1) ([0]++P8) (5+c7) y hpair2).symm
  have hA8 : aligned P7 l7 1=[0]++P8 := by
    rw [hy] at hpair2
    exact List.append_cancel_right hpair2
  have hQ8 : Q8=P8++[5+c7,0] := by
    simp only [hQ8old,hT8old,hy,hz,List.append_assoc,List.cons_append,List.nil_append]
  have hX8 : X 8=P8++[5+c7,0,10,1,18,0,9,10,10] := by
    simpa only [hQ8,List.append_assoc,List.cons_append,List.nil_append] using hrow8
  let c8 := exitCarry P8 l8
  have hc8 : c8≤1 := exit_bound P8 l8 hl8 (fun a ha => hb8 a (by
    rw [hX8]
    exact List.mem_append_left _ ha))
  obtain ⟨V9,hw9⟩ := even_window_split P8 [0,10,1,18,0,9,10,10] (5+c7) l8 0 4 J8
  have hX9 : X 9=V9++[5+c7,1,2,10,9,10,0,2] := by
    have hw := hwindow8
    rw [hX8] at hw
    have hh := hw9.symm.trans hw
    rw [image8 c7 c8 hc7 hc8] at hh
    have he : (V9++[5+c7,1,2,10,9,10,0,2])++[5]=X 9++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hP9 : P9=V9++[5+c7,1] := by
    have hh : P9++[2,10,9,10,0,2]=(V9++[5+c7,1])++[2,10,9,10,0,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow9.symm.trans hX9
    exact List.append_cancel_right hh
  refine ⟨P5,P6,P7,P8,V9,c7,rfl,hc7,hX5,hc5zero,?_,?_,hQ7exact,hQ8,hA8,hX9,hP9⟩
  · simpa only [hc5zero,Nat.add_zero] using hX6
  · simpa only [hc5zero,seventh,if_pos rfl] using hX7

#print axioms phase3_ten_one_one_profile
end NeutralNineCap.EightBulkPhaseThreeTenOneOneProfile
