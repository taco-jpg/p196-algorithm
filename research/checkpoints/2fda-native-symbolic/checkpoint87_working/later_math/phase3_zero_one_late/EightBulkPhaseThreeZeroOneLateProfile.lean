import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! A genuine zero immediately before phase3's fixed1 is correlated with
the actual crop7 and phase9 predecessor. The inner phase3 carry is1 and
the corresponding inner phase7 carry is0. -/
namespace NeutralNineCap.EightBulkPhaseThreeZeroOneLateProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def LateOptions (x : Nat) : Prop := x=0 ∨ x=1 ∨ x=5

def ZeroLateProfile (X : Nat → List Nat) (C : Nat → Nat)
    (T Q7 : List Nat) (l7 : Nat) : Prop :=
  ∃ P4 P5 P6 P7 : List Nat,
    exitCarry T (C 3)=1 ∧
    X 4=P4++[1,3,9,9,1,11,4,10,10] ∧
    X 5=P5++[4,12,18,10,3,6,5,2] ∧ exitCarry P5 (C 5)=0 ∧
    X 6=P6++[9,5,18,1,7,12,10,4] ∧ exitCarry P6 (C 6)=0 ∧
    X 7=P7++[14,14,10,8,10,4,5] ∧ exitCarry P7 l7=0 ∧
    Q7=P7++[14]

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

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private def seventh (c d e : Nat) : Nat :=
  5+(7+2*c+d+e)/10+(7+2*c+d)%10

private def cropCoeff (i c : Nat) : Nat := (i+c)%10+(i+1)%10

private def ninth (i c d : Nat) : Nat :=
  (cropCoeff i c+d)/10+(cropCoeff i c+1)%10

private theorem image3 (c : Nat) (hc : c≤1) :
    oddTail [0,1,9,14,10,5,2,5,5] c 2=
      [c,3,9,9,1,11,4,10,10,4] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image4 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [c,3,9,9,1,11,4,10,10] d 0 4=
      [3+c,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem image5 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    oddTail [3+c,12,18,10,3,6,5,2] d 5=
      [7+2*c+d,5,18,1,7,12,10,4,10] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem image6 (c d e : Nat) (hc : c≤1) (hd : d≤1) (he : e≤1) :
    evenTail [7+2*c+d,5,18,1,7,12,10,4] e 1 0=
      [seventh c d e,14,10,8,10,4,5,5] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;>
    rcases bit e he with rfl|rfl <;> rfl

private theorem aligned_singleton (P : List Nat) (i l : Nat) :
    aligned (P++[i]) l 1=
      aligned P l ((i+1)/10)++[cropCoeff i (exitCarry P l)] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,cropCoeff]

private theorem image8 (y c : Nat) (hy : y≤18) (hc : c≤1) :
    evenTail [y,10,1,18,0,9,10,10] c 0 4=
      [(y+c)/10+(y+1)%10,2,10,9,10,0,2,5] := by
  have hq : (y+c)/10≤1 := by omega
  have hd : (10+(y+c)/10)/10=1 := by omega
  have hm : (10+(y+c)/10)%10=(y+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem zero_impossible (d e f g : Nat)
    (hd : d≤1) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (ho : LateOptions (ninth (seventh 0 d e) f g)) : False := by
  rcases bit d hd with rfl|rfl <;> rcases bit e he with rfl|rfl <;>
    rcases bit f hf with rfl|rfl <;> rcases bit g hg with rfl|rfl <;>
    simp_all [seventh,cropCoeff,ninth,LateOptions]

private theorem one_select (d e f g : Nat)
    (hd : d≤1) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (hone : (seventh 1 d e+f)/10=1)
    (ho : LateOptions (ninth (seventh 1 d e) f g)) :
    d=0 ∧ e=0 ∧ f=0 := by
  rcases bit d hd with rfl|rfl <;> rcases bit e he with rfl|rfl <;>
    rcases bit f hf with rfl|rfl <;> rcases bit g hg with rfl|rfl <;>
    simp_all [seventh,cropCoeff,ninth,LateOptions]

theorem phase3_zero_one_late_profile
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q7 Q8 P9 : List Nat) (l7 l8 J8 v : Nat)
    (hl7 : l7≤1) (hl8 : l8≤1) (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (hrow3 : X 3=T++[0,1,9,14,10,5,2,5,5])
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcarry7 : exitCarry Q7 l7=1)
    (hcrop : aligned Q7 l7 1=[v]++Q8) (hQ8ne : Q8≠[])
    (hrow8 : X 8=Q8++[10,1,18,0,9,10,10])
    (hwindow8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [J8] []=X 9++[5])
    (hrow9 : X 9=P9++[2,10,9,10,0,2])
    (hlate : ∃ V9 : List Nat, ∃ x : Nat, P9=V9++[x] ∧ LateOptions x) :
    ZeroLateProfile X C T Q7 l7 := by
  let c3 := exitCarry T (C 3)
  have hc3 : c3≤1 := prefix_bound X C J hW 3 (by decide)
    T [0,1,9,14,10,5,2,5,5] hrow3
  obtain ⟨P4,hw4⟩ := odd_window_split T [0,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=P4++[c3,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hw4.symm.trans hw
    rw [image3 c3 hc3] at hh
    have he : (P4++[c3,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [c3,3,9,9,1,11,4,10,10] hX4
  obtain ⟨P5,hw5⟩ := even_window_split P4 [3,9,9,1,11,4,10,10] c3 (C 4) 0 4 (J 4)
  have hX5 : X 5=P5++[3+c3,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [image4 c3 c4 hc3 hc4] at hh
    have he : (P5++[3+c3,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    P5 [3+c3,12,18,10,3,6,5,2] hX5
  obtain ⟨P6,hw6⟩ := odd_window_split P5 [3+c3,12,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=P6++[7+2*c3+c5,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [hX5] at hw
    have hh := hw6.symm.trans hw
    rw [image5 c3 c5 hc3 hc5] at hh
    have he : (P6++[7+2*c3+c5,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide)
    P6 [7+2*c3+c5,5,18,1,7,12,10,4] hX6
  let i := seventh c3 c5 c6
  obtain ⟨P7,hw7⟩ := even_window_split P6 [5,18,1,7,12,10,4] (7+2*c3+c5)
    (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hw7
  have hX7 : X 7=P7++[i,14,10,8,10,4,5] := by
    have hw := hW.window6
    rw [hX6] at hw
    have hh := hw7.symm.trans hw
    rw [image6 c3 c5 c6 hc3 hc5 hc6] at hh
    have he : (P7++[i,14,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [i,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hQ7 : Q7=P7++[i] := by
    have hh : Q7++[14,10,8,10,4,5]=(P7++[i])++[14,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow7.symm.trans hX7
    exact List.append_cancel_right hh
  let c7 := exitCarry P7 l7
  have hc7 : c7≤1 := exit_bound P7 l7 hl7 (fun a ha => hb7 a (by
    rw [hX7]
    exact List.mem_append_left _ ha))
  have hi1 : (i+c7)/10=1 := by
    have hh := hcarry7
    rw [hQ7,exit_append] at hh
    exact hh
  rcases List.eq_nil_or_concat Q8 with hnil|⟨P8,y0,hQ8old⟩
  · exact False.elim (hQ8ne hnil)
  rw [List.concat_eq_append] at hQ8old
  let y := cropCoeff i c7
  have hcropfull : (aligned P7 l7 ((i+1)/10))++[y]=([v]++P8)++[y0] := by
    have hh := hcrop
    rw [hQ7,aligned_singleton,hQ8old] at hh
    simpa only [y,c7,List.append_assoc] using hh
  have hy0 : y=y0 := last_cell_eq (aligned P7 l7 ((i+1)/10)) ([v]++P8) y y0 hcropfull
  have hQ8 : Q8=P8++[y] := by simpa only [←hy0] using hQ8old
  have hX8 : X 8=P8++[y,10,1,18,0,9,10,10] := by
    simpa only [hQ8,List.append_assoc,List.cons_append,List.nil_append] using hrow8
  have hy : y≤18 := hb8 y (by rw [hX8]; simp)
  let c8 := exitCarry P8 l8
  have hc8 : c8≤1 := exit_bound P8 l8 hl8 (fun a ha => hb8 a (by
    rw [hX8]
    exact List.mem_append_left _ ha))
  let x := ninth i c7 c8
  obtain ⟨V9,hw9⟩ := even_window_split P8 [10,1,18,0,9,10,10] y l8 0 4 J8
  have hX9 : X 9=V9++[x,2,10,9,10,0,2] := by
    have hw := hwindow8
    rw [hX8] at hw
    have hh := hw9.symm.trans hw
    rw [image8 y c8 hy hc8] at hh
    have he : (V9++[x,2,10,9,10,0,2])++[5]=X 9++[5] := by
      simpa only [x,ninth,y,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hP9 : P9=V9++[x] := by
    have hh : P9++[2,10,9,10,0,2]=(V9++[x])++[2,10,9,10,0,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow9.symm.trans hX9
    exact List.append_cancel_right hh
  obtain ⟨W9,x0,hP9old,hxo⟩ := hlate
  have hx0 : x=x0 := last_cell_eq V9 W9 x x0 (hP9.symm.trans hP9old)
  have hxopts : LateOptions (ninth i c7 c8) := by
    simpa only [←hx0] using hxo
  have hc31 : c3=1 := by
    rcases bit c3 hc3 with hzero|hone
    · have ho : LateOptions (ninth (seventh 0 c5 c6) c7 c8) := by
        simpa only [i,hzero] using hxopts
      exact False.elim (zero_impossible c5 c6 c7 c8 hc5 hc6 hc7 hc8 ho)
    · exact hone
  have hselect : c5=0 ∧ c6=0 ∧ c7=0 := one_select c5 c6 c7 c8 hc5 hc6 hc7 hc8
    (by simpa only [i,hc31] using hi1)
    (by simpa only [i,hc31] using hxopts)
  have hi14 : i=14 := by simp only [i,seventh,hc31,hselect.1,hselect.2.1,
    Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  refine ⟨P4,P5,P6,P7,hc31,?_,?_,hselect.1,?_,hselect.2.1,?_,hselect.2.2,?_⟩
  · simpa only [hc31] using hX4
  · simpa only [hc31,Nat.reduceAdd] using hX5
  · simpa only [hc31,hselect.1,Nat.reduceMul,Nat.reduceAdd] using hX6
  · simpa only [hi14] using hX7
  · simpa only [hi14] using hQ7

private theorem inner_image3 :
    oddTail [10,0,1,9,14,10,5,2,5,5] 0 2=
      [0,1,3,9,9,1,11,4,10,10,4] := by rfl

private theorem inner_image4 (c : Nat) (hc : c≤1) :
    evenTail [0,1,3,9,9,1,11,4,10,10] c 0 4=
      [1,4,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem inner_image5 (c : Nat) (hc : c≤1) :
    oddTail [1,4,12,18,10,3,6,5,2] c 5=
      [2+c,9,5,18,1,7,12,10,4,10] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem inner_image6 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [2+c,9,5,18,1,7,12,10,4] d 1 0=
      [11+c,14,14,10,8,10,4,5,5] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem inner_high_exit (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (11+c+d)/10=1 := by omega

theorem phase3_ten_zero_one_seventh_zero_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (V P7 : List Nat) (l7 : Nat) (hl7 : l7≤1) (hb7 : bounded (X 7))
    (hrow3 : X 3=V++[10,0,1,9,14,10,5,2,5,5])
    (hcV : exitCarry V (C 3)=0)
    (hrow7 : X 7=P7++[14,14,10,8,10,4,5])
    (hcP7 : exitCarry P7 l7=0) : False := by
  obtain ⟨V4,hw4⟩ := odd_window_split V [10,0,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=V4++[0,1,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hw4.symm.trans hw
    rw [hcV,inner_image3] at hh
    have he : (V4++[0,1,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hc4 : exitCarry V4 (C 4)≤1 := prefix_bound X C J hW 4 (by decide)
    V4 [0,1,3,9,9,1,11,4,10,10] hX4
  obtain ⟨V5,hw5⟩ := even_window_split V4 [1,3,9,9,1,11,4,10,10] 0 (C 4) 0 4 (J 4)
  have hX5 : X 5=V5++[1,4,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [inner_image4 (exitCarry V4 (C 4)) hc4] at hh
    have he : (V5++[1,4,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c5 := exitCarry V5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    V5 [1,4,12,18,10,3,6,5,2] hX5
  obtain ⟨V6,hw6⟩ := odd_window_split V5 [1,4,12,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=V6++[2+c5,9,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [hX5] at hw
    have hh := hw6.symm.trans hw
    rw [inner_image5 c5 hc5] at hh
    have he : (V6++[2+c5,9,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hc6 : exitCarry V6 (C 6)≤1 := prefix_bound X C J hW 6 (by decide)
    V6 [2+c5,9,5,18,1,7,12,10,4] hX6
  obtain ⟨V7,hw7⟩ := even_window_split V6 [9,5,18,1,7,12,10,4] (2+c5) (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hw7
  have hX7 : X 7=V7++[11+c5,14,14,10,8,10,4,5] := by
    have hw := hW.window6
    rw [hX6] at hw
    have hh := hw7.symm.trans hw
    rw [inner_image6 c5 (exitCarry V6 (C 6)) hc5 hc6] at hh
    have he : (V7++[11+c5,14,14,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hP7 : P7=V7++[11+c5] := by
    have hh : P7++[14,14,10,8,10,4,5]=(V7++[11+c5])++[14,14,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow7.symm.trans hX7
    exact List.append_cancel_right hh
  have hc7 : exitCarry V7 l7≤1 := exit_bound V7 l7 hl7 (fun a ha => hb7 a (by
    rw [hX7]
    exact List.mem_append_left _ ha))
  have hbad : exitCarry P7 l7=1 := by
    rw [hP7,exit_append]
    exact inner_high_exit c5 (exitCarry V7 l7) hc5 hc7
  exact (by decide : (0:Nat)≠1) (hcP7.symm.trans hbad)

#print axioms phase3_zero_one_late_profile
#print axioms phase3_ten_zero_one_seventh_zero_impossible
end NeutralNineCap.EightBulkPhaseThreeZeroOneLateProfile
