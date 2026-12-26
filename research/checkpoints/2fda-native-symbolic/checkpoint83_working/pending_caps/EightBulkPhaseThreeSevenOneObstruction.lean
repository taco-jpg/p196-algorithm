import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! The actual phase3 seven-before-one carry1 case conflicts with the
same phase5/7 zero-prefix profile. The complementary carry0 case is
incompatible with its genuine padded opening prefix at low pad>=7. -/
namespace NeutralNineCap.EightBulkPhaseThreeSevenOneObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def LateOptions (x : Nat) : Prop := x=0 ∨ x=1 ∨ x=5

private def BaseProfile (X : Nat → List Nat) (C : Nat → Nat) (l7 : Nat) : Prop :=
  ∃ P5 P6 P7 : List Nat,
    X 5=P5++[9,12,18,10,3,6,5,2] ∧ exitCarry P5 (C 5)=0 ∧
    X 6=P6++[9,5,18,1,7,12,10,4] ∧ exitCarry P6 (C 6)=0 ∧
    X 7=P7++[14,14,10,8,10,4,5] ∧ exitCarry P7 l7=0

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

private theorem one_select (d e f g : Nat)
    (hd : d≤1) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (hone : (seventh 1 d e+f)/10=1)
    (ho : LateOptions (ninth (seventh 1 d e) f g)) :
    d=0 ∧ e=0 ∧ f=0 := by
  rcases bit d hd with rfl|rfl <;> rcases bit e he with rfl|rfl <;>
    rcases bit f hf with rfl|rfl <;> rcases bit g hg with rfl|rfl <;>
    simp_all [seventh,cropCoeff,ninth,LateOptions]

private theorem base_image3 :
    oddTail [7,1,9,14,10,5,2,5,5] 1 2=
      [15,3,9,9,1,11,4,10,10,4] := by rfl

private theorem base_image4 (c : Nat) (hc : c≤1) :
    evenTail [15,3,9,9,1,11,4,10,10] c 0 4=
      [9,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem base_image5 (c : Nat) (hc : c≤1) (hzero : (9+c)/10=0) :
    oddTail [9,12,18,10,3,6,5,2] c 5=
      [9+c,5,18,1,7,12,10,4,10] := by
  rcases bit c hc with rfl|rfl
  · rfl
  · exact False.elim ((by decide : (1:Nat)≠0) hzero)

private theorem base_profile
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q5 Q7 Q8 P9 : List Nat) (l7 l8 J8 v : Nat)
    (hl7 : l7≤1) (hl8 : l8≤1) (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (hrow3 : X 3=T++[7,1,9,14,10,5,2,5,5]) (hcT : exitCarry T (C 3)=1)
    (hrow5 : X 5=Q5++[12,18,10,3,6,5,2]) (hcQ5 : exitCarry Q5 (C 5)=0)
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcarry7 : exitCarry Q7 l7=1)
    (hcrop : aligned Q7 l7 1=[v]++Q8) (hQ8ne : Q8≠[])
    (hrow8 : X 8=Q8++[10,1,18,0,9,10,10])
    (hwindow8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [J8] []=X 9++[5])
    (hrow9 : X 9=P9++[2,10,9,10,0,2])
    (hlate : ∃ V9 : List Nat, ∃ x : Nat, P9=V9++[x] ∧ LateOptions x) :
    BaseProfile X C l7 := by
  obtain ⟨P4,hw4⟩ := odd_window_split T [7,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=P4++[15,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hw4.symm.trans hw
    rw [hcT,base_image3] at hh
    have he : (P4++[15,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [15,3,9,9,1,11,4,10,10] hX4
  obtain ⟨P5,hw5⟩ := even_window_split P4 [3,9,9,1,11,4,10,10] (15) (C 4) 0 4 (J 4)
  have hX5 : X 5=P5++[9,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [base_image4 c4 hc4] at hh
    have he : (P5++[9,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    P5 [9,12,18,10,3,6,5,2] hX5
  have hQ5 : Q5=P5++[9] := by
    have hh : Q5++[12,18,10,3,6,5,2]=(P5++[9])++[12,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans hX5
    exact List.append_cancel_right hh
  have hzero5 : (9+c5)/10=0 := by
    have hh := hcQ5
    rw [hQ5,exit_append] at hh
    exact hh
  obtain ⟨P6,hw6⟩ := odd_window_split P5 [9,12,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=P6++[9+c5,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [hX5] at hw
    have hh := hw6.symm.trans hw
    rw [base_image5 c5 hc5 hzero5] at hh
    have he : (P6++[9+c5,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide)
    P6 [9+c5,5,18,1,7,12,10,4] hX6
  let i := seventh 1 c5 c6
  obtain ⟨P7,hw7⟩ := even_window_split P6 [5,18,1,7,12,10,4] (9+c5)
    (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hw7
  have hX7 : X 7=P7++[i,14,10,8,10,4,5] := by
    have hw := hW.window6
    rw [hX6] at hw
    have hh := hw7.symm.trans hw
    rw [image6 1 c5 c6 (by decide) hc5 hc6] at hh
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
  have hselect : c5=0 ∧ c6=0 ∧ c7=0 := one_select c5 c6 c7 c8 hc5 hc6 hc7 hc8
    (by simpa only [i] using hi1) (by simpa only [i] using hxopts)
  have hi14 : i=14 := by
    simp only [i,seventh,hselect.1,hselect.2.1,Nat.reduceMul,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  refine ⟨P5,P6,P7,hX5,hselect.1,?_,hselect.2.1,?_,hselect.2.2⟩
  · simpa only [hselect.1,Nat.add_zero] using hX6
  · simpa only [hi14] using hX7

private def positiveSixth (g G c : Nat) : Nat :=
  g+c+(g+(G+1)/10)%10

private theorem positive_image5 (g G c : Nat)
    (hG : G=4 ∨ G=9) (hzero : (g+c)/10=0) :
    oddTail [g,G,12,18,10,3,6,5,2] c 5=
      [positiveSixth g G c,9,5,18,1,7,12,10,4,10] := by
  have hsmall : g+c<10 := by omega
  have hm : (g+c)%10=g+c := Nat.mod_eq_of_lt hsmall
  have hgm : g%10=g := Nat.mod_eq_of_lt (by omega)
  rcases hG with rfl|rfl <;>
    simp [positiveSixth,oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hm,hgm]

private theorem positive_sixth (g G c : Nat) (hg : 0<g) :
    0<positiveSixth g G c := by
  simp only [positiveSixth]
  omega

private theorem zero_image6 (h c : Nat) (hzero : (h+c)/10=0) :
    evenTail [h,9,5,18,1,7,12,10,4] c 1 0=
      [9+h,14,14,10,8,10,4,5,5] := by
  have hh : h<10 := by omega
  have hm : h%10=h := Nat.mod_eq_of_lt hh
  simp [evenTail,digits,exitCarry,hzero,hm]

private theorem positive_zero_impossible (h c : Nat) (hh : 0<h)
    (hzero : (9+h+c)/10=0) : False := by omega

private theorem phase5_positive_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (U P6 P7 : List Nat) (g G l7 : Nat) (hG : G=4 ∨ G=9) (hg : 0<g)
    (hrow5 : X 5=U++[g,G,12,18,10,3,6,5,2])
    (hcarry5 : exitCarry (U++[g]) (C 5)=0)
    (hrow6 : X 6=P6++[9,5,18,1,7,12,10,4])
    (hcP6 : exitCarry P6 (C 6)=0)
    (hrow7 : X 7=P7++[14,14,10,8,10,4,5])
    (hcP7 : exitCarry P7 l7=0) : False := by
  let c5 := exitCarry U (C 5)
  have hzero5 : (g+c5)/10=0 := by
    have hh := hcarry5
    rw [exit_append] at hh
    exact hh
  let h := positiveSixth g G c5
  have hhpos : 0<h := positive_sixth g G c5 hg
  obtain ⟨V6,hw6⟩ := odd_window_split U [g,G,12,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=V6++[h,9,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [hrow5] at hw
    have he := hw6.symm.trans hw
    rw [positive_image5 g G c5 hG hzero5] at he
    have hc : (V6++[h,9,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [h,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hc).symm
  have hP6 : P6=V6++[h] := by
    have he : P6++[9,5,18,1,7,12,10,4]=(V6++[h])++[9,5,18,1,7,12,10,4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow6.symm.trans hX6
    exact List.append_cancel_right he
  let c6 := exitCarry V6 (C 6)
  have hzero6 : (h+c6)/10=0 := by
    have hh := hcP6
    rw [hP6,exit_append] at hh
    exact hh
  obtain ⟨V7,hw7⟩ := even_window_split V6 [9,5,18,1,7,12,10,4] h (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hw7
  have hX7 : X 7=V7++[9+h,14,14,10,8,10,4,5] := by
    have hw := hW.window6
    rw [hX6] at hw
    have he := hw7.symm.trans hw
    rw [zero_image6 h c6 hzero6] at he
    have hc : (V7++[9+h,14,14,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hc).symm
  have hP7 : P7=V7++[9+h] := by
    have he : P7++[14,14,10,8,10,4,5]=(V7++[9+h])++[14,14,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow7.symm.trans hX7
    exact List.append_cancel_right he
  have hzero7 : (9+h+exitCarry V7 l7)/10=0 := by
    have hh := hcP7
    rw [hP7,exit_append] at hh
    exact hh
  exact positive_zero_impossible h (exitCarry V7 l7) hhpos hzero7

private def innerFourth (m c : Nat) : Nat := (m+c)%10+m%10

private def innerFifth (f c : Nat) : Nat := 5+(f+c)/10+(f+1)%10

private theorem extended_image3 (m c : Nat) (hcarry : (m+c)/10=1) :
    oddTail [m,7,1,9,14,10,5,2,5,5] c 2=
      [innerFourth m c,15,3,9,9,1,11,4,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hcarry,innerFourth]

private theorem extended_image4 (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,15,3,9,9,1,11,4,10,10] c 0 4=
      [innerFifth f c,9,12,18,10,3,6,5,2,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hd : (15+(f+c)/10)/10=1 := by omega
  have hm : (15+(f+c)/10)%10=5+(f+c)/10 := by omega
  simp [evenTail,digits,exitCarry,innerFifth,hd,hm]

private theorem inner_positive (f c : Nat) : 0<innerFifth f c := by
  simp only [innerFifth]
  omega

theorem phase3_seven_one_carry_one_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q5 Q7 Q8 P9 : List Nat) (l7 l8 J8 v : Nat)
    (hC3 : C 3=0)
    (hl7 : l7≤1) (hl8 : l8≤1) (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (hrow3 : X 3=T++[7,1,9,14,10,5,2,5,5]) (hcT : exitCarry T (C 3)=1)
    (hrow5 : X 5=Q5++[12,18,10,3,6,5,2]) (hcQ5 : exitCarry Q5 (C 5)=0)
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcarry7 : exitCarry Q7 l7=1)
    (hcrop : aligned Q7 l7 1=[v]++Q8) (hQ8ne : Q8≠[])
    (hrow8 : X 8=Q8++[10,1,18,0,9,10,10])
    (hwindow8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [J8] []=X 9++[5])
    (hrow9 : X 9=P9++[2,10,9,10,0,2])
    (hlate : ∃ V9 : List Nat, ∃ x : Nat, P9=V9++[x] ∧ LateOptions x) : False := by
  obtain ⟨P5,P6,P7,hX5,hcP5,hX6,hcP6,hX7,hcP7⟩ :=
    base_profile X C J hW T Q5 Q7 Q8 P9 l7 l8 J8 v hl7 hl8 hb7 hb8
      hrow3 hcT hrow5 hcQ5 hrow7 hcarry7 hcrop hQ8ne hrow8 hwindow8 hrow9 hlate
  rcases List.eq_nil_or_concat T with hnil|⟨V,m,hT⟩
  · have hh : (0:Nat)=1 := by simpa only [hnil,exitCarry,hC3] using hcT
    exact (by decide : (0:Nat)≠1) hh
  rw [List.concat_eq_append] at hT
  let c3 := exitCarry V (C 3)
  have hcarry3 : (m+c3)/10=1 := by
    have hh := hcT
    rw [hT,exit_append] at hh
    exact hh
  have hX3 : X 3=V++[m,7,1,9,14,10,5,2,5,5] := by
    simpa only [hT,List.append_assoc,List.cons_append,List.nil_append] using hrow3
  let f := innerFourth m c3
  obtain ⟨V4,hw4⟩ := odd_window_split V [m,7,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=V4++[f,15,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hX3] at hw
    have hh := hw4.symm.trans hw
    rw [extended_image3 m c3 hcarry3] at hh
    have he : (V4++[f,15,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [f,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hf : f≤18 := hW.source_bounded 4 (by decide) f (by rw [hX4]; simp)
  let c4 := exitCarry V4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    V4 [f,15,3,9,9,1,11,4,10,10] hX4
  let g := innerFifth f c4
  have hg : 0<g := inner_positive f c4
  obtain ⟨V5,hw5⟩ := even_window_split V4 [15,3,9,9,1,11,4,10,10] f (C 4) 0 4 (J 4)
  have hX5inner : X 5=V5++[g,9,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [extended_image4 f c4 hf hc4] at hh
    have he : (V5++[g,9,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [g,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hP5 : P5=V5++[g] := by
    have hh : P5++[9,12,18,10,3,6,5,2]=(V5++[g])++[9,12,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hX5.symm.trans hX5inner
    exact List.append_cancel_right hh
  have hc5inner : exitCarry (V5++[g]) (C 5)=0 := by
    simpa only [hP5] using hcP5
  exact phase5_positive_impossible X C J hW V5 P6 P7 g 9 l7 (Or.inr rfl) hg
    hX5inner hc5inner hX6 hcP6 hX7 hcP7

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem window_last_lower (Y : List Nat) (h low J : Nat) :
    ∃ S : List Nat, ∃ n : Nat,
      window Y 1 h [low] [J] []=S++[n] ∧ low≤n := by
  rcases List.eq_nil_or_concat Y with hy|⟨S,s,hY⟩
  · rw [hy]
    exact ⟨[],low+J,rfl,by omega⟩
  · rw [List.concat_eq_append] at hY
    let V := window S 1 ((s+h)/10) [(s+exitCarry S 1)%10] [J] []
    refine ⟨V,low+(s+h)%10,?_,by omega⟩
    rw [hY]
    exact padded_window_append S s h low J

private theorem inner_digit_lower (b d : Nat) (hb : 7≤b) (hzero : (b+d)/10=0) :
    5≤(cropCoeff b d)%10 := by
  have hsmall : b+d<10 := by omega
  have hcases : b=7 ∨ b=8 ∨ b=9 := by omega
  rcases hcases with rfl|rfl|rfl
  · have hd : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases hd with rfl|rfl|rfl <;> decide
  · have hd : d=0 ∨ d=1 := by omega
    rcases hd with rfl|rfl <;> decide
  · have hd : d=0 := by omega
    subst d
    decide

theorem seven_low_zero_prefix_impossible (Q S1 S2 S3 : List Nat) (h low : Nat)
    (hlow : 7≤low)
    (hS1 : S1=window Q 1 h [low] [9] []) (hcS1 : exitCarry S1 0=0)
    (hS2 : S2=aligned S1 0 1)
    (hS3 : S3=window S2 1 0 [7+exitCarry S2 1] [9] [])
    (hcS3 : exitCarry S3 0=0) : False := by
  obtain ⟨V,b,hw1,hb⟩ := window_last_lower Q h low 9
  have hs1 : S1=V++[b] := hS1.trans hw1
  let d1 := exitCarry V 0
  have hzero1 : (b+d1)/10=0 := by
    have hh := hcS1
    rw [hs1,exit_append] at hh
    exact hh
  let D := cropCoeff b d1
  have hD : 5≤D%10 := inner_digit_lower b d1 (Nat.le_trans hlow hb) hzero1
  let V2 := aligned V 0 ((b+1)/10)
  have hs2 : S2=V2++[D] := by
    rw [hS2,hs1,aligned_singleton]
  let M := window V2 1 (D/10) [(D+exitCarry V2 1)%10] [9] []
  have hwindow : window S2 1 0 [7+exitCarry S2 1] [9] []=
      M++[7+exitCarry S2 1+D%10] := by
    have hw := padded_window_append V2 D 0 (7+exitCarry S2 1) 9
    simpa only [M,←hs2,Nat.add_zero] using hw
  have hs3 : S3=M++[7+exitCarry S2 1+D%10] := hS3.trans hwindow
  have hzero3 : (7+exitCarry S2 1+D%10+exitCarry M 0)/10=0 := by
    have hh := hcS3
    rw [hs3,exit_append] at hh
    exact hh
  omega

#print axioms phase3_seven_one_carry_one_impossible
#print axioms seven_low_zero_prefix_impossible
end NeutralNineCap.EightBulkPhaseThreeSevenOneObstruction
