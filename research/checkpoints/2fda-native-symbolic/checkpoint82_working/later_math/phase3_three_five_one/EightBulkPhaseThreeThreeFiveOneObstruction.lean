import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! The genuine phase3 inner3/5 cases cannot keep their required zero
prefix carries through phases5,6,7. The actual first crop and phase9
predecessor alphabet are retained in the same-row comparison. -/
namespace NeutralNineCap.EightBulkPhaseThreeThreeFiveOneObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def LateOptions (x : Nat) : Prop := x=0 ∨ x=1 ∨ x=5

private def fifth (a : Nat) : Nat := if a=3 then 9 else 4

private def BaseProfile (X : Nat → List Nat) (C : Nat → Nat)
    (a l7 : Nat) : Prop :=
  ∃ P5 P6 P7 : List Nat,
    X 5=P5++[fifth a,12,18,10,3,6,5,2] ∧ exitCarry P5 (C 5)=0 ∧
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

private theorem base_image3 (a : Nat) (ha : a=3 ∨ a=5) :
    oddTail [a,1,9,14,10,5,2,5,5] 0 2=
      [2*a,3,9,9,1,11,4,10,10,4] := by
  rcases ha with rfl|rfl <;> rfl

private theorem base_image4 (a c : Nat) (ha : a=3 ∨ a=5) (hc : c≤1) :
    evenTail [2*a,3,9,9,1,11,4,10,10] c 0 4=
      [fifth a,12,18,10,3,6,5,2,5] := by
  rcases ha with rfl|rfl <;> rcases bit c hc with rfl|rfl <;> rfl

private theorem base_image5 (a c : Nat) (ha : a=3 ∨ a=5) (hc : c≤1)
    (hzero : (fifth a+c)/10=0) :
    oddTail [fifth a,12,18,10,3,6,5,2] c 5=
      [9+c,5,18,1,7,12,10,4,10] := by
  rcases ha with rfl|rfl
  · have hc0 : c=0 := by
      simp only [fifth,if_pos rfl] at hzero
      omega
    subst c
    rfl
  · rcases bit c hc with rfl|rfl <;> rfl

private theorem base_profile
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q5 Q7 Q8 P9 : List Nat) (a l7 l8 J8 v : Nat)
    (ha : a=3 ∨ a=5)
    (hl7 : l7≤1) (hl8 : l8≤1) (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (hrow3 : X 3=T++[a,1,9,14,10,5,2,5,5]) (hcT : exitCarry T (C 3)=0)
    (hrow5 : X 5=Q5++[12,18,10,3,6,5,2]) (hcQ5 : exitCarry Q5 (C 5)=0)
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcarry7 : exitCarry Q7 l7=1)
    (hcrop : aligned Q7 l7 1=[v]++Q8) (hQ8ne : Q8≠[])
    (hrow8 : X 8=Q8++[10,1,18,0,9,10,10])
    (hwindow8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [J8] []=X 9++[5])
    (hrow9 : X 9=P9++[2,10,9,10,0,2])
    (hlate : ∃ V9 : List Nat, ∃ x : Nat, P9=V9++[x] ∧ LateOptions x) :
    BaseProfile X C a l7 := by
  obtain ⟨P4,hw4⟩ := odd_window_split T [a,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=P4++[2*a,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hw4.symm.trans hw
    rw [hcT,base_image3 a ha] at hh
    have he : (P4++[2*a,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [2*a,3,9,9,1,11,4,10,10] hX4
  obtain ⟨P5,hw5⟩ := even_window_split P4 [3,9,9,1,11,4,10,10] (2*a) (C 4) 0 4 (J 4)
  have hX5 : X 5=P5++[fifth a,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [base_image4 a c4 ha hc4] at hh
    have he : (P5++[fifth a,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    P5 [fifth a,12,18,10,3,6,5,2] hX5
  have hQ5 : Q5=P5++[fifth a] := by
    have hh : Q5++[12,18,10,3,6,5,2]=(P5++[fifth a])++[12,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans hX5
    exact List.append_cancel_right hh
  have hzero5 : (fifth a+c5)/10=0 := by
    have hh := hcQ5
    rw [hQ5,exit_append] at hh
    exact hh
  obtain ⟨P6,hw6⟩ := odd_window_split P5 [fifth a,12,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=P6++[9+c5,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [hX5] at hw
    have hh := hw6.symm.trans hw
    rw [base_image5 a c5 ha hc5 hzero5] at hh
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

private def innerFifth (a f c : Nat) : Nat :=
  if a=3 then 6+(f+c)/10+f%10 else (f+c)/10+(f+1)%10

private theorem extended_image3 (a m c : Nat)
    (ha : a=3 ∨ a=5) (hzero : (m+c)/10=0) :
    oddTail [m,a,1,9,14,10,5,2,5,5] c 2=
      [2*m+c,2*a,3,9,9,1,11,4,10,10,4] := by
  have hsmall : m+c<10 := by omega
  have hm : (m+c)%10=m+c := Nat.mod_eq_of_lt hsmall
  have hmm : m%10=m := Nat.mod_eq_of_lt (by omega)
  rcases ha with rfl|rfl <;>
    simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hm,hmm,
      Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem extended_image4 (a f c : Nat)
    (ha : a=3 ∨ a=5) (hf : f≤18) (hc : c≤1) :
    evenTail [f,2*a,3,9,9,1,11,4,10,10] c 0 4=
      [innerFifth a f c,fifth a,12,18,10,3,6,5,2,5] := by
  have hq : (f+c)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hd : (6+(f+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (6+(f+c)/10)%10=6+(f+c)/10 := Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,innerFifth,fifth,hd,hm]
  · have hd : (10+(f+c)/10)/10=1 := by omega
    have hm : (10+(f+c)/10)%10=(f+c)/10 := by omega
    simp [evenTail,digits,exitCarry,innerFifth,fifth,hd,hm]

private theorem inner_positive (a m c d : Nat)
    (ha : a=3 ∨ a=5) (hm : a≤m) : 0<innerFifth a (2*m+c) d := by
  rcases ha with rfl|rfl
  · simp only [innerFifth,if_pos rfl]
    omega
  · have hq : 1≤(2*m+c+d)/10 := by omega
    have hneq : ¬(5:Nat)=3 := by decide
    simp only [innerFifth,if_neg hneq]
    omega

theorem phase3_three_five_one_low_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q5 Q7 Q8 P9 : List Nat) (a l7 l8 J8 v : Nat)
    (ha : a=3 ∨ a=5)
    (hl7 : l7≤1) (hl8 : l8≤1) (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (hrow3 : X 3=T++[a,1,9,14,10,5,2,5,5]) (hcT : exitCarry T (C 3)=0)
    (htail : ∃ V : List Nat, ∃ m : Nat, T=V++[m] ∧ a≤m)
    (hrow5 : X 5=Q5++[12,18,10,3,6,5,2]) (hcQ5 : exitCarry Q5 (C 5)=0)
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcarry7 : exitCarry Q7 l7=1)
    (hcrop : aligned Q7 l7 1=[v]++Q8) (hQ8ne : Q8≠[])
    (hrow8 : X 8=Q8++[10,1,18,0,9,10,10])
    (hwindow8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [J8] []=X 9++[5])
    (hrow9 : X 9=P9++[2,10,9,10,0,2])
    (hlate : ∃ V9 : List Nat, ∃ x : Nat, P9=V9++[x] ∧ LateOptions x) : False := by
  obtain ⟨P5,P6,P7,hX5,hcP5,hX6,hcP6,hX7,hcP7⟩ :=
    base_profile X C J hW T Q5 Q7 Q8 P9 a l7 l8 J8 v ha hl7 hl8 hb7 hb8
      hrow3 hcT hrow5 hcQ5 hrow7 hcarry7 hcrop hQ8ne hrow8 hwindow8 hrow9 hlate
  obtain ⟨V,m,hT,hm⟩ := htail
  let c3 := exitCarry V (C 3)
  have hzero3 : (m+c3)/10=0 := by
    have hh := hcT
    rw [hT,exit_append] at hh
    exact hh
  have hX3 : X 3=V++[m,a,1,9,14,10,5,2,5,5] := by
    simpa only [hT,List.append_assoc,List.cons_append,List.nil_append] using hrow3
  let f := 2*m+c3
  obtain ⟨V4,hw4⟩ := odd_window_split V [m,a,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=V4++[f,2*a,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hX3] at hw
    have hh := hw4.symm.trans hw
    rw [extended_image3 a m c3 ha hzero3] at hh
    have he : (V4++[f,2*a,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [f,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hf : f≤18 := hW.source_bounded 4 (by decide) f (by rw [hX4]; simp)
  let c4 := exitCarry V4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    V4 [f,2*a,3,9,9,1,11,4,10,10] hX4
  let g := innerFifth a f c4
  have hg : 0<g := inner_positive a m c3 c4 ha hm
  obtain ⟨V5,hw5⟩ := even_window_split V4 [2*a,3,9,9,1,11,4,10,10] f (C 4) 0 4 (J 4)
  have hX5inner : X 5=V5++[g,fifth a,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [extended_image4 a f c4 ha hf hc4] at hh
    have he : (V5++[g,fifth a,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [g,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hP5 : P5=V5++[g] := by
    have hh : P5++[fifth a,12,18,10,3,6,5,2]=(V5++[g])++[fifth a,12,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hX5.symm.trans hX5inner
    exact List.append_cancel_right hh
  have hG : fifth a=4 ∨ fifth a=9 := by
    rcases ha with rfl|rfl <;> simp [fifth]
  have hc5inner : exitCarry (V5++[g]) (C 5)=0 := by
    simpa only [hP5] using hcP5
  exact phase5_positive_impossible X C J hW V5 P6 P7 g (fifth a) l7 hG hg
    hX5inner hc5inner hX6 hcP6 hX7 hcP7

#print axioms phase3_three_five_one_low_impossible
end NeutralNineCap.EightBulkPhaseThreeThreeFiveOneObstruction
