import P196.UniformCapGluing.RightPhaseSixtySixPrefix2410Cut
import P196.UniformCapGluing.RightPhaseSixtySixPrefix248FourthCarry
import P196.UniformCapGluing.RightPhaseSixtySixPrefix249Carry

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Under original Right228 and independent widths>=4, the actual phase61 prefix
[2,6,7] with fourth coefficient in1..3 must have fourth coefficient1.
The predecessor physical flow is retained exactly up to its final packaging;
its copied proof and all ten routine supports have zero repeated credit.
The new continuation retains original drop3/drop4 exits and moving68 offset.
The pending phase66/69 endpoints remain explicit imported dependencies.
-/
namespace N76RightPhaseSixtyOnePrefix267FourthOne
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem high_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+k)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+k)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) k=coeff Z 2 := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_high_value f [u] (b::c::T) ([v,v]++Z)
    u a l d v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  have h1 := actual_high_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  have h2 := actual_high_value f [u,u,a] T ([v,v]++Z)
    b c l d v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    bound he
  rw [reverse_exit,reverse_exit] at h0
  rw [reverse_exit] at h1
  exact ⟨h0,h1,h2⟩

private theorem low_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=0) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    lowJointValue a b (exitCarry [u,u] l) ((c+k)/10)=
      (coeff Z 0,coeff Z 1) ∧
    lowJointValue b c (exitCarry [u,u,a] l) k=
      (coeff Z 1,coeff Z 2) := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_low_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 2 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length=0+2 from rfl))
    (by omega) he
  have h1 := actual_low_value f [u,u,a] T ([v,v]++Z)
    b c l d v 3 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length=0+3 from rfl))
    bound he
  rw [reverse_exit] at h0
  exact ⟨h0,h1⟩

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fourth_exit
    (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have row := split_four V hv
  have suffix : V.drop 3=coeff V 3::V.drop 4 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem phase61_fourth_flow
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a61 : coeff (R 61) 0=2) (b61 : coeff (R 61) 1=6)
    (c61 : coeff (R 61) 2=7)
    (d61lower : 1≤coeff (R 61) 3) (d61upper : coeff (R 61) 3≤3) :
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    (K 61=0 ∧ K 62=0 ∧ K 63+K 65=1 ∧
     coeff (R 66) 0=2 ∧ coeff (R 66) 1=4 ∧
     coeff (R 66) 2=8+K 63 ∧
     D 63=2*D 61+E 61+5 ∧
     (D 61=1 → K 63=0) ∧ (D 61=3 → K 63=1)) ∧
    (coeff (R 65) 0=10 ∧ coeff (R 65) 1=11 ∧ coeff (R 65) 2=13+K 63) ∧
    D 62=2*D 61+E 61 ∧ D 63=D 62+5 ∧
    D 64=D 63%10+(D 63+E 63)%10 ∧
    D 65=(D 64+1)%10+6+K 63+K 64 := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let S := fun t : Nat => (R t).drop 3
  let U := fun t : Nat => (R t).drop 4
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (U t).reverse (tableFrame t).highIn
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    exact Nat.le_trans (by decide : 3≤4) (hw p)
  have d61b : 1≤D 61 ∧ D 61≤3 := ⟨d61lower,d61upper⟩
  have e61b : E 61≤1 := actual_suffix_bound R h (61 : Fin 228) 4
  have e62b : E 62≤1 := actual_suffix_bound R h (62 : Fin 228) 4
  have e63b : E 63≤1 := actual_suffix_bound R h (63 : Fin 228) 4
  have e64b : E 64≤1 := actual_suffix_bound R h (64 : Fin 228) 4
  have e65b : E 65≤1 := actual_suffix_bound R h (65 : Fin 228) 4
  have k61b : K 61≤1 := actual_suffix_bound R h (61 : Fin 228) 3
  have k62b : K 62≤1 := actual_suffix_bound R h (62 : Fin 228) 3
  have k63b : K 63≤1 := actual_suffix_bound R h (63 : Fin 228) 3
  have k64b : K 64≤1 := actual_suffix_bound R h (64 : Fin 228) 3
  have k65b : K 65≤1 := actual_suffix_bound R h (65 : Fin 228) 3
  have rel61 : K 61=(D 61+E 61)/10 :=
    fourth_exit (R 61) (hw (61 : Fin 228)) _
  have rel62 : K 62=(D 62+E 62)/10 :=
    fourth_exit (R 62) (hw (62 : Fin 228)) _
  have rel63 : K 63=(D 63+E 63)/10 :=
    fourth_exit (R 63) (hw (63 : Fin 228)) _
  have rel64 : K 64=(D 64+E 64)/10 :=
    fourth_exit (R 64) (hw (64 : Fin 228)) _
  have rel65 : K 65=(D 65+E 65)/10 :=
    fourth_exit (R 65) (hw (65 : Fin 228)) _
  have zero61 : K 61=0 := by omega

  have row61 := split_three (R 61) (hw3 (61 : Fin 228))
  rw [a61,b61,c61] at row61
  change R 61=2::6::7::S 61 at row61
  have edge61 := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at edge61
  rw [row61] at edge61
  have out62 := low_three (tableFrame 61) 4 2 6 7 0 4 8
    (S 61) (R 62) rfl rfl (hw3 (62 : Fin 228)) edge61
  change lowJointValue 2 6 0 ((7+K 61)/10)=
      (coeff (R 62) 0,coeff (R 62) 1) ∧
    lowJointValue 6 7 0 (K 61)=(coeff (R 62) 1,C 62) at out62
  have a62 : coeff (R 62) 0=4 := by
    simpa only [zero61,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out62.1).symm
  have b62 : coeff (R 62) 1=12 := by
    simpa only [zero61,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out62.1).symm
  have c62 : coeff (R 62) 2=14 := by
    simpa only [zero61,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out62.2).symm
  clear edge61 row61 out62

  have four61 := split_four (R 61) (hw (61 : Fin 228))
  rw [a61,b61,c61] at four61
  change R 61=2::6::7::D 61::U 61 at four61
  have full61 := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at full61
  rw [four61] at full61
  have target62 : 5<([8,8]++R (62 : Nat)).length :=
    padded_four_bound 8 (R 62) (hw (62 : Fin 228))
  have pairFourth62 := actual_low_value (tableFrame 61) [4,4,2,6] (U 61)
    ([8,8]++R 62) 7 (D 61) 0 4 8 4 rfl rfl target62 full61
  have fourth62 := congrArg Prod.snd pairFourth62
  change (D 61)%10+(D 61+E 61)%10=D 62 at fourth62
  have remD61 : (D 61)%10=D 61 := Nat.mod_eq_of_lt (by omega)
  have remDE61 : (D 61+E 61)%10=D 61+E 61 := Nat.mod_eq_of_lt (by omega)
  rw [remD61,remDE61] at fourth62
  have d62eq : D 62=2*D 61+E 61 := by omega
  have d62b : 2≤D 62 ∧ D 62≤7 := by omega
  have zero62 : K 62=0 := by omega
  clear full61 four61 pairFourth62 fourth62

  have row62 := split_three (R 62) (hw3 (62 : Fin 228))
  rw [a62,b62,c62] at row62
  change R 62=4::12::14::S 62 at row62
  have edge62 := h 62 (by decide)
  change Accept (rightFrame (tableFrame 62) 0 8 16)
    ([8,8]++R 62) ([16,16]++R 63) at edge62
  rw [row62] at edge62
  have out63 := high_three (tableFrame 62) 8 4 12 14 0 8 16
    (S 62) (R 63) rfl rfl (hw3 (63 : Fin 228)) edge62
  change highPairValue 8 4 0 ((12+(14+K 62)/10)/10)=coeff (R 63) 0 ∧
    highPairValue 4 12 0 ((14+K 62)/10)=coeff (R 63) 1 ∧
    highPairValue 12 14 0 (K 62)=C 63 at out63
  have a63 : coeff (R 63) 0=12 := by
    simpa only [zero62,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.1.symm
  have b63 : coeff (R 63) 1=7 := by
    simpa only [zero62,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.2.1.symm
  have c63 : coeff (R 63) 2=8 := by
    simpa only [zero62,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.2.2.symm
  clear edge62 row62 out63

  have four62 := split_four (R 62) (hw (62 : Fin 228))
  rw [a62,b62,c62] at four62
  change R 62=4::12::14::D 62::U 62 at four62
  have full62 := h 62 (by decide)
  change Accept (rightFrame (tableFrame 62) 0 8 16)
    ([8,8]++R 62) ([16,16]++R 63) at full62
  rw [four62] at full62
  have target63 : 5<([16,16]++R (63 : Nat)).length :=
    padded_four_bound 16 (R 63) (hw (63 : Fin 228))
  have fourth63 := actual_high_value (tableFrame 62) [8,8,4,12] (U 62)
    ([16,16]++R 63) 14 (D 62) 0 8 16 5 rfl rfl target63 full62
  change highPairValue 14 (D 62) 1 (E 62)=D 63 at fourth63
  unfold highPairValue at fourth63
  rw [← rel62,zero62] at fourth63
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at fourth63
  have remD62 : (D 62+1)%10=D 62+1 := Nat.mod_eq_of_lt (by omega)
  rw [remD62] at fourth63
  have d63eq : D 63=D 62+5 := by omega
  have d63b : 7≤D 63 ∧ D 63≤12 := by omega
  clear full62 four62 fourth63

  have row63 := split_three (R 63) (hw3 (63 : Fin 228))
  rw [a63,b63,c63] at row63
  change R 63=12::7::8::S 63 at row63
  have edge63 := h 63 (by decide)
  change Accept (rightFrame (tableFrame 63) 1 7 14)
    ([16,16]++R 63) ([14,14]++R 64) at edge63
  rw [row63] at edge63
  have out64 := low_three (tableFrame 63) 16 12 7 8 1 7 14
    (S 63) (R 64) rfl rfl (hw3 (64 : Fin 228)) edge63
  change lowJointValue 12 7 1 ((8+K 63)/10)=
      (coeff (R 64) 0,coeff (R 64) 1) ∧
    lowJointValue 7 8 1 (K 63)=(coeff (R 64) 1,C 64) at out64
  have q63 : (8+K 63)/10=0 := by omega
  have a64 : coeff (R 64) 0=5 := by
    simpa only [q63,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out64.1).symm
  have b64 : coeff (R 64) 1=15 := by
    simpa only [q63,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out64.1).symm
  have third64 := congrArg Prod.snd out64.2
  change 8+(8+K 63)%10=C 64 at third64
  have remK63 : (8+K 63)%10=8+K 63 := Nat.mod_eq_of_lt (by omega)
  rw [remK63] at third64
  have c64eq : C 64=16+K 63 := by omega
  clear edge63 row63 out64 third64

  have four63 := split_four (R 63) (hw (63 : Fin 228))
  rw [a63,b63,c63] at four63
  change R 63=12::7::8::D 63::U 63 at four63
  have full63 := h 63 (by decide)
  change Accept (rightFrame (tableFrame 63) 1 7 14)
    ([16,16]++R 63) ([14,14]++R 64) at full63
  rw [four63] at full63
  have target64 : 5<([14,14]++R (64 : Nat)).length :=
    padded_four_bound 14 (R 64) (hw (64 : Fin 228))
  have pairFourth64 := actual_low_value (tableFrame 63) [16,16,12,7] (U 63)
    ([14,14]++R 64) 8 (D 63) 1 7 14 4 rfl rfl target64 full63
  have fourth64 := congrArg Prod.snd pairFourth64
  change (D 63)%10+(D 63+E 63)%10=D 64 at fourth64
  clear full63 four63 pairFourth64

  have row64 := split_three (R 64) (hw3 (64 : Fin 228))
  rw [a64,b64] at row64
  change R 64=5::15::C 64::S 64 at row64
  have edge64 := h 64 (by decide)
  change Accept (rightFrame (tableFrame 64) 1 5 10)
    ([14,14]++R 64) ([10,10]++R 65) at edge64
  rw [row64] at edge64
  have out65 := high_three (tableFrame 64) 14 5 15 (C 64) 1 5 10
    (S 64) (R 65) rfl rfl (hw3 (65 : Fin 228)) edge64
  change highPairValue 14 5 1 ((15+(C 64+K 64)/10)/10)=coeff (R 65) 0 ∧
    highPairValue 5 15 1 ((C 64+K 64)/10)=coeff (R 65) 1 ∧
    highPairValue 15 (C 64) 0 (K 64)=C 65 at out65
  have q64 : (C 64+K 64)/10=1 := by omega
  have a65 : coeff (R 65) 0=10 := by
    simpa only [q64,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.1.symm
  have b65 : coeff (R 65) 1=11 := by
    simpa only [q64,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.2.1.symm
  have third65 := out65.2.2
  unfold highPairValue at third65
  simp only [Nat.reduceAdd,Nat.reduceDiv,q64,Nat.reduceMod] at third65
  have remC64 : (C 64+1)%10=7+K 63 := by omega
  rw [remC64] at third65
  have c65eq : C 65=13+K 63 := by omega
  clear edge64 row64 out65 third65

  have four64 := split_four (R 64) (hw (64 : Fin 228))
  rw [a64,b64] at four64
  change R 64=5::15::C 64::D 64::U 64 at four64
  have full64 := h 64 (by decide)
  change Accept (rightFrame (tableFrame 64) 1 5 10)
    ([14,14]++R 64) ([10,10]++R 65) at full64
  rw [four64] at full64
  have target65 : 5<([10,10]++R (65 : Nat)).length :=
    padded_four_bound 10 (R 65) (hw (65 : Fin 228))
  have fourth65 := actual_high_value (tableFrame 64) [14,14,5,15] (U 64)
    ([10,10]++R 65) (C 64) (D 64) 1 5 10 5 rfl rfl target65 full64
  change highPairValue (C 64) (D 64) 1 (E 64)=D 65 at fourth65
  unfold highPairValue at fourth65
  have qC64 : (C 64+1)/10=1 := by omega
  rw [qC64,← rel64] at fourth65
  have remCK64 : (C 64+K 64)%10=6+K 63+K 64 := by omega
  rw [remCK64] at fourth65
  clear full64 four64

  have row65 := split_three (R 65) (hw3 (65 : Fin 228))
  rw [a65,b65] at row65
  change R 65=10::11::C 65::S 65 at row65
  have edge65 := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65
  rw [row65] at edge65
  have out66 := low_three (tableFrame 65) 10 10 11 (C 65) 1 1 2
    (S 65) (R 66) rfl rfl (hw3 (66 : Fin 228)) edge65
  change lowJointValue 10 11 1 ((C 65+K 65)/10)=
      (coeff (R 66) 0,coeff (R 66) 1) ∧
    lowJointValue 11 (C 65) 1 (K 65)=(coeff (R 66) 1,C 66) at out66
  have q65 : (C 65+K 65)/10=1 := by omega
  have a66 : coeff (R 66) 0=2 := by
    simpa only [q65,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out66.1).symm
  have b66 : coeff (R 66) 1=4 := by
    simpa only [q65,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out66.1).symm
  have third66 := congrArg Prod.snd out66.2
  change (C 65+1)%10+(C 65+K 65)%10=C 66 at third66
  have rem65a : (C 65+1)%10=4+K 63 := by omega
  have rem65b : (C 65+K 65)%10=3+K 63+K 65 := by omega
  rw [rem65a,rem65b] at third66
  have c66eq : C 66=7+2*K 63+K 65 := by omega
  clear edge65 row65 out66 third66

  have notBoth : ¬(K 63=1 ∧ K 65=1) := by
    intro both
    have c66ten : coeff (R 66) 2=10 := by
      change C 66=10
      omega
    exact N76RightPhaseSixtySixPrefix2410Cut.right228_phase66_prefix2410_impossible
      R h hw3 a66 b66 c66ten
  have upperSum : K 63+K 65≤1 := by omega
  have zero63_forces_one65 (zero63 : K 63=0) : K 65=1 := by
    have d63small : D 63+E 63≤9 := by omega
    have remD63 : (D 63)%10=D 63 := Nat.mod_eq_of_lt (by omega)
    have remDE63 : (D 63+E 63)%10=D 63+E 63 := Nat.mod_eq_of_lt (by omega)
    have d64eq := fourth64
    rw [remD63,remDE63] at d64eq
    have d64range : 14≤D 64 ∧ D 64≤18 := by omega
    have one64 : K 64=1 := by omega
    have remD64 : (D 64+1)%10+9=D 64 := by omega
    have d65range : 12≤D 65 ∧ D 65≤16 := by omega
    omega
  have sumCarry : K 63+K 65=1 := by
    have split63 : K 63=0 ∨ K 63=1 := by omega
    rcases split63 with zero63|one63
    · have one65 := zero63_forces_one65 zero63
      omega
    · omega
  have d61one (one61 : D 61=1) : K 63=0 := by omega
  have d61three (three61 : D 61=3) : K 63=1 := by omega
  have original : K 61=0 ∧ K 62=0 ∧ K 63+K 65=1 ∧
      coeff (R 66) 0=2 ∧ coeff (R 66) 1=4 ∧ C 66=8+K 63 ∧
      D 63=2*D 61+E 61+5 ∧ (D 61=1 → K 63=0) ∧ (D 61=3 → K 63=1) :=
    ⟨zero61,zero62,sumCarry,a66,b66,by omega,by omega,d61one,d61three⟩
  have d65eq : D 65=(D 64+1)%10+6+K 63+K 64 := by omega
  change (K 61=0 ∧ K 62=0 ∧ K 63+K 65=1 ∧
      coeff (R 66) 0=2 ∧ coeff (R 66) 1=4 ∧ C 66=8+K 63 ∧
      D 63=2*D 61+E 61+5 ∧ (D 61=1 → K 63=0) ∧ (D 61=3 → K 63=1)) ∧
    (coeff (R 65) 0=10 ∧ coeff (R 65) 1=11 ∧ C 65=13+K 63) ∧
    D 62=2*D 61+E 61 ∧ D 63=D 62+5 ∧
    D 64=D 63%10+(D 63+E 63)%10 ∧
    D 65=(D 64+1)%10+6+K 63+K 64
  exact ⟨original,⟨a65,b65,c65eq⟩,d62eq,d63eq,fourth64.symm,d65eq⟩

private theorem carry_zero_of_not_one
    (k : Nat) (hk : k≤1) (hn : k≠1) : k=0 := by
  omega

private theorem thirteen_carry_quotient
    (c k : Nat) (hc : c=13+k) (hk : k≤1) : (c+1)/10=1 := by
  omega

private theorem positive_fourth_carry63_one
    (d61 d62 d63 d64 d65 d66 e61 e63 e64 e65 k63 k64 k65 : Nat)
    (d61lo : 1≤d61) (d61hi : d61≤3) (notOne : d61≠1)
    (e61b : e61≤1) (e63b : e63≤1) (e64b : e64≤1) (e65b : e65≤1)
    (k63b : k63≤1) (k64b : k64≤1) (k65b : k65≤1)
    (rel63 : k63=(d63+e63)/10)
    (rel64 : k64=(d64+e64)/10)
    (rel65 : k65=(d65+e65)/10)
    (sumCarry : k63+k65=1)
    (out62 : d62=2*d61+e61) (out63 : d63=d62+5)
    (out64 : d64=d63%10+(d63+e63)%10)
    (out65 : d65=(d64+1)%10+6+k63+k64)
    (out66 : d66=(d65+1)%10+(d65+e65)%10)
    (options66 : k63=0 →
      (d66=1 ∨ d66=2 ∨ d66=3 ∨ d66=6 ∨ d66=7 ∨ d66=8 ∨
       d66=10 ∨ d66=11 ∨ d66=12 ∨ d66=15 ∨ d66=16 ∨ d66=17)) :
    d61=2 ∧ k63=1 := by
  have cases61 : d61=2 ∨ d61=3 := by omega
  rcases cases61 with two61|three61
  · refine ⟨two61,?_⟩
    by_cases one63 : k63=1
    · exact one63
    · have zero63 : k63=0 := carry_zero_of_not_one k63 k63b one63
      have nine63 : d63=9 := by omega
      have zeroE63 : e63=0 := by omega
      have eighteen64 : d64=18 := by
        simpa only [nine63,zeroE63,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd]
          using out64
      have one64 : k64=1 := by omega
      have sixteen65 : d65=16 := by
        simpa only [eighteen64,zero63,one64,Nat.reduceAdd,Nat.reduceMod]
          using out65
      have remE65 : (16+e65)%10=6+e65 := by omega
      have range66 : d66=13 ∨ d66=14 := by
        have step := out66
        rw [sixteen65] at step
        simp only [Nat.reduceAdd,Nat.reduceMod,remE65] at step
        omega
      have options := options66 zero63
      omega
  · have range63 : 11≤d63 ∧ d63≤12 := by omega
    have one63 : k63=1 := by omega
    have rem63 : d63%10+10=d63 := by omega
    have remE63 : (d63+e63)%10+10=d63+e63 := by omega
    have range64 : 2≤d64 ∧ d64≤5 := by omega
    have zero64 : k64=0 := by omega
    have rem64 : (d64+1)%10=d64+1 := Nat.mod_eq_of_lt (by omega)
    have range65 : 10≤d65 ∧ d65≤13 := by omega
    have one65 : k65=1 := by omega
    omega

private theorem one63_fourth_strip
    (d62 d63 d64 d65 d66 d67 e61 e63 e64 e65 e66 e67 k64 : Nat)
    (e61b : e61≤1) (e63b : e63≤1) (e64b : e64≤1)
    (e65b : e65≤1) (e66b : e66≤1) (e67b : e67≤1) (k64b : k64≤1)
    (rel63 : (d63+e63)/10=1)
    (rel64 : k64=(d64+e64)/10)
    (rel65 : (d65+e65)/10=0)
    (rel66 : (d66+e66)/10=1)
    (rel67 : (d67+e67)/10=1)
    (out62 : d62=4+e61) (out63 : d63=d62+5)
    (out64 : d64=d63%10+(d63+e63)%10)
    (out65 : d65=(d64+1)%10+7+k64)
    (out66 : d66=(d65+1)%10+(d65+e65)%10)
    (out67 : d67=d66%10) :
    d66=9 ∧ e66=1 ∧ d67=9 ∧ e67=1 := by
  have excludeLarge (lower66 : 15≤d66) (upper66 : d66≤18) : False := by
    have rem66 : d66%10+10=d66 := by omega
    have upper67 : d67≤8 := by omega
    omega
  have cases63 : d63=9 ∨ d63=10 := by omega
  rcases cases63 with nine63|ten63
  · have oneE63 : e63=1 := by omega
    have nine64 : d64=9 := by
      simpa only [nine63,oneE63,Nat.reduceAdd,Nat.reduceMod] using out64
    have range65 : d65=7 ∨ d65=8 := by
      have step := out65
      rw [nine64] at step
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at step
      omega
    have rem65a : (d65+1)%10=d65+1 := Nat.mod_eq_of_lt (by omega)
    have rem65b : (d65+e65)%10=d65+e65 := Nat.mod_eq_of_lt (by omega)
    have lower66 : 15≤d66 := by omega
    have upper66 : d66≤18 := by omega
    exact False.elim (excludeLarge lower66 upper66)
  · have remE63 : (10+e63)%10=e63 := by omega
    have equal64 : d64=e63 := by
      simpa only [ten63,Nat.reduceMod,remE63,Nat.zero_add] using out64
    have zero64 : k64=0 := by omega
    have rem64 : (d64+1)%10=d64+1 := Nat.mod_eq_of_lt (by omega)
    have equal65 : d65=8+e63 := by omega
    have casesE63 : e63=0 ∨ e63=1 := by omega
    rcases casesE63 with zeroE63|oneE63
    · have eight65 : d65=8 := by omega
      have remE65 : (8+e65)%10=8+e65 := Nat.mod_eq_of_lt (by omega)
      have range66 : d66=17 ∨ d66=18 := by
        have step := out66
        rw [eight65] at step
        simp only [Nat.reduceAdd,Nat.reduceMod,remE65] at step
        omega
      exact False.elim (excludeLarge (by omega) (by omega))
    · have nine65 : d65=9 := by omega
      have zeroE65 : e65=0 := by omega
      have nine66 : d66=9 := by
        simpa only [nine65,zeroE65,Nat.reduceAdd,Nat.reduceMod] using out66
      have oneE66 : e66=1 := by omega
      have nine67 : d67=9 := by
        simpa only [nine66,Nat.reduceMod] using out67
      have oneE67 : e67=1 := by omega
      exact ⟨nine66,oneE66,nine67,oneE67⟩

theorem right228_phase61_prefix267_fourth_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a61 : coeff (R 61) 0=2) (b61 : coeff (R 61) 1=6)
    (c61 : coeff (R 61) 2=7)
    (d61lower : 1≤coeff (R 61) 3) (d61upper : coeff (R 61) 3≤3) :
    coeff (R 61) 3=1 := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let U := fun t : Nat => (R t).drop 4
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  let E := fun t : Nat =>
    exitCarry (U t).reverse (tableFrame t).highIn
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  change D 61=1
  by_cases one61 : D 61=1
  · exact one61
  · have flow := phase61_fourth_flow R h hw a61 b61 c61 d61lower d61upper
    rcases flow with ⟨base,prefix65,d62eq,d63eq,d64eq,d65eq⟩
    rcases base with ⟨_,_,sumCarry,a66,b66,c66eq,_,_,_⟩
    rcases prefix65 with ⟨a65,b65,c65eq⟩
    change C 66=8+K 63 at c66eq
    change C 65=13+K 63 at c65eq
    change K 63+K 65=1 at sumCarry
    change D 62=2*D 61+E 61 at d62eq
    change D 63=D 62+5 at d63eq
    change D 64=D 63%10+(D 63+E 63)%10 at d64eq
    change D 65=(D 64+1)%10+6+K 63+K 64 at d65eq
    have e61b : E 61≤1 := actual_suffix_bound R h (61 : Fin 228) 4
    have e63b : E 63≤1 := actual_suffix_bound R h (63 : Fin 228) 4
    have e64b : E 64≤1 := actual_suffix_bound R h (64 : Fin 228) 4
    have e65b : E 65≤1 := actual_suffix_bound R h (65 : Fin 228) 4
    have e66b : E 66≤1 := actual_suffix_bound R h (66 : Fin 228) 4
    have e67b : E 67≤1 := actual_suffix_bound R h (67 : Fin 228) 4
    have e68b : E 68≤1 := actual_suffix_bound R h (68 : Fin 228) 4
    have k63b : K 63≤1 := actual_suffix_bound R h (63 : Fin 228) 3
    have k64b : K 64≤1 := actual_suffix_bound R h (64 : Fin 228) 3
    have k65b : K 65≤1 := actual_suffix_bound R h (65 : Fin 228) 3
    have rel63 : K 63=(D 63+E 63)/10 :=
      fourth_exit (R 63) (hw (63 : Fin 228)) (tableFrame 63).highIn
    have rel64 : K 64=(D 64+E 64)/10 :=
      fourth_exit (R 64) (hw (64 : Fin 228)) (tableFrame 64).highIn
    have rel65 : K 65=(D 65+E 65)/10 :=
      fourth_exit (R 65) (hw (65 : Fin 228)) (tableFrame 65).highIn
    have rel66 : K 66=(D 66+E 66)/10 :=
      fourth_exit (R 66) (hw (66 : Fin 228)) (tableFrame 66).highIn
    have rel67 : K 67=(D 67+E 67)/10 :=
      fourth_exit (R 67) (hw (67 : Fin 228)) (tableFrame 67).highIn
    have rel68 : K 68=(D 68+E 68)/10 :=
      fourth_exit (R 68) (hw (68 : Fin 228)) (tableFrame 68).highIn

    have four65 := split_four (R 65) (hw (65 : Fin 228))
    rw [a65,b65] at four65
    change R 65=10::11::C 65::D 65::U 65 at four65
    have full65 := h 65 (by decide)
    change Accept (rightFrame (tableFrame 65) 1 1 2)
      ([10,10]++R 65) ([2,2]++R 66) at full65
    rw [four65] at full65
    have target66 : 5<([2,2]++R (66 : Nat)).length :=
      padded_four_bound 2 (R 66) (hw (66 : Fin 228))
    have pairFourth66 := actual_low_value (tableFrame 65) [10,10,10,11] (U 65)
      ([2,2]++R 66) (C 65) (D 65) 1 1 2 4 rfl rfl target66 full65
    have fourth66 := congrArg Prod.snd pairFourth66
    change (D 65+(C 65+1)/10)%10+(D 65+E 65)%10=D 66 at fourth66
    have qC65 : (C 65+1)/10=1 :=
      thirteen_carry_quotient (C 65) (K 63) c65eq k63b
    rw [qC65] at fourth66
    have d66eq : D 66=(D 65+1)%10+(D 65+E 65)%10 := fourth66.symm
    clear full65 four65 pairFourth66 fourth66
    have options66 (zero63 : K 63=0) :
        D 66=1 ∨ D 66=2 ∨ D 66=3 ∨ D 66=6 ∨ D 66=7 ∨ D 66=8 ∨
        D 66=10 ∨ D 66=11 ∨ D 66=12 ∨ D 66=15 ∨ D 66=16 ∨ D 66=17 := by
      have c66eight : coeff (R 66) 2=8 := by
        change C 66=8
        simpa only [zero63,Nat.add_zero] using c66eq
      have options := N76RightPhaseSixtySixPrefix248FourthCarry.right228_phase66_prefix248_fourth_carry_options
        R h hw a66 b66 c66eight
      rcases options with ⟨_,_,_,_,_,_,last⟩
      exact last
    have first := positive_fourth_carry63_one
      (D 61) (D 62) (D 63) (D 64) (D 65) (D 66)
      (E 61) (E 63) (E 64) (E 65) (K 63) (K 64) (K 65)
      d61lower d61upper one61 e61b e63b e64b e65b k63b k64b k65b
      rel63 rel64 rel65 sumCarry d62eq d63eq d64eq d65eq d66eq options66
    rcases first with ⟨two61,one63⟩
    have zero65 : K 65=0 := by
      have eqAdd : 1+K 65=1+0 := by
        simpa only [one63,Nat.add_zero] using sumCarry
      exact Nat.add_left_cancel eqAdd
    have c66nine : coeff (R 66) 2=9 := by
      change C 66=9
      simpa only [one63,Nat.reduceAdd] using c66eq
    have branch := N76RightPhaseSixtySixPrefix249Carry.right228_phase66_prefix249_actual_carries
      R h hw3 a66 b66 c66nine
    rcases branch with ⟨one66,one67,prefix67,prefix68,prefix69⟩
    change K 66=1 at one66
    change K 67=1 at one67
    rcases prefix67 with ⟨a67,b67,c67⟩
    rcases prefix68 with ⟨a68,b68,c68⟩

    have four66 := split_four (R 66) (hw (66 : Fin 228))
    rw [a66,b66,c66nine] at four66
    change R 66=2::4::9::D 66::U 66 at four66
    have full66 := h 66 (by decide)
    change Accept (rightFrame (tableFrame 66) 0 2 4)
      ([2,2]++R 66) ([4,4]++R 67) at full66
    rw [four66] at full66
    have target67 : 5<([4,4]++R (67 : Nat)).length :=
      padded_four_bound 4 (R 67) (hw (67 : Fin 228))
    have fourth67 := actual_high_value (tableFrame 66) [2,2,2,4] (U 66)
      ([4,4]++R 67) 9 (D 66) 0 2 4 5 rfl rfl target67 full66
    change highPairValue 9 (D 66) 0 (E 66)=D 67 at fourth67
    unfold highPairValue at fourth67
    rw [← rel66,one66] at fourth67
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at fourth67
    have d67eq : D 67=(D 66)%10 := fourth67.symm
    clear full66 four66 fourth67
    have d62strip : D 62=4+E 61 := by
      simpa only [two61,Nat.reduceMul] using d62eq
    have d65strip : D 65=(D 64+1)%10+7+K 64 := by
      rw [one63,Nat.add_assoc ((D 64+1)%10) 6 1] at d65eq
      exact d65eq
    have strip := one63_fourth_strip
      (D 62) (D 63) (D 64) (D 65) (D 66) (D 67)
      (E 61) (E 63) (E 64) (E 65) (E 66) (E 67) (K 64)
      e61b e63b e64b e65b e66b e67b k64b
      (rel63.symm.trans one63) rel64 (rel65.symm.trans zero65)
      (rel66.symm.trans one66) (rel67.symm.trans one67)
      d62strip d63eq d64eq d65strip d66eq d67eq
    rcases strip with ⟨nine66,oneE66,nine67,oneE67⟩

    have four67 := split_four (R 67) (hw (67 : Fin 228))
    rw [a67,b67,c67] at four67
    change R 67=4::6::14::D 67::U 67 at four67
    have full67 := h 67 (by decide)
    change Accept (rightFrame (tableFrame 67) 0 4 8)
      ([4,4]++R 67) ([8,8]++R 68) at full67
    rw [four67] at full67
    have target68 : 5<([8,8]++R (68 : Nat)).length :=
      padded_four_bound 8 (R 68) (hw (68 : Fin 228))
    have pairFourth68 := actual_low_value (tableFrame 67) [4,4,4,6] (U 67)
      ([8,8]++R 68) 14 (D 67) 0 4 8 4 rfl rfl target68 full67
    have fourth68 := congrArg Prod.snd pairFourth68
    change (D 67+1)%10+(D 67+E 67)%10=D 68 at fourth68
    have zeroD68 : D 68=0 := by
      simpa only [nine67,oneE67,Nat.reduceAdd,Nat.reduceMod] using fourth68.symm
    have small68 : D 68+E 68<10 := by
      rw [zeroD68,Nat.zero_add]
      exact Nat.lt_of_le_of_lt e68b (by decide : 1<10)
    have zeroK68 : K 68=0 := rel68.trans (Nat.div_eq_of_lt small68)
    clear full67 four67 pairFourth68 fourth68

    have four68 := split_four (R 68) (hw (68 : Fin 228))
    rw [a68,b68,c68] at four68
    change R 68=8::13::9::D 68::U 68 at four68
    have full68 := h 68 (by decide)
    change Accept (rightFrame (tableFrame 68) 0 8 16)
      ([8,8]++R 68) ([16,16]++R 69) at full68
    rw [four68] at full68
    have target69 : 5<([16,16]++R (69 : Nat)).length :=
      padded_four_bound 16 (R 69) (hw (69 : Fin 228))
    have third69 := actual_high_value (tableFrame 68) [8,8,8,13] (U 68)
      ([16,16]++R 69) 9 (D 68) 0 8 16 4 rfl rfl
        (Nat.lt_trans (by decide : 4<5) target69) full68
    change highPairValue 9 (D 68) 1 (E 68)=C 69 at third69
    unfold highPairValue at third69
    rw [← rel68,zeroK68,zeroD68] at third69
    have c69 : coeff (R 69) 2=10 := by
      change C 69=10
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using third69.symm
    have b69 : coeff (R 69) 1=3 := by
      change coeff (R 69) 1=3
      have selected : coeff (R 69) 1=3+K 68 := prefix69.2
      simpa only [zeroK68,Nat.add_zero] using selected
    exact False.elim (N76RightPhaseSixtySixPrefix249Carry.right228_phase69_prefix12310_impossible
      R h hw3 prefix69.1 b69 c69)

theorem right228_phase61_prefix267_small_fourth_forced_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a61 : coeff (R 61) 0=2) (b61 : coeff (R 61) 1=6)
    (c61 : coeff (R 61) 2=7)
    (d61lower : 1≤coeff (R 61) 3) (d61upper : coeff (R 61) 3≤3) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    coeff (R 61) 3=1 ∧ K 61=0 ∧ K 62=0 ∧ K 63=0 ∧ K 65=1 ∧ K 67=1 ∧
    (coeff (R 66) 0=2 ∧ coeff (R 66) 1=4 ∧ coeff (R 66) 2=8) := by
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  have one61 := right228_phase61_prefix267_fourth_one
    R h hw a61 b61 c61 d61lower d61upper
  rcases phase61_fourth_flow R h hw a61 b61 c61 d61lower d61upper with
    ⟨base,_,_,_,_,_⟩
  rcases base with ⟨zero61,zero62,sumCarry,a66,b66,c66,_,firstCase,_⟩
  have zero63 : K 63=0 := firstCase one61
  have one65 : K 65=1 := by
    change K 63+K 65=1 at sumCarry
    simpa only [zero63,Nat.zero_add] using sumCarry
  have c66eight : coeff (R 66) 2=8 := by
    have third : coeff (R 66) 2=8+K 63 := c66
    simpa only [zero63,Nat.add_zero] using third
  have one67 : K 67=1 :=
    (N76RightPhaseSixtySixPrefix248FourthCarry.right228_phase66_prefix248_fourth_carry_options
      R h hw a66 b66 c66eight).1
  exact ⟨one61,zero61,zero62,zero63,one65,one67,⟨a66,b66,c66eight⟩⟩

end N76RightPhaseSixtyOnePrefix267FourthOne

#print axioms N76RightPhaseSixtyOnePrefix267FourthOne.right228_phase61_prefix267_fourth_one
#print axioms N76RightPhaseSixtyOnePrefix267FourthOne.right228_phase61_prefix267_small_fourth_forced_carries
