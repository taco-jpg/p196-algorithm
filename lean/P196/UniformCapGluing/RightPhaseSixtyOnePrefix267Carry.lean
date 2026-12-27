import P196.UniformCapGluing.RightPhaseSixtySixPrefix2410Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original phase61 [2,6,7] with actual fourth coefficient between1 and3
forces complementary original drop3 carries at63 and65.
Every fourth-column projection uses the same actual suffix and its inlet.
The source66 obstruction and routine copied supports have zero repeated credit.
-/
namespace N76RightPhaseSixtyOnePrefix267Carry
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

theorem right228_phase61_prefix267_small_fourth_actual_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a61 : coeff (R 61) 0=2) (b61 : coeff (R 61) 1=6)
    (c61 : coeff (R 61) 2=7)
    (d61lower : 1≤coeff (R 61) 3) (d61upper : coeff (R 61) 3≤3) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    K 61=0 ∧ K 62=0 ∧ K 63+K 65=1 ∧
    coeff (R 66) 0=2 ∧ coeff (R 66) 1=4 ∧
    coeff (R 66) 2=8+K 63 ∧
    coeff (R 63) 3=2*coeff (R 61) 3+E 61+5 ∧
    (coeff (R 61) 3=1 → K 63=0) ∧
    (coeff (R 61) 3=3 → K 63=1) := by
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
  change K 61=0 ∧ K 62=0 ∧ K 63+K 65=1 ∧
    coeff (R 66) 0=2 ∧ coeff (R 66) 1=4 ∧ C 66=8+K 63 ∧
    D 63=2*D 61+E 61+5 ∧ (D 61=1 → K 63=0) ∧ (D 61=3 → K 63=1)
  exact ⟨zero61,zero62,sumCarry,a66,b66,by omega,by omega,d61one,d61three⟩

end N76RightPhaseSixtyOnePrefix267Carry

#print axioms N76RightPhaseSixtyOnePrefix267Carry.right228_phase61_prefix267_small_fourth_actual_carries
