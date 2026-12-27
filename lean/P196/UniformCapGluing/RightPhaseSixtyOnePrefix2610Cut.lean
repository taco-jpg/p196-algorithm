import P196.UniformCapGluing.RightPhaseSixtyOnePrefix26ThirdCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual original61 prefix [2,6,10] cannot continue through the true
moving68 collar. Its zero65 quotient branch reaches actual66 [2,7] with
third9 or15..18; the one65 branch reaches the accepted forbidden pair[2,8].
The separate actual66 endpoint retains the original correlated suffix exits.
All row widths are independent lower bounds. No finite-width cap is assumed.
Ten routine support copies and the exact accepted moving68 proof tail receive
zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyOnePrefix2610Cut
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem phase68_head_nine_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a68 : (A (68 : Fin 228) : Nat)=9) : False := by
  have e68 := h (68 : Fin 228)
  change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
  rcases e68 with ⟨e,k,he,hk,_hm,hs⟩
  have b68bound : (B (68 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 68).isLt
  have inner : (e+k)/10≤1 := by omega
  have q68 : ((B 68 : Nat)+(e+k)/10)/10=0 ∨
      ((B 68 : Nat)+(e+k)/10)/10=1 := by omega
  rcases q68 with q|q <;> simp [localStep,a68,q] at hs

private theorem high66_third_strip
    (c k y : Nat) (hk : k≤1)
    (hc : c=9 ∨ (15≤c ∧ c≤18))
    (step : highPairValue 7 c 0 k=y) :
    13≤y ∧ y≤17 := by
  rcases hc with rfl|hc
  · have ks : k=0 ∨ k=1 := by omega
    rcases ks with rfl|rfl <;>
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at step <;>
      omega
  · have q : (c+k)/10=1 := by omega
    have value : c%10+8=y := by
      simpa only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using step
    omega

private theorem third65_ten_predecessor_options
    (c k y : Nat) (hc : 8≤c ∧ c≤11) (hk : k≤1)
    (step : highPairValue 17 c 0 k=y) :
    y=7 ∨ y=8 ∨ y=9 ∨ y=10 ∨ y=16 := by
  have cs : c=8 ∨ c=9 ∨ c=10 ∨ c=11 := by omega
  have ks : k=0 ∨ k=1 := by omega
  rcases cs with rfl|rfl|rfl|rfl <;> rcases ks with rfl|rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at step <;>
    omega

private theorem third66_zero_quotient_options
    (c k y : Nat) (hk : k≤1)
    (hc : c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=16)
    (q : (c+k)/10=0)
    (step : (c+1)%10+(c+k)%10=y) :
    y=9 ∨ (15≤y ∧ y≤18) := by
  have ks : k=0 ∨ k=1 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> rcases ks with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at q step <;>
    omega

/-- This actual third strip forces the forbidden original moving68 head9. -/
theorem right228_phase66_prefix27_third_nine_fifteen_eighteen_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=7)
    (c66 : coeff (R 66) 2=9 ∨
      (15≤coeff (R 66) 2 ∧ coeff (R 66) 2≤18)) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change C 66=9 ∨ (15≤C 66 ∧ C 66≤18) at c66
  have k66b : K 66≤1 := actual_suffix_bound R h (66 : Fin 228) 3
  have k67b : K 67≤1 := actual_suffix_bound R h (67 : Fin 228) 3
  have q66b : (C 66+K 66)/10≤1 := by omega
  have outer66 : (7+(C 66+K 66)/10)/10=0 := by omega
  have row66 := split_three (R 66) (hw (66 : Fin 228))
  rw [a66,b66] at row66
  change R 66=2::7::C 66::S 66 at row66
  have edge66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66
  rw [row66] at edge66
  have out67 := high_three (tableFrame 66) 2 2 7 (C 66) 0 2 4
    (S 66) (R 67) rfl rfl (hw (67 : Fin 228)) edge66
  change highPairValue 2 2 0 ((7+(C 66+K 66)/10)/10)=coeff (R 67) 0 ∧
    highPairValue 2 7 0 ((C 66+K 66)/10)=coeff (R 67) 1 ∧
    highPairValue 7 (C 66) 0 (K 66)=C 67 at out67
  have a67 : coeff (R 67) 0=4 := by
    simpa only [outer66,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.1.symm
  have b67 : coeff (R 67) 1=9 := by
    simpa only [highPairValue,outer66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.2.1.symm
  have c67 : 13≤C 67 ∧ C 67≤17 :=
    high66_third_strip (C 66) (K 66) (C 67) k66b c66 out67.2.2
  have q67 : (C 67+K 67)/10=1 := by omega
  clear edge66 row66 out67

  have row67 := split_three (R 67) (hw (67 : Fin 228))
  rw [a67,b67] at row67
  change R 67=4::9::C 67::S 67 at row67
  have edge67 := h 67 (by decide)
  change Accept (rightFrame (tableFrame 67) 0 4 8)
    ([4,4]++R 67) ([8,8]++R 68) at edge67
  rw [row67] at edge67
  have out68 := low_three (tableFrame 67) 4 4 9 (C 67) 0 4 8
    (S 67) (R 68) rfl rfl (hw (68 : Fin 228)) edge67
  have first68 := congrArg Prod.fst out68.1
  change (4%10+(4+(9+(C 67+K 67)/10)/10)%10)=coeff (R 68) 0 at first68
  have a68 : coeff (R 68) 0=9 := by
    simpa only [q67,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first68.symm
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have cap68 : (capA 0 R ret (68 : Fin 228) : Nat)=9 := by
    change (R 68).headD 0=9
    simpa only [coeff_zero] using a68
  exact phase68_head_nine_impossible (capA 0 R ret) (capB 0 R ret) orbit cap68

/-- Original phase61 [2,6,10] has no returning physical continuation. -/
theorem right228_phase61_prefix2610_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a61 : coeff (R 61) 0=2) (b61 : coeff (R 61) 1=6)
    (c61 : coeff (R 61) 2=10) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change C 61=10 at c61
  have k61b : K 61≤1 := actual_suffix_bound R h (61 : Fin 228) 3
  have k62b : K 62≤1 := actual_suffix_bound R h (62 : Fin 228) 3
  have k63b : K 63≤1 := actual_suffix_bound R h (63 : Fin 228) 3
  have k64b : K 64≤1 := actual_suffix_bound R h (64 : Fin 228) 3
  have k65b : K 65≤1 := actual_suffix_bound R h (65 : Fin 228) 3
  have q61 : (C 61+K 61)/10=1 := by omega
  have row61 := split_three (R 61) (hw (61 : Fin 228))
  rw [a61,b61] at row61
  change R 61=2::6::C 61::S 61 at row61
  have edge61 := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at edge61
  rw [row61] at edge61
  have out62 := low_three (tableFrame 61) 4 2 6 (C 61) 0 4 8
    (S 61) (R 62) rfl rfl (hw (62 : Fin 228)) edge61
  change lowJointValue 2 6 0 ((C 61+K 61)/10)=
      (coeff (R 62) 0,coeff (R 62) 1) ∧
    lowJointValue 6 (C 61) 0 (K 61)=(coeff (R 62) 1,C 62) at out62
  have a62 : coeff (R 62) 0=4 := by
    simpa only [q61,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out62.1).symm
  have b62 : coeff (R 62) 1=13 := by
    simpa only [q61,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out62.1).symm
  have third62 := congrArg Prod.snd out62.2
  change C 61%10+(C 61+K 61)%10=C 62 at third62
  have c62 : C 62=K 61 := by omega
  clear row61 edge61 out62 third62

  have q62 : (C 62+K 62)/10=0 := by omega
  have outer62 : (13+(C 62+K 62)/10)/10=1 := by omega
  have row62 := split_three (R 62) (hw (62 : Fin 228))
  rw [a62,b62] at row62
  change R 62=4::13::C 62::S 62 at row62
  have edge62 := h 62 (by decide)
  change Accept (rightFrame (tableFrame 62) 0 8 16)
    ([8,8]++R 62) ([16,16]++R 63) at edge62
  rw [row62] at edge62
  have out63 := high_three (tableFrame 62) 8 4 13 (C 62) 0 8 16
    (S 62) (R 63) rfl rfl (hw (63 : Fin 228)) edge62
  change highPairValue 8 4 0 ((13+(C 62+K 62)/10)/10)=coeff (R 63) 0 ∧
    highPairValue 4 13 0 ((C 62+K 62)/10)=coeff (R 63) 1 ∧
    highPairValue 13 (C 62) 0 (K 62)=C 63 at out63
  have a63 : coeff (R 63) 0=12 := by
    simpa only [outer62,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.1.symm
  have b63 : coeff (R 63) 1=8 := by
    simpa only [q62,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.2.1.symm
  have third63 : (C 62+1)%10+3=C 63 := by
    simpa only [highPairValue,q62,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.2.2
  have c63 : C 63=4+K 61 := by omega
  clear row62 edge62 out63 third63

  have q63 : (C 63+K 63)/10=0 := by omega
  have row63 := split_three (R 63) (hw (63 : Fin 228))
  rw [a63,b63] at row63
  change R 63=12::8::C 63::S 63 at row63
  have edge63 := h 63 (by decide)
  change Accept (rightFrame (tableFrame 63) 1 7 14)
    ([16,16]++R 63) ([14,14]++R 64) at edge63
  rw [row63] at edge63
  have out64 := low_three (tableFrame 63) 16 12 8 (C 63) 1 7 14
    (S 63) (R 64) rfl rfl (hw (64 : Fin 228)) edge63
  change lowJointValue 12 8 1 ((C 63+K 63)/10)=
      (coeff (R 64) 0,coeff (R 64) 1) ∧
    lowJointValue 8 (C 63) 1 (K 63)=(coeff (R 64) 1,C 64) at out64
  have a64 : coeff (R 64) 0=5 := by
    simpa only [q63,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out64.1).symm
  have b64 : coeff (R 64) 1=17 := by
    simpa only [q63,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out64.1).symm
  have third64 := congrArg Prod.snd out64.2
  change C 63%10+(C 63+K 63)%10=C 64 at third64
  have c64 : C 64=8+2*K 61+K 63 := by omega
  have c64bounds : 8≤C 64 ∧ C 64≤11 := by omega
  clear row63 edge63 out64 third64

  have q64b : (C 64+K 64)/10≤1 := by omega
  have outer64 : (17+(C 64+K 64)/10)/10=1 := by omega
  have row64 := split_three (R 64) (hw (64 : Fin 228))
  rw [a64,b64] at row64
  change R 64=5::17::C 64::S 64 at row64
  have edge64 := h 64 (by decide)
  change Accept (rightFrame (tableFrame 64) 1 5 10)
    ([14,14]++R 64) ([10,10]++R 65) at edge64
  rw [row64] at edge64
  have out65 := high_three (tableFrame 64) 14 5 17 (C 64) 1 5 10
    (S 64) (R 65) rfl rfl (hw (65 : Fin 228)) edge64
  change highPairValue 14 5 1 ((17+(C 64+K 64)/10)/10)=coeff (R 65) 0 ∧
    highPairValue 5 17 1 ((C 64+K 64)/10)=coeff (R 65) 1 ∧
    highPairValue 17 (C 64) 0 (K 64)=C 65 at out65
  have a65 : coeff (R 65) 0=10 := by
    simpa only [outer64,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.1.symm
  have b65 : coeff (R 65) 1=13 := by
    simpa only [highPairValue,outer64,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.2.1.symm
  have c65 : C 65=7 ∨ C 65=8 ∨ C 65=9 ∨ C 65=10 ∨ C 65=16 :=
    third65_ten_predecessor_options (C 64) (K 64) (C 65)
      c64bounds k64b out65.2.2
  clear row64 edge64 out65

  have q65cases : (C 65+K 65)/10=0 ∨ (C 65+K 65)/10=1 := by omega
  have row65 := split_three (R 65) (hw (65 : Fin 228))
  rw [a65,b65] at row65
  change R 65=10::13::C 65::S 65 at row65
  have edge65 := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65
  rw [row65] at edge65
  have out66 := low_three (tableFrame 65) 10 10 13 (C 65) 1 1 2
    (S 65) (R 66) rfl rfl (hw (66 : Fin 228)) edge65
  change lowJointValue 10 13 1 ((C 65+K 65)/10)=
      (coeff (R 66) 0,coeff (R 66) 1) ∧
    lowJointValue 13 (C 65) 1 (K 65)=(coeff (R 66) 1,C 66) at out66
  have a66 : coeff (R 66) 0=2 := by
    rcases q65cases with q|q <;>
      simpa only [q,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.fst out66.1).symm
  rcases q65cases with q65|q65
  · have b66 : coeff (R 66) 1=7 := by
      simpa only [q65,lowJointValue,N76RightLowPairProjection.lowPairValue,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.snd out66.1).symm
    have third66 := congrArg Prod.snd out66.2
    change (C 65+1)%10+(C 65+K 65)%10=C 66 at third66
    have c66 : C 66=9 ∨ (15≤C 66 ∧ C 66≤18) :=
      third66_zero_quotient_options (C 65) (K 65) (C 66)
        k65b c65 q65 third66
    exact right228_phase66_prefix27_third_nine_fifteen_eighteen_impossible
      R h hw a66 b66 c66
  · have b66 : coeff (R 66) 1=8 := by
      simpa only [q65,lowJointValue,N76RightLowPairProjection.lowPairValue,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.snd out66.1).symm
    have ret := returning_right R h
    have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
    have cap66a : (capA 0 R ret (66 : Fin 228) : Nat)=2 := by
      change (R 66).headD 0=2
      simpa only [coeff_zero] using a66
    have cap66b : (capB 0 R ret (66 : Fin 228) : Nat)=8 := by
      change (R 66).tail.headD 0=8
      simpa only [coeff_one] using b66
    exact N76RightPhaseSixtyOnePrefix26ThirdCut.prefix_orbit_phase66_prefix28_impossible
      (capA 0 R ret) (capB 0 R ret) orbit cap66a cap66b

end N76RightPhaseSixtyOnePrefix2610Cut

#print axioms N76RightPhaseSixtyOnePrefix2610Cut.right228_phase66_prefix27_third_nine_fifteen_eighteen_impossible
#print axioms N76RightPhaseSixtyOnePrefix2610Cut.right228_phase61_prefix2610_impossible
