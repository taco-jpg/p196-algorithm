import P196.UniformCapGluing.RightPhaseSixtyOnePrefix26ThirdCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original phase61 [2,6,15] forces its actual drop-three exits at61,63,65
to be zero. The exact original phase62--66 rows remain correlated.
An actual moving60 adapter then forces the fifth coefficient to be zero
under [2,0,6,9] and the actual drop-four exit0.
No fixed width or independent exterior carries are assumed.
Copied routine supports and the prior generic66 pair28 cut receive zero
repeated mathematical credit.
-/
namespace N76RightPhaseSixtyOnePrefix2615Carry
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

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

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

theorem right228_phase61_prefix2615_actual_carry_constraints
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a61 : coeff (R 61) 0=2) (b61 : coeff (R 61) 1=6)
    (c61 : coeff (R 61) 2=15) :
    (exitCarry ((R 61).drop 3).reverse (tableFrame 61).highIn=0 ∧
      exitCarry ((R 63).drop 3).reverse (tableFrame 63).highIn=0 ∧
      exitCarry ((R 65).drop 3).reverse (tableFrame 65).highIn=0) ∧
    (coeff (R 62) 0=4 ∧ coeff (R 62) 1=13 ∧ coeff (R 62) 2=10) ∧
    (coeff (R 63) 0=12 ∧ coeff (R 63) 1=8 ∧ coeff (R 63) 2=5) ∧
    (coeff (R 64) 0=5 ∧ coeff (R 64) 1=17 ∧ coeff (R 64) 2=10) ∧
    (coeff (R 65) 0=10 ∧ coeff (R 65) 1=13 ∧ coeff (R 65) 2=9) ∧
    (coeff (R 66) 0=2 ∧ coeff (R 66) 1=7) := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have k61b : K 61≤1 := actual_suffix_bound R h (61 : Fin 228) 3
  have k62b : K 62≤1 := actual_suffix_bound R h (62 : Fin 228) 3
  have k63b : K 63≤1 := actual_suffix_bound R h (63 : Fin 228) 3
  have k64b : K 64≤1 := actual_suffix_bound R h (64 : Fin 228) 3
  have k65b : K 65≤1 := actual_suffix_bound R h (65 : Fin 228) 3
  have not28 (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=8) : False := by
    have ret := returning_right R h
    have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
    have firstCap66 : (capA 0 R ret (66 : Fin 228) : Nat)=2 := by
      change (R 66).headD 0=2
      simpa only [coeff_zero] using a66
    have secondCap66 : (capB 0 R ret (66 : Fin 228) : Nat)=8 := by
      change (R 66).tail.headD 0=8
      simpa only [coeff_one] using b66
    exact N76RightPhaseSixtyOnePrefix26ThirdCut.prefix_orbit_phase66_prefix28_impossible
      (capA 0 R ret) (capB 0 R ret) orbit firstCap66 secondCap66

  have row61 := split_three (R 61) (hw (61 : Fin 228))
  rw [a61,b61,c61] at row61
  change R 61=2::6::15::S 61 at row61
  have edge61 := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at edge61
  rw [row61] at edge61
  have out62 := low_three (tableFrame 61) 4 2 6 15 0 4 8
    (S 61) (R 62) rfl rfl (hw (62 : Fin 228)) edge61
  change lowJointValue 2 6 0 ((15+K 61)/10)=
      (coeff (R 62) 0,coeff (R 62) 1) ∧
    lowJointValue 6 15 0 (K 61)=(coeff (R 62) 1,C 62) at out62
  have q61 : (15+K 61)/10=1 := by omega
  have a62 : coeff (R 62) 0=4 := by
    simpa only [q61,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out62.1).symm
  have b62 : coeff (R 62) 1=13 := by
    simpa only [q61,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out62.1).symm
  have third62 := congrArg Prod.snd out62.2
  change 5+(15+K 61)%10=C 62 at third62
  have rem61 : (15+K 61)%10=5+K 61 := by omega
  rw [rem61] at third62
  have c62eq : C 62=10+K 61 := by omega
  clear edge61 row61 out62 third62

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
  have q62 : (C 62+K 62)/10=1 := by omega
  have a63 : coeff (R 63) 0=12 := by
    simpa only [q62,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.1.symm
  have b63 : coeff (R 63) 1=8 := by
    simpa only [q62,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out63.2.1.symm
  have third63 := out63.2.2
  unfold highPairValue at third63
  simp only [Nat.reduceAdd,Nat.reduceDiv,q62,Nat.reduceMod] at third63
  have rem62 : (C 62+1)%10=1+K 61 := by omega
  rw [rem62] at third63
  have c63eq : C 63=5+K 61 := by omega
  clear edge62 row62 out63 third63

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
  have q63 : (C 63+K 63)/10=0 := by omega
  have a64 : coeff (R 64) 0=5 := by
    simpa only [q63,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out64.1).symm
  have b64 : coeff (R 64) 1=17 := by
    simpa only [q63,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out64.1).symm
  have third64 := congrArg Prod.snd out64.2
  change (C 63)%10+(C 63+K 63)%10=C 64 at third64
  have rem63a : (C 63)%10=C 63 := Nat.mod_eq_of_lt (by omega)
  have rem63b : (C 63+K 63)%10=C 63+K 63 := Nat.mod_eq_of_lt (by omega)
  rw [rem63a,rem63b] at third64
  have c64eq : C 64=10+2*K 61+K 63 := by omega
  clear edge63 row63 out64 third64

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
  have q64 : (C 64+K 64)/10=1 := by omega
  have a65 : coeff (R 65) 0=10 := by
    simpa only [q64,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.1.symm
  have b65 : coeff (R 65) 1=13 := by
    simpa only [q64,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out65.2.1.symm
  have third65 := out65.2.2
  unfold highPairValue at third65
  simp only [Nat.reduceAdd,Nat.reduceDiv,q64,Nat.reduceMod] at third65
  have rem64 : (C 64+1)%10=1+2*K 61+K 63 := by omega
  rw [rem64] at third65
  have c65eq : C 65=9+2*K 61+K 63 := by omega
  clear edge64 row64 out65 third65

  have row65 := split_three (R 65) (hw (65 : Fin 228))
  rw [a65,b65] at row65
  change R 65=10::13::C 65::S 65 at row65
  have edge65 := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65
  rw [row65] at edge65
  have out66 := low_three (tableFrame 65) 10 10 13 (C 65) 1 1 2
    (S 65) (R 66) rfl rfl (hw (66 : Fin 228)) edge65
  have pair66 := out66.1
  change lowJointValue 10 13 1 ((C 65+K 65)/10)=
    (coeff (R 66) 0,coeff (R 66) 1) at pair66
  have q65b : (C 65+K 65)/10≤1 := by omega
  have q65zero : (C 65+K 65)/10=0 := by
    have casesQ : (C 65+K 65)/10=0 ∨ (C 65+K 65)/10=1 := by omega
    rcases casesQ with zero|one
    · exact zero
    · have a66 : coeff (R 66) 0=2 := by
        simpa only [one,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using (congrArg Prod.fst pair66).symm
      have b66 : coeff (R 66) 1=8 := by
        simpa only [one,lowJointValue,N76RightLowPairProjection.lowPairValue,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using (congrArg Prod.snd pair66).symm
      exact False.elim (not28 a66 b66)
  have zero61 : K 61=0 := by omega
  have zero63 : K 63=0 := by omega
  have zero65 : K 65=0 := by omega
  have a66 : coeff (R 66) 0=2 := by
    simpa only [q65zero,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair66).symm
  have b66 : coeff (R 66) 1=7 := by
    simpa only [q65zero,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd pair66).symm
  refine ⟨⟨zero61,zero63,zero65⟩,⟨a62,b62,?_⟩,⟨a63,b63,?_⟩,
    ⟨a64,b64,?_⟩,⟨a65,b65,?_⟩,⟨a66,b66⟩⟩
  · change C 62=10
    omega
  · change C 63=5
    omega
  · change C 64=10
    omega
  · change C 65=9
    omega

theorem right228_phase60_prefix2069_zero4_forces_zero_fifth
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a60 : coeff (R 60) 0=2) (b60 : coeff (R 60) 1=0)
    (c60 : coeff (R 60) 2=6) (d60 : coeff (R 60) 3=9)
    (zero60 : exitCarry ((R 60).drop 4).reverse (tableFrame 60).highIn=0) :
    coeff (R 60) 4=0 := by
  let F : Nat := coeff (R 60) 4
  let T : List Nat := (R 60).drop 4
  let U : List Nat := (R 60).drop 5
  let E : Nat := exitCarry T.reverse (tableFrame 60).highIn
  let G : Nat := exitCarry U.reverse (tableFrame 60).highIn
  change E=0 at zero60
  change F=0
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw5 p)
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤5) (hw5 p)
  have e60eq : E=(F+G)/10 :=
    fifth_exit (R 60) (hw5 (60 : Fin 228)) (tableFrame 60).highIn
  have f60small : F<10 := by omega
  have row60 := split_four (R 60) (hw4 (60 : Fin 228))
  rw [a60,b60,c60,d60] at row60
  change R 60=2::0::6::9::T at row60
  have tail60 : T=F::U := by
    change (R 60).drop 4=coeff (R 60) 4::(R 60).drop 5
    rw [split_five (R 60) (hw5 (60 : Fin 228))]
    rfl
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have target61 : 5<([4,4]++R (61 : Nat)).length :=
    padded_four_bound 4 (R 61) (hw4 (61 : Fin 228))

  have first61 := actual_high_value (tableFrame 60) [2,2] (6::9::T)
    ([4,4]++R 61) 2 0 0 2 4 2 rfl rfl (by omega) edge60
  rw [reverse_exit,reverse_exit] at first61
  change highPairValue 2 0 0 ((6+(9+E)/10)/10)=coeff (R 61) 0 at first61
  have a61 : coeff (R 61) 0=2 := by
    simpa only [zero60,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first61.symm
  have second61 := actual_high_value (tableFrame 60) [2,2,2] (9::T)
    ([4,4]++R 61) 0 6 0 2 4 3 rfl rfl (by omega) edge60
  rw [reverse_exit] at second61
  change highPairValue 0 6 0 ((9+E)/10)=coeff (R 61) 1 at second61
  have b61 : coeff (R 61) 1=6 := by
    simpa only [zero60,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second61.symm
  have third61 := actual_high_value (tableFrame 60) [2,2,2,0] T
    ([4,4]++R 61) 6 9 0 2 4 4 rfl rfl (by omega) edge60
  change highPairValue 6 9 0 E=coeff (R 61) 2 at third61
  have c61 : coeff (R 61) 2=15 := by
    simpa only [zero60,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using third61.symm
  have strip := right228_phase61_prefix2615_actual_carry_constraints
    R h hw3 a61 b61 c61
  have zero61 := strip.1.1

  rw [tail60] at edge60
  have fourth61 := actual_high_value (tableFrame 60) [2,2,2,0,6] U
    ([4,4]++R 61) 9 F 0 2 4 5 rfl rfl target61 edge60
  change highPairValue 9 F 0 G=coeff (R 61) 3 at fourth61
  unfold highPairValue at fourth61
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at fourth61
  rw [←e60eq,zero60] at fourth61
  simp only [Nat.reduceAdd,Nat.reduceMod] at fourth61
  rw [Nat.mod_eq_of_lt f60small] at fourth61
  have tail61 : (R 61).drop 3=coeff (R 61) 3::(R 61).drop 4 := by
    rw [split_four (R 61) (hw4 (61 : Fin 228))]
    rfl
  rw [tail61,reverse_exit] at zero61
  omega

end N76RightPhaseSixtyOnePrefix2615Carry

#print axioms N76RightPhaseSixtyOnePrefix2615Carry.right228_phase61_prefix2615_actual_carry_constraints
#print axioms N76RightPhaseSixtyOnePrefix2615Carry.right228_phase60_prefix2069_zero4_forces_zero_fifth
