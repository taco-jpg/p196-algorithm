import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
Original phase66 head1 is incompatible with the moving68 collar.
The actual three-column61–65 equations then force third61≥9 whenever
the original phase61 first pair is[4,6]. All tail carries remain actual.
Copied generic supports receive zero repeated mathematical credit.
Source-only and uncompiled until the complete canonical native gate accepts it.
-/
namespace N76RightPhaseSixtyOnePair46ThirdCut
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

private theorem high_arithmetic (u a b y z : Nat)
    (h : LocalEdge true false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(u+(a+(b+k)/10)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(a+(b+k)/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  change some ((a+u/10)%10+(u+(a+(b+k)/10)/10)%10,
    (b+(a+u/10)/10)%10+(a+(b+k)/10)%10)=some (y,z) at hs
  have hp := Option.some.inj hs
  exact ⟨k,hk,(congrArg Prod.fst hp).symm,(congrArg Prod.snd hp).symm⟩

private theorem low_arithmetic_with_collar (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 ∧
      (u+(a+(b+k)/10)/10)%10=(u+u/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm,hc⟩
  · simp [localStep,hc] at hs

/-- Original phase66 head1 cannot reach the moving68 collar. -/
theorem prefix_orbit_phase66_head_one_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a66 : (A (66 : Fin 228) : Nat)=1) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e66 := h (66 : Fin 228)
  change LocalEdge true false 2 (A 66) (B 66) (A 67) (B 67) at e66
  obtain ⟨k66,hk66,first66,_second66⟩ := high_arithmetic 2 _ _ _ _ e66
  have q66 : ((B 66 : Nat)+k66)/10≤1 := by
    have bb := boundB 66
    omega
  have inner66 : (1+((B 66 : Nat)+k66)/10)/10=0 := by omega
  have a67 : (A 67 : Nat)=3 := by
    simpa only [a66,inner66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first66
  have e67 := h (67 : Fin 228)
  change LocalEdge false false 4 (A 67) (B 67) (A 68) (B 68) at e67
  obtain ⟨k67,hk67,first67,_second67,_collar67⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e67
  have q67 : ((B 67 : Nat)+k67)/10=0 ∨ ((B 67 : Nat)+k67)/10=1 := by
    have bb := boundB 67
    omega
  have a68 : (A 68 : Nat)=6 ∨ (A 68 : Nat)=7 := by
    rcases q67 with q|q <;>
      simp only [a67,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first67 <;> omega
  have e68 := h (68 : Fin 228)
  change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
  rcases e68 with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have q68 : ((B 68 : Nat)+(e+k)/10)/10=0 ∨
      ((B 68 : Nat)+(e+k)/10)/10=1 := by
    have bb := boundB 68
    omega
  rcases a68 with a|a <;> rcases q68 with q|q <;>
    simp [localStep,a,q] at hs

private theorem third63_bound
    (c62 k62 c63 : Nat) (hc62 : c62≤17) (hk62 : k62≤1)
    (he : c63=(c62+1)%10+2+(c62+k62)/10) : c63≤11 := by
  omega

private theorem third64_bound
    (c63 k63 c64 : Nat) (hc63 : c63≤11) (hk63 : k63≤1)
    (hq : (c63+k63)/10=1)
    (he : c64=(c63+1)%10+(c63+k63)%10) : c64≤4 := by
  omega

/-- Original61[4,6] forces its actual third coefficient to be at least9. -/
theorem right228_phase61_prefix46_third_ge_nine
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a61 : coeff (R 61) 0=4) (b61 : coeff (R 61) 1=6) :
    9≤coeff (R 61) 2 := by
  by_cases done : 9≤coeff (R 61) 2
  · exact done
  exfalso
  let B := fun t : Nat => coeff (R t) 1
  let C := fun t : Nat => coeff (R t) 2
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  have c61small : C 61≤8 := by
    change coeff (R 61) 2≤8
    omega
  have kb (p : Fin 76) : K p≤1 := by
    have v := actual_suffix_bound R h ⟨p.val,by have hp:=p.isLt; omega⟩ 3
    simpa only [Nat.mod_eq_of_lt p.isLt] using v
  have cb (p : Fin 76) : C p≤18 := by
    have width : 3≤(R p).length := hw ⟨p.val,by have hp:=p.isLt; omega⟩
    have row := split_three (R p) width
    have hb : bounded (R p) := by
      intro x hx
      exact (h p (by have hp:=p.isLt; omega)).1 x (by simp [hx])
    rw [row] at hb
    exact hb _ (by simp [C])
  have qb (p : Fin 76) : (C p+K p)/10≤1 := by
    have a : C p≤18 := cb p
    have b : K p≤1 := kb p
    omega
  have notone66 : coeff (R 66) 0≠1 := by
    intro one
    have ret := returning_right R h
    have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
    have cap66 : (capA 0 R ret (66 : Fin 228) : Nat)=1 := by
      change (R 66).headD 0=1
      simpa only [coeff_zero] using one
    exact prefix_orbit_phase66_head_one_impossible
      (capA 0 R ret) (capB 0 R ret) orbit cap66

  have row61 := split_three (R 61) (hw (61 : Fin 228))
  rw [a61,b61] at row61
  change R 61=4::6::C 61::(R 61).drop 3 at row61
  have edge61 := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at edge61
  rw [row61] at edge61
  have out62 := low_three (tableFrame 61) 4 4 6 (C 61) 0 4 8
    ((R 61).drop 3) (R 62) rfl rfl (hw (62 : Fin 228)) edge61
  change lowJointValue 4 6 0 ((C 61+K 61)/10)=(coeff (R 62) 0,B 62) ∧
    lowJointValue 6 (C 61) 0 (K 61)=(B 62,C 62) at out62
  have k61bound : K 61≤1 := kb 61
  have q61 : (C 61+K 61)/10=0 := by omega
  have pair62 := out62.1
  rw [q61] at pair62
  change (8,12)=(coeff (R 62) 0,B 62) at pair62
  have a62 : coeff (R 62) 0=8 := (congrArg Prod.fst pair62).symm
  have b62 : B 62=12 := (congrArg Prod.snd pair62).symm
  have third62 := congrArg Prod.snd out62.2
  change (C 61)%10+(C 61+K 61)%10=C 62 at third62
  have m61 : (C 61)%10=C 61 := Nat.mod_eq_of_lt (by omega)
  have n61 : (C 61+K 61)%10=C 61+K 61 := Nat.mod_eq_of_lt (by omega)
  rw [m61,n61] at third62
  have c62small : C 62≤17 := by omega
  clear out62 pair62 third62 row61 edge61

  have row62 := split_three (R 62) (hw (62 : Fin 228))
  rw [a62,(show coeff (R 62) 1=12 from b62)] at row62
  change R 62=8::12::C 62::(R 62).drop 3 at row62
  have edge62 := h 62 (by decide)
  change Accept (rightFrame (tableFrame 62) 0 8 16)
    ([8,8]++R 62) ([16,16]++R 63) at edge62
  rw [row62] at edge62
  have out63 := high_three (tableFrame 62) 8 8 12 (C 62) 0 8 16
    ((R 62).drop 3) (R 63) rfl rfl (hw (63 : Fin 228)) edge62
  change highPairValue 8 8 0 ((12+(C 62+K 62)/10)/10)=coeff (R 63) 0 ∧
    highPairValue 8 12 0 ((C 62+K 62)/10)=B 63 ∧
    highPairValue 12 (C 62) 0 (K 62)=C 63 at out63
  have q62bound : (C 62+K 62)/10≤1 := qb 62
  have middle62 : (12+(C 62+K 62)/10)/10=1 := by omega
  unfold highPairValue at out63
  rw [middle62] at out63
  change 16=coeff (R 63) 0 ∧ 11=B 63 ∧
    (C 62+1)%10+(12+(C 62+K 62)/10)%10=C 63 at out63
  have a63 : coeff (R 63) 0=16 := out63.1.symm
  have b63 : B 63=11 := out63.2.1.symm
  have third63 := out63.2.2
  have rem62 : (12+(C 62+K 62)/10)%10=2+(C 62+K 62)/10 := by omega
  rw [rem62] at third63
  have c63eq : C 63=(C 62+1)%10+2+(C 62+K 62)/10 := by omega
  have c63small : C 63≤11 :=
    third63_bound (C 62) (K 62) (C 63) c62small (kb 62) c63eq
  clear out63 third63 row62 edge62

  have row63 := split_three (R 63) (hw (63 : Fin 228))
  rw [a63,(show coeff (R 63) 1=11 from b63)] at row63
  change R 63=16::11::C 63::(R 63).drop 3 at row63
  have edge63 := h 63 (by decide)
  change Accept (rightFrame (tableFrame 63) 1 7 14)
    ([16,16]++R 63) ([14,14]++R 64) at edge63
  rw [row63] at edge63
  have out64 := low_three (tableFrame 63) 16 16 11 (C 63) 1 7 14
    ((R 63).drop 3) (R 64) rfl rfl (hw (64 : Fin 228)) edge63
  change lowJointValue 16 11 1 ((C 63+K 63)/10)=(coeff (R 64) 0,B 64) ∧
    lowJointValue 11 (C 63) 1 (K 63)=(B 64,C 64) at out64
  have q63bound : (C 63+K 63)/10≤1 := qb 63
  have middle63 : (11+(C 63+K 63)/10)/10=1 := by omega
  have first64 := congrArg Prod.fst out64.1
  change 7+(16+(11+(C 63+K 63)/10)/10)%10=coeff (R 64) 0 at first64
  have a64 : coeff (R 64) 0=14 := by
    simpa only [middle63,Nat.reduceAdd,Nat.reduceMod] using first64.symm
  have second64 := congrArg Prod.snd out64.1
  change 2+(11+(C 63+K 63)/10)%10=B 64 at second64
  have rem63 : (11+(C 63+K 63)/10)%10=1+(C 63+K 63)/10 := by omega
  rw [rem63] at second64
  have b64eq : B 64=3+(C 63+K 63)/10 := by omega
  have b64bound : 3≤B 64 ∧ B 64≤4 := by omega
  have third64 := congrArg Prod.snd out64.2
  change (C 63+1)%10+(C 63+K 63)%10=C 64 at third64
  have c64eq : C 64=(C 63+1)%10+(C 63+K 63)%10 := third64.symm
  clear out64 first64 second64 third64 row63 edge63

  have row64 := split_three (R 64) (hw (64 : Fin 228))
  rw [a64] at row64
  change R 64=14::B 64::C 64::(R 64).drop 3 at row64
  have edge64 := h 64 (by decide)
  change Accept (rightFrame (tableFrame 64) 1 5 10)
    ([14,14]++R 64) ([10,10]++R 65) at edge64
  rw [row64] at edge64
  have out65 := high_three (tableFrame 64) 14 14 (B 64) (C 64) 1 5 10
    ((R 64).drop 3) (R 65) rfl rfl (hw (65 : Fin 228)) edge64
  change highPairValue 14 14 1 ((B 64+(C 64+K 64)/10)/10)=coeff (R 65) 0 ∧
    highPairValue 14 (B 64) 1 ((C 64+K 64)/10)=B 65 ∧
    highPairValue (B 64) (C 64) 1 (K 64)=C 65 at out65
  have q64bound : (C 64+K 64)/10≤1 := qb 64
  have middle64 : (B 64+(C 64+K 64)/10)/10=0 := by omega
  have first65 := out65.1
  rw [middle64] at first65
  change 10=coeff (R 65) 0 at first65
  have a65 : coeff (R 65) 0=10 := first65.symm
  have second65 := out65.2.1
  change (B 64+1)%10+(14+(B 64+(C 64+K 64)/10)/10)%10=B 65 at second65
  have rem64 : (B 64+1)%10=B 64+1 := Nat.mod_eq_of_lt (by omega)
  rw [middle64,rem64] at second65
  change B 64+1+4=B 65 at second65
  have b65eq : B 65=B 64+5 := by omega
  have third65 := out65.2.2
  change (C 64+(B 64+1)/10)%10+(B 64+(C 64+K 64)/10)%10=C 65 at third65
  have forward64 : (B 64+1)/10=0 := by omega
  have reverse64 : (B 64+(C 64+K 64)/10)%10=B 64+(C 64+K 64)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [forward64,reverse64] at third65
  have c65eq : C 65=(C 64)%10+B 64+(C 64+K 64)/10 := by
    simp only [Nat.add_zero] at third65
    omega
  clear out65 first65 second65 third65 row64 edge64

  have row65 := split_three (R 65) (hw (65 : Fin 228))
  rw [a65] at row65
  change R 65=10::B 65::C 65::(R 65).drop 3 at row65
  have edge65 := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65
  rw [row65] at edge65
  have out66 := low_three (tableFrame 65) 10 10 (B 65) (C 65) 1 1 2
    ((R 65).drop 3) (R 66) rfl rfl (hw (66 : Fin 228)) edge65
  change lowJointValue 10 (B 65) 1 ((C 65+K 65)/10)=(coeff (R 66) 0,B 66) ∧
    lowJointValue (B 65) (C 65) 1 (K 65)=(B 66,C 66) at out66
  have first66 := congrArg Prod.fst out66.1
  change 1+(10+(B 65+(C 65+K 65)/10)/10)%10=coeff (R 66) 0 at first66
  have q65bound : (C 65+K 65)/10≤1 := qb 65
  have q63one : (C 63+K 63)/10=1 := by
    by_cases zero63 : (C 63+K 63)/10=0
    · have b65eight : B 65=8 := by omega
      have inner65 : (B 65+(C 65+K 65)/10)/10=0 := by omega
      have one66 : coeff (R 66) 0=1 := by
        simpa only [inner65,Nat.reduceAdd,Nat.reduceMod] using first66.symm
      exact False.elim (notone66 one66)
    · omega
  have c64small : C 64≤4 :=
    third64_bound (C 63) (K 63) (C 64) c63small (kb 63) q63one c64eq
  have b64four : B 64=4 := by omega
  have b65nine : B 65=9 := by omega
  have q64zero : (C 64+K 64)/10=0 := by
    have k64bound : K 64≤1 := kb 64
    omega
  have c65small : C 65≤8 := by
    have rem : (C 64)%10=C 64 := Nat.mod_eq_of_lt (by omega)
    rw [rem,b64four,q64zero] at c65eq
    omega
  have q65zero : (C 65+K 65)/10=0 := by
    have k65bound : K 65≤1 := kb 65
    omega
  have one66 : coeff (R 66) 0=1 := by
    simpa only [b65nine,q65zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first66.symm
  exact notone66 one66

end N76RightPhaseSixtyOnePair46ThirdCut

#print axioms N76RightPhaseSixtyOnePair46ThirdCut.prefix_orbit_phase66_head_one_impossible
#print axioms N76RightPhaseSixtyOnePair46ThirdCut.right228_phase61_prefix46_third_ge_nine
