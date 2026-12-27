import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original80 head9 obstruction follows the original81--83 clocks.
The actual76[14,8] cut uses correlated third-column carries through79;
the actual row width bound is independent and never replaced by a fixed width.
Routine high/low projections and arithmetic supports are exact copies with
zero repeated mathematical credit. No rank table or prior phase76 cut is imported.
-/
namespace N76RightPhaseSeventySixPrefix148Cut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
open N76RightLowJointProjection N76RightLowPairProjection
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

theorem prefix_orbit_phase80_head_nine_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a80 : (A (80 : Fin 228) : Nat)=9) : False := by
  have e80 := h (80 : Fin 228)
  change LocalEdge true false 8 (A 80) (B 80) (A 81) (B 81) at e80
  obtain ⟨k80,hk80,first80,_second80⟩ := high_arithmetic 8 _ _ _ _ e80
  have b80b : (B (80 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 80).isLt
  have q80b : ((B 80 : Nat)+k80)/10≤1 := by omega
  have a81 : (A (81 : Fin 228) : Nat)=17 ∨ (A 81 : Nat)=18 := by
    have qs : ((B 80 : Nat)+k80)/10=0 ∨
        ((B 80 : Nat)+k80)/10=1 := by omega
    rcases qs with hq|hq <;> rw [a80,hq] at first80 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first80 <;> omega
  clear e80 first80 _second80
  have e81 := h (81 : Fin 228)
  change LocalEdge false false 16 (A 81) (B 81) (A 82) (B 82) at e81
  obtain ⟨k81,hk81,first81,_second81,_collar81⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e81
  have b81b : (B (81 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 81).isLt
  have q81b : ((B 81 : Nat)+k81)/10≤1 := by omega
  have a82 : (A (82 : Fin 228) : Nat)=15 ∨ (A 82 : Nat)=16 ∨
      (A 82 : Nat)=17 ∨ (A 82 : Nat)=18 := by
    have qs : ((B 81 : Nat)+k81)/10=0 ∨
        ((B 81 : Nat)+k81)/10=1 := by omega
    rcases a81 with ha|ha <;> rcases qs with hq|hq <;>
      rw [ha,hq] at first81 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first81 <;> omega
  clear e81 first81 _second81 _collar81
  have e82 := h (82 : Fin 228)
  change LocalEdge true false 14 (A 82) (B 82) (A 83) (B 83) at e82
  obtain ⟨k82,hk82,first82,_second82⟩ := high_arithmetic 14 _ _ _ _ e82
  have b82b : (B (82 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 82).isLt
  have q82b : ((B 82 : Nat)+k82)/10≤1 := by omega
  have outer82 : ((A 82 : Nat)+((B 82 : Nat)+k82)/10)/10=1 := by omega
  have a83 : (A (83 : Fin 228) : Nat)=11 ∨ (A 83 : Nat)=12 ∨
      (A 83 : Nat)=13 ∨ (A 83 : Nat)=14 := by
    rw [outer82] at first82
    rcases a82 with ha|ha|ha|ha <;> rw [ha] at first82 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first82 <;> omega
  clear e82 first82 _second82
  have e83 := h (83 : Fin 228)
  change LocalEdge false true 10 (A 83) (B 83) (A 84) (B 84) at e83
  rcases e83 with ⟨e,k,he,hk,_hm,hs⟩
  have b83b : (B (83 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 83).isLt
  have inner83 : (e+k)/10≤1 := by omega
  have middle83 : ((B 83 : Nat)+(e+k)/10)/10≤1 := by omega
  have outer83 : ((A 83 : Nat)+((B 83 : Nat)+(e+k)/10)/10)/10=1 := by omega
  have first83 :
      ((A 83 : Nat)+1)%10+
        ((A 83 : Nat)+((B 83 : Nat)+(e+k)/10)/10)%10=2 := by
    by_cases hf : ((A 83 : Nat)+1)%10+
        ((A 83 : Nat)+((B 83 : Nat)+(e+k)/10)/10)%10=2
    · exact hf
    · simp [localStep,outer83,hf] at hs
  have qs : ((B 83 : Nat)+(e+k)/10)/10=0 ∨
      ((B 83 : Nat)+(e+k)/10)/10=1 := by omega
  rcases a83 with ha|ha|ha|ha <;> rcases qs with hq|hq <;>
    rw [ha,hq] at first83 <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first83 <;> omega

theorem right228_phase80_head_nine_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a80 : coeff (R 80) 0=9) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact prefix_orbit_phase80_head_nine_impossible (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using a80)

theorem right228_phase76_prefix148_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=8) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  let Q := fun t : Nat =>
    exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
  have qrel (t : Fin 228) : Q t=(C t+K t)/10 := by
    change exitCarry ((R t).drop 2).reverse (tableFrame (t.val%76)).highIn=
      (coeff (R t) 2+
        exitCarry ((R t).drop 3).reverse (tableFrame (t.val%76)).highIn)/10
    rw [split_three (R t) (hw t)]
    exact reverse_exit _ _ _
  have q76eq : Q 76=(C 76+K 76)/10 := qrel (76 : Fin 228)
  have q77eq : Q 77=(C 77+K 77)/10 := qrel (77 : Fin 228)
  have q78eq : Q 78=(C 78+K 78)/10 := qrel (78 : Fin 228)
  have q79eq : Q 79=(C 79+K 79)/10 := qrel (79 : Fin 228)
  have q76b : Q 76≤1 := actual_suffix_bound R h (76 : Fin 228) 2
  have q77b : Q 77≤1 := actual_suffix_bound R h (77 : Fin 228) 2
  have q78b : Q 78≤1 := actual_suffix_bound R h (78 : Fin 228) 2
  have q79b : Q 79≤1 := actual_suffix_bound R h (79 : Fin 228) 2
  have k77b : K 77≤1 := actual_suffix_bound R h (77 : Fin 228) 3
  have k78b : K 78≤1 := actual_suffix_bound R h (78 : Fin 228) 3

  have row76 := split_three (R 76) (hw (76 : Fin 228))
  rw [a76,b76] at row76
  change R 76=14::8::C 76::S 76 at row76
  have edge76 := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76
  rw [row76] at edge76
  have out77 := high_three (tableFrame 0) 14 14 8 (C 76) 1 5 10
    (S 76) (R 77) rfl rfl (hw (77 : Fin 228)) edge76
  change highPairValue 14 14 1 ((8+(C 76+K 76)/10)/10)=coeff (R 77) 0 ∧
    highPairValue 14 8 1 ((C 76+K 76)/10)=coeff (R 77) 1 ∧
    highPairValue 8 (C 76) 1 (K 76)=C 77 at out77
  rw [←q76eq] at out77
  have outer76 : (8+Q 76)/10=0 := by omega
  have a77 : coeff (R 77) 0=10 := by
    simpa only [highPairValue,outer76,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.1.symm
  have b77 : coeff (R 77) 1=13 := by
    simpa only [highPairValue,outer76,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out77.2.1.symm
  have third77 := out77.2.2
  change C 76%10+(8+(C 76+K 76)/10)%10=C 77 at third77
  rw [←q76eq] at third77
  have rem76 : (8+Q 76)%10=8+Q 76 := Nat.mod_eq_of_lt (by omega)
  rw [rem76] at third77
  have c77lower : 8≤C 77 := by omega
  clear row76 edge76 out77 third77

  have row77 := split_three (R 77) (hw (77 : Fin 228))
  rw [a77,b77] at row77
  change R 77=10::13::C 77::S 77 at row77
  have edge77 := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77
  rw [row77] at edge77
  have out78 := low_three (tableFrame 1) 10 10 13 (C 77) 1 1 2
    (S 77) (R 78) rfl rfl (hw (78 : Fin 228)) edge77
  change lowJointValue 10 13 1 ((C 77+K 77)/10)=
      (coeff (R 78) 0,coeff (R 78) 1) ∧
    lowJointValue 13 (C 77) 1 (K 77)=(coeff (R 78) 1,C 78) at out78
  rw [←q77eq] at out78
  have outer77 : (13+Q 77)/10=1 := by omega
  have rem77 : (13+Q 77)%10=3+Q 77 := by omega
  have a78 : coeff (R 78) 0=2 := by
    simpa only [lowJointValue,outer77,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out78.1).symm
  have b78 : coeff (R 78) 1=7+Q 77 := by
    have second78 := congrArg Prod.snd out78.1
    simp only [lowJointValue,lowPairValue,rem77,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] at second78
    omega
  have third78 := congrArg Prod.snd out78.2
  change (C 77+1)%10+(C 77+K 77)%10=C 78 at third78
  clear row77 edge77 out78

  have row78 := split_three (R 78) (hw (78 : Fin 228))
  rw [a78,b78] at row78
  change R 78=2::(7+Q 77)::C 78::S 78 at row78
  have edge78 := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78
  rw [row78] at edge78
  have out79 := high_three (tableFrame 2) 2 2 (7+Q 77) (C 78) 0 2 4
    (S 78) (R 79) rfl rfl (hw (79 : Fin 228)) edge78
  change highPairValue 2 2 0 ((7+Q 77+(C 78+K 78)/10)/10)=coeff (R 79) 0 ∧
    highPairValue 2 (7+Q 77) 0 ((C 78+K 78)/10)=coeff (R 79) 1 ∧
    highPairValue (7+Q 77) (C 78) 0 (K 78)=C 79 at out79
  rw [←q78eq] at out79
  have outer78 : (7+Q 77+Q 78)/10=0 := by omega
  have rem78 : (7+Q 77)%10=7+Q 77 := Nat.mod_eq_of_lt (by omega)
  have a79 : coeff (R 79) 0=4 := by
    simpa only [highPairValue,outer78,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out79.1.symm
  have b79 : coeff (R 79) 1=9+Q 77 := by
    have second79 := out79.2.1
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,
      outer78,rem78,Nat.reduceMod] at second79
    omega
  have third79 := out79.2.2
  clear row78 edge78 out79

  have zero77_forces_one79 : Q 77=0 → Q 79=1 := by
    intro zero77
    have c77cases : C 77=8 ∨ C 77=9 := by omega
    have c78cases : C 78=9 ∨ C 78=17 ∨ C 78=18 := by
      rcases c77cases with hc|hc
      · have ks : K 77=0 ∨ K 77=1 := by omega
        rcases ks with hk|hk <;> rw [hc,hk] at third78 <;>
          simp only [Nat.reduceAdd,Nat.reduceMod] at third78 <;> omega
      · have hk : K 77=0 := by omega
        rw [hc,hk] at third78
        simp only [Nat.reduceAdd,Nat.reduceMod] at third78
        omega
    have last79 := third79
    rw [zero77] at last79
    change C 78%10+(7+(C 78+K 78)/10)%10=C 79 at last79
    rw [←q78eq] at last79
    have c79lower : 15≤C 79 := by
      rcases c78cases with hc|hc|hc
      · have qs : Q 78=0 ∨ Q 78=1 := by omega
        rcases qs with hq|hq <;> rw [hc,hq] at last79 <;>
          simp only [Nat.reduceAdd,Nat.reduceMod] at last79 <;> omega
      · have hq : Q 78=1 := by omega
        rw [hc,hq] at last79
        simp only [Nat.reduceAdd,Nat.reduceMod] at last79
        omega
      · have hq : Q 78=1 := by omega
        rw [hc,hq] at last79
        simp only [Nat.reduceAdd,Nat.reduceMod] at last79
        omega
    omega
  have qsum : 1≤Q 77+Q 79 := by
    have qs : Q 77=0 ∨ Q 77=1 := by omega
    rcases qs with hq|hq
    · have hq79 := zero77_forces_one79 hq
      omega
    · omega
  have outer79 : (9+Q 77+Q 79)/10=1 := by omega

  have row79 := split_three (R 79) (hw (79 : Fin 228))
  rw [a79,b79] at row79
  change R 79=4::(9+Q 77)::C 79::S 79 at row79
  have edge79 := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79
  rw [row79] at edge79
  have out80 := low_three (tableFrame 3) 4 4 (9+Q 77) (C 79) 0 4 8
    (S 79) (R 80) rfl rfl (hw (80 : Fin 228)) edge79
  have first80 := congrArg Prod.fst out80.1
  change (4+0)%10+(4+((9+Q 77)+(C 79+K 79)/10)/10)%10=
    coeff (R 80) 0 at first80
  rw [←q79eq] at first80
  have a80 : coeff (R 80) 0=9 := by
    simpa only [outer79,Nat.reduceAdd,Nat.reduceMod] using first80.symm
  exact right228_phase80_head_nine_impossible R h hw a80

end N76RightPhaseSeventySixPrefix148Cut
#print axioms N76RightPhaseSeventySixPrefix148Cut.prefix_orbit_phase80_head_nine_impossible
#print axioms N76RightPhaseSeventySixPrefix148Cut.right228_phase80_head_nine_impossible
#print axioms N76RightPhaseSeventySixPrefix148Cut.right228_phase76_prefix148_impossible
