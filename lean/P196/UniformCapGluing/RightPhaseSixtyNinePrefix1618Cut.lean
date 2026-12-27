import P196.UniformCapGluing.RightPhaseSeventyTwoSecondEightToTenCut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual69[16,18] is excluded using the exact forced70--72 pair trace
and the original actual third-column exits, with independent widths>=3.
The actual66[2,2,11] adapter then constrains the same original67/68 exits.
Twelve exact support copies receive zero repeated mathematical credit.
No global rank certificate, fixed-width cap or actual196 entry is assumed.
-/
namespace N76RightPhaseSixtyNinePrefix1618Cut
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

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

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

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

private theorem moving75_head17_or18_impossible
    (a b y z : Nat) (ha : a=17 ∨ a=18) (hb : b≤18)
    (h : LocalEdge false true 16 a b y z) : False := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have outer : (a+(b+(e+k)/10)/10)/10=1 := by
    rcases ha with ha|ha <;> omega
  have first : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14 := by
    by_cases hf : (a+1)%10+(a+(b+(e+k)/10)/10)%10=14
    · exact hf
    · simp [localStep,outer,hf] at hs
  rcases ha with ha|ha <;> omega

private theorem prefix_orbit_phase74_prefix99_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a74 : (A (74 : Fin 228) : Nat)=9)
    (b74 : (B (74 : Fin 228) : Nat)=9) : False := by
  have e74 := h (74 : Fin 228)
  change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
  obtain ⟨k74,hk74,first74,_second74⟩ := high_arithmetic 8 _ _ _ _ e74
  simp only [a74,b74,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first74
  have a75 : (A (75 : Fin 228) : Nat)=17 ∨ (A 75 : Nat)=18 := by omega
  have e75 := h (75 : Fin 228)
  change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
  exact moving75_head17_or18_impossible _ _ _ _ a75
    (Nat.le_of_lt_succ (B 75).isLt) e75

private theorem phase72_third_scalar_cases
    (c69 c70 c71 c72 k69 k70 k71 : Nat)
    (hk69 : k69≤1) (hk70 : k70≤1) (hk71 : k71≤1)
    (q69 : (c69+k69)/10=0)
    (e70 : c70=(c69+1)%10+(c69+k69)%10)
    (e71 : c71=(c70+1)%10+(17+(c70+k70)/10)%10)
    (q71 : (c71+k71)/10=0)
    (e72 : c72=(c71+1)%10+(c71+k71)%10) :
    c72=9 ∨ c72=15 ∨ c72=16 ∨ c72=17 ∨ c72=18 := by
  have c70b : c70≤18 := by
    have leftb := Nat.mod_lt (c69+1) (by decide : 0<10)
    have rightb := Nat.mod_lt (c69+k69) (by decide : 0<10)
    omega
  have q70b : (c70+k70)/10≤1 := by omega
  have c71lo : 7≤c71 := by
    have qcases : (c70+k70)/10=0 ∨ (c70+k70)/10=1 := by omega
    rcases qcases with hq|hq <;> rw [hq] at e71 <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at e71 <;> omega
  have c71hi : c71≤9 := by omega
  have ccases : c71=7 ∨ c71=8 ∨ c71=9 := by omega
  have kcases : k71=0 ∨ k71=1 := by omega
  rcases ccases with hc|hc|hc <;> rcases kcases with hk|hk <;>
    simp only [hc,hk,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e72 q71 <;>
    omega

private theorem right228_phase72_prefix27_third_selected_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a72 : coeff (R 72) 0=2) (b72 : coeff (R 72) 1=7)
    (c72 : coeff (R 72) 2=9 ∨ coeff (R 72) 2=15 ∨
      coeff (R 72) 2=16 ∨ coeff (R 72) 2=17 ∨ coeff (R 72) 2=18) :
    False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have row72 := split_three (R 72) (hw (72 : Fin 228))
  rw [a72,b72] at row72
  change R 72=2::7::C 72::S 72 at row72
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have out73 := high_three (tableFrame 72) 2 2 7 (C 72) 0 2 4
    (S 72) (R 73) rfl rfl (hw (73 : Fin 228)) edge72
  change highPairValue 2 2 0 ((7+(C 72+K 72)/10)/10)=coeff (R 73) 0 ∧
    highPairValue 2 7 0 ((C 72+K 72)/10)=coeff (R 73) 1 ∧
    highPairValue 7 (C 72) 0 (K 72)=C 73 at out73
  change C 72=9 ∨ C 72=15 ∨ C 72=16 ∨ C 72=17 ∨ C 72=18 at c72
  have q72b : (C 72+K 72)/10≤1 := by
    rcases c72 with v|v|v|v|v <;> omega
  have nested72 : (7+(C 72+K 72)/10)/10=0 := by omega
  have a73 : coeff (R 73) 0=4 := by
    simpa only [highPairValue,nested72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.1.symm
  have b73 : coeff (R 73) 1=9 := by
    simpa only [highPairValue,nested72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.1.symm
  have third73 := out73.2.2
  change (C 72)%10+(7+(C 72+K 72)/10)%10=C 73 at third73
  have c73b : 13≤C 73 ∧ C 73≤17 := by
    rcases c72 with v|v|v|v|v <;> constructor <;> omega
  clear row72 edge72 out73 third73
  have row73 := split_three (R 73) (hw (73 : Fin 228))
  rw [a73,b73] at row73
  change R 73=4::9::C 73::S 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have out74 := low_three (tableFrame 73) 4 4 9 (C 73) 0 4 8
    (S 73) (R 74) rfl rfl (hw (74 : Fin 228)) edge73
  change lowJointValue 4 9 0 ((C 73+K 73)/10)=
      (coeff (R 74) 0,coeff (R 74) 1) ∧
    lowJointValue 9 (C 73) 0 (K 73)=(coeff (R 74) 1,C 74) at out74
  have q73 : (C 73+K 73)/10=1 := by omega
  have a74 : coeff (R 74) 0=9 := by
    simpa only [lowJointValue,q73,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out74.1).symm
  have b74 : coeff (R 74) 1=9 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q73,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out74.1).symm
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  have ha : (capA 0 R hr (74 : Fin 228) : Nat)=9 := by
    simpa only [capA,coeff_zero] using a74
  have hb : (capB 0 R hr (74 : Fin 228) : Nat)=9 := by
    simpa only [capB,coeff_one] using b74
  exact prefix_orbit_phase74_prefix99_impossible
    (capA 0 R hr) (capB 0 R hr) hp ha hb

theorem right228_phase69_prefix1618_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a69 : coeff (R 69) 0=16) (b69 : coeff (R 69) 1=18) : False := by
  obtain ⟨a70,b70,a71,b71,a72,b72⟩ :=
    N76RightPhaseSeventyTwoSecondEightToTenCut.right228_phase69_prefix1618_forces_pair_trace
      R h hw a69 b69
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have k69b : K 69≤1 := actual_suffix_bound R h (69 : Fin 228) 3
  have k70b : K 70≤1 := actual_suffix_bound R h (70 : Fin 228) 3
  have k71b : K 71≤1 := actual_suffix_bound R h (71 : Fin 228) 3
  have row69 := split_three (R 69) (hw (69 : Fin 228))
  rw [a69,b69] at row69
  change R 69=16::18::C 69::S 69 at row69
  have c69mem : C 69∈R 69 := by rw [row69]; simp
  have c69b : C 69≤18 :=
    returning_right_bounded 0 R (returning_right R h) (69 : Fin 228)
      (C 69) c69mem
  have edge69 := h 69 (by decide)
  change Accept (rightFrame (tableFrame 69) 1 7 14)
    ([16,16]++R 69) ([14,14]++R 70) at edge69
  rw [row69] at edge69
  have out70 := low_three (tableFrame 69) 16 16 18 (C 69) 1 7 14
    (S 69) (R 70) rfl rfl (hw (70 : Fin 228)) edge69
  change lowJointValue 16 18 1 ((C 69+K 69)/10)=
      (coeff (R 70) 0,coeff (R 70) 1) ∧
    lowJointValue 18 (C 69) 1 (K 69)=(coeff (R 70) 1,C 70) at out70
  have second70 := congrArg Prod.snd out70.1
  change 9+(18+(C 69+K 69)/10)%10=coeff (R 70) 1 at second70
  have q69 : (C 69+K 69)/10=0 := by rw [b70] at second70; omega
  have third70 := congrArg Prod.snd out70.2
  change (C 69+1)%10+(C 69+K 69)%10=C 70 at third70
  have eq70 : C 70=(C 69+1)%10+(C 69+K 69)%10 := third70.symm
  clear row69 edge69 out70 second70 third70
  have row70 := split_three (R 70) (hw (70 : Fin 228))
  rw [a70,b70] at row70
  change R 70=14::17::C 70::S 70 at row70
  have edge70 := h 70 (by decide)
  change Accept (rightFrame (tableFrame 70) 1 5 10)
    ([14,14]++R 70) ([10,10]++R 71) at edge70
  rw [row70] at edge70
  have out71 := high_three (tableFrame 70) 14 14 17 (C 70) 1 5 10
    (S 70) (R 71) rfl rfl (hw (71 : Fin 228)) edge70
  have third71 := out71.2.2
  change (C 70+1)%10+(17+(C 70+K 70)/10)%10=C 71 at third71
  have eq71 : C 71=(C 70+1)%10+(17+(C 70+K 70)/10)%10 := third71.symm
  clear row70 edge70 out71 third71
  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71,b71] at row71
  change R 71=10::13::C 71::S 71 at row71
  have c71mem : C 71∈R 71 := by rw [row71]; simp
  have c71b : C 71≤18 :=
    returning_right_bounded 0 R (returning_right R h) (71 : Fin 228)
      (C 71) c71mem
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have out72 := low_three (tableFrame 71) 10 10 13 (C 71) 1 1 2
    (S 71) (R 72) rfl rfl (hw (72 : Fin 228)) edge71
  change lowJointValue 10 13 1 ((C 71+K 71)/10)=
      (coeff (R 72) 0,coeff (R 72) 1) ∧
    lowJointValue 13 (C 71) 1 (K 71)=(coeff (R 72) 1,C 72) at out72
  have second72 := congrArg Prod.snd out72.1
  change 4+(13+(C 71+K 71)/10)%10=coeff (R 72) 1 at second72
  have q71 : (C 71+K 71)/10=0 := by rw [b72] at second72; omega
  have third72 := congrArg Prod.snd out72.2
  change (C 71+1)%10+(C 71+K 71)%10=C 72 at third72
  have eq72 : C 72=(C 71+1)%10+(C 71+K 71)%10 := third72.symm
  have selected := phase72_third_scalar_cases
    (C 69) (C 70) (C 71) (C 72) (K 69) (K 70) (K 71)
    k69b k70b k71b q69 eq70 eq71 q71 eq72
  exact right228_phase72_prefix27_third_selected_impossible R h hw a72 b72 selected

theorem right228_phase66_prefix2211_carry_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=2)
    (c66 : coeff (R 66) 2=11) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    K 67+K 68≤1 ∧ coeff (R 69) 0=16 ∧
    coeff (R 69) 1=16+K 67 ∧
    (coeff (R 69) 1=16 ∨ coeff (R 69) 1=17) := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change K 67+K 68≤1 ∧ coeff (R 69) 0=16 ∧
    coeff (R 69) 1=16+K 67 ∧
    (coeff (R 69) 1=16 ∨ coeff (R 69) 1=17)
  have k66b : K 66≤1 := actual_suffix_bound R h (66 : Fin 228) 3
  have k67b : K 67≤1 := actual_suffix_bound R h (67 : Fin 228) 3
  have k68b : K 68≤1 := actual_suffix_bound R h (68 : Fin 228) 3
  have row66 := split_three (R 66) (hw (66 : Fin 228))
  rw [a66,b66,c66] at row66
  change R 66=2::2::11::S 66 at row66
  have edge66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66
  rw [row66] at edge66
  have out67 := high_three (tableFrame 66) 2 2 2 11 0 2 4
    (S 66) (R 67) rfl rfl (hw (67 : Fin 228)) edge66
  change highPairValue 2 2 0 ((2+(11+K 66)/10)/10)=coeff (R 67) 0 ∧
    highPairValue 2 2 0 ((11+K 66)/10)=coeff (R 67) 1 ∧
    highPairValue 2 11 0 (K 66)=C 67 at out67
  have q66 : (11+K 66)/10=1 := by omega
  have a67 : coeff (R 67) 0=4 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.1.symm
  have b67 : coeff (R 67) 1=4 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.2.1.symm
  have c67 : coeff (R 67) 2=4 := by
    change C 67=4
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.2.2.symm
  clear row66 edge66 out67
  have row67 := split_three (R 67) (hw (67 : Fin 228))
  rw [a67,b67,c67] at row67
  change R 67=4::4::4::S 67 at row67
  have edge67 := h 67 (by decide)
  change Accept (rightFrame (tableFrame 67) 0 4 8)
    ([4,4]++R 67) ([8,8]++R 68) at edge67
  rw [row67] at edge67
  have out68 := low_three (tableFrame 67) 4 4 4 4 0 4 8
    (S 67) (R 68) rfl rfl (hw (68 : Fin 228)) edge67
  change lowJointValue 4 4 0 ((4+K 67)/10)=
      (coeff (R 68) 0,coeff (R 68) 1) ∧
    lowJointValue 4 4 0 (K 67)=(coeff (R 68) 1,C 68) at out68
  have q67 : (4+K 67)/10=0 := by omega
  have a68 : coeff (R 68) 0=8 := by
    simpa only [lowJointValue,q67,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out68.1).symm
  have b68 : coeff (R 68) 1=8 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q67,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out68.1).symm
  have third68 := congrArg Prod.snd out68.2
  change 4+(4+K 67)%10=C 68 at third68
  have c68eq : C 68=8+K 67 := by omega
  clear row67 edge67 out68 third68
  have q68b : (C 68+K 68)/10≤1 := by omega
  have outer68 : (8+(C 68+K 68)/10)/10=0 := by omega
  have rem68 : C 68%10=8+K 67 := by omega
  have row68 := split_three (R 68) (hw (68 : Fin 228))
  rw [a68,b68] at row68
  change R 68=8::8::C 68::S 68 at row68
  have edge68 := h 68 (by decide)
  change Accept (rightFrame (tableFrame 68) 0 8 16)
    ([8,8]++R 68) ([16,16]++R 69) at edge68
  rw [row68] at edge68
  have target69 : 4<([16,16]++R (69 : Nat)).length :=
    padded_three_bound 16 (R 69) (hw (69 : Fin 228))
  have first69 := actual_high_value (tableFrame 68) [8,8] (C 68::S 68)
    ([16,16]++R 69) 8 8 0 8 16 2 rfl rfl
      (Nat.lt_trans (by decide : 2<4) target69) edge68
  rw [reverse_exit] at first69
  change highPairValue 8 8 0 ((C 68+K 68)/10)=coeff (R 69) 0 at first69
  have a69 : coeff (R 69) 0=16 := by
    simpa only [highPairValue,outer68,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first69.symm
  have second69 := actual_high_value (tableFrame 68) [8,8,8] (S 68)
    ([16,16]++R 69) 8 (C 68) 0 8 16 3 rfl rfl
      (Nat.lt_trans (by decide : 3<4) target69) edge68
  change C 68%10+(8+(C 68+K 68)/10)%10=coeff (R 69) 1 at second69
  rw [rem68] at second69
  have carry_bound : K 67+K 68≤1 := by
    apply Classical.byContradiction
    intro bad
    have k67one : K 67=1 := by omega
    have k68one : K 68=1 := by omega
    have q68one : (C 68+K 68)/10=1 := by omega
    have b69bad : coeff (R 69) 1=18 := by
      rw [q68one] at second69
      omega
    exact right228_phase69_prefix1618_impossible R h hw a69 b69bad
  have q68zero : (C 68+K 68)/10=0 := by omega
  have b69eq : coeff (R 69) 1=16+K 67 := by
    rw [q68zero] at second69
    omega
  exact ⟨carry_bound,a69,b69eq,by omega⟩

end N76RightPhaseSixtyNinePrefix1618Cut
#print axioms N76RightPhaseSixtyNinePrefix1618Cut.right228_phase69_prefix1618_impossible
#print axioms N76RightPhaseSixtyNinePrefix1618Cut.right228_phase66_prefix2211_carry_bound
