import P196.UniformCapGluing.RightPhaseFiftyFourTwoSecondCut
import P196.UniformCapGluing.RightHighPairProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The exact phase52 obstruction and all fifteen private supports are
factored from retained source15bea without a proof change. The complete
high52 window, original moving53 indices, variable widths and empty
suffix cases remain unchanged. This module depends on the phase54
source chain and accepted high-pair projection, with no C9 source
dependency. Relocation receives zero additional mathematical credit.
-/
namespace N76RightPhaseFiftyTwoPrefix141417Cut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseFiftyFourHeadSelection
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- The accepted shifted-window identity, copied with a local name. -/
private theorem shifted_window_cons (a : Nat) (A : List Nat) (l h L b : Nat) :
    window (a::A) l h [L] [b] [] =
    ((a+l)%10+b) :: window A ((a+l)/10) h [L]
      [(a+exitCarry A.reverse h)%10] [] := by
  simp [window, digits, List.reverse_cons, digits_append, List.reverse_append,
    List.append_assoc]

/- Exact existing56--59 proof tail, with its head9 premise exposed. -/
private theorem phase56_head_nine_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a56 : (A (56 : Fin 228) : Nat)=9) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have a59 := (prefix_orbit_phase54_head_selection A B h).2.2.1
  have e56 := h (56 : Fin 228)
  change LocalEdge true false 8 (A 56) (B 56) (A 57) (B 57) at e56
  obtain ⟨k56,hk56,first56,_second56⟩ := high_arithmetic 8 _ _ _ _ e56
  clear e56 _second56
  have q56 : ((B (56 : Fin 228) : Nat)+k56)/10≤1 := by
    have bb := boundB 56
    omega
  have a57range : 17≤(A (57 : Fin 228) : Nat) ∧ (A 57 : Nat)≤18 := by
    simp only [a56,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] at first56
    have choices : ((B (56 : Fin 228) : Nat)+k56)/10=0 ∨
        ((B (56 : Fin 228) : Nat)+k56)/10=1 := by omega
    rcases choices with q | q <;>
      simp only [q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first56 <;>
      constructor <;> omega
  clear first56

  have e57 := h (57 : Fin 228)
  change LocalEdge false false 16 (A 57) (B 57) (A 58) (B 58) at e57
  obtain ⟨k57,hk57,first57,_second57,_collar57⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e57
  clear e57 _second57 _collar57
  have q57 : ((B (57 : Fin 228) : Nat)+k57)/10≤1 := by
    have bb := boundB 57
    omega
  have a58range : 15≤(A (58 : Fin 228) : Nat) ∧ (A 58 : Nat)≤18 := by
    simp only [Nat.reduceDiv] at first57
    constructor <;> omega
  clear first57

  have e58 := h (58 : Fin 228)
  change LocalEdge true false 14 (A 58) (B 58) (A 59) (B 59) at e58
  obtain ⟨k58,hk58,first58,_second58⟩ := high_arithmetic 14 _ _ _ _ e58
  clear e58 _second58
  have q58 : ((B (58 : Fin 228) : Nat)+k58)/10≤1 := by
    have bb := boundB 58
    omega
  have outer58 : ((A (58 : Fin 228) : Nat)+
      ((B (58 : Fin 228) : Nat)+k58)/10)/10=1 := by omega
  simp only [a59,outer58,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first58
  omega

private theorem moving53_then_high54_large_third
    (d e k x y : Nat) (hd : 7≤d) (he : e≤1) (hk : k≤1)
    (hsmall : d+e≤9)
    (hx : (d+1)%10+(d+e)%10=x)
    (hy : x%10+(7+(x+k)/10)%10=y) :
    13≤y ∧ y≤17 := by
  have dc : d=7 ∨ d=8 ∨ d=9 := by omega
  have ec : e=0 ∨ e=1 := by omega
  have kc : k=0 ∨ k=1 := by omega
  rcases dc with rfl|rfl|rfl <;>
    rcases ec with rfl|rfl <;>
    rcases kc with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hx
    subst x
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    constructor <;> omega

/-- The full high52 window and original moving53 forbid this actual prefix. -/
theorem right228_phase52_prefix141417_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a52 : coeff (R 52) 0=14) (b52 : coeff (R 52) 1=14)
    (c52 : coeff (R 52) 2=17) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have hk52 : K 52≤1 := actual_suffix_bound R h (52 : Fin 228) 3
  have hk54 : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  have hk55 : K 55≤1 := actual_suffix_bound R h (55 : Fin 228) 3
  have row52 := split_three (R 52) (hw (52 : Fin 228))
  rw [a52,b52,c52] at row52
  change R 52=14::14::17::S 52 at row52
  have edge52 := h 52 (by decide)
  change Accept (rightFrame (tableFrame 52) 1 5 10)
    ([14,14]++R 52) ([10,10]++R 53) at edge52
  rw [row52] at edge52
  have out53 := high_three (tableFrame 52) 14 14 14 17 1 5 10
    (S 52) (R 53) rfl rfl (hw (53 : Fin 228)) edge52
  change
    highPairValue 14 14 1 ((14+(17+K 52)/10)/10)=coeff (R 53) 0 ∧
    highPairValue 14 14 1 ((17+K 52)/10)=coeff (R 53) 1 ∧
    highPairValue 14 17 1 (K 52)=C 53 at out53
  have q52 : (17+K 52)/10=1 := by omega
  have a53 : coeff (R 53) 0=10 := by
    simpa only [q52,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out53.1.symm
  have b53 : coeff (R 53) 1=10 := by
    simpa only [q52,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out53.2.1.symm
  have c53 : C 53=13 := by
    simpa only [highPairValue,q52,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out53.2.2.symm
  have selected :=
    N76RightPhaseFiftyFourTwoSecondCut.right228_phase53_prefix1010_small_third_options
      R h hw a53 b53 (by change C 53≤14; omega)
  change (C 53=9 ∧ K 53=1) ∨ (C 53=10 ∧ K 53=1) ∨
    (C 53=11 ∧ K 53=1) ∨ C 53=12 ∨ (C 53=13 ∧ K 53=0) at selected
  have zero53 : K 53=0 := by
    rcases selected with h9|h10|h11|h12|h13 <;> omega
  clear out53 selected

  have row53 := split_three (R 53) (hw (53 : Fin 228))
  rw [a53,b53] at row53
  change R 53=10::10::C 53::S 53 at row53
  rw [c53] at row53
  let L : Nat := if exitCarry (S 52) 1=0 then 4 else 5
  have whole52 :
      window (14::14::14::14::17::S 52) 1 0 [L] [5] []=
        [10,10,10,10,13]++S 53++[5] := by
    have actual := edge52.2.2.1
    rw [row53] at actual
    change window (14::14::14::14::17::S 52) 1 0
      (if exitCarry (S 52) 1=0 then [4] else [5])
      (if exitCarry (14::14::14::14::17::S 52).reverse 0=0
        then [5] else [5])
      (if exitCarry (S 52) 1=0 then [] else [])=
        []++([10,10]++10::10::13::S 53)++[5] at actual
    by_cases low : exitCarry (S 52) 1=0
    all_goals
      simpa only [L,low,if_pos,if_neg,ite_self,List.append_nil,
        List.cons_append,List.nil_append] using actual
  have suffix52 := congrArg (fun W : List Nat => W.drop 5) whole52
  change (window (14::14::14::14::17::S 52) 1 0 [L] [5] []).drop 5=
    ([10,10,10,10,13]++S 53++[5]).drop 5 at suffix52
  simp only [shifted_window_cons,List.drop_succ_cons,List.drop_zero,
    List.cons_append,List.nil_append,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    at suffix52
  change window (S 52) 1 0 [L] [(17+K 52)%10] []=S 53++[5] at suffix52
  have rem52 : (17+K 52)%10=7+K 52 := by omega
  rw [rem52] at suffix52
  have first52 :
      7≤(window (S 52) 1 0 [L] [7+K 52] []).headD 0 := by
    cases row : S 52 with
    | nil =>
      have emptyL : L=5 := by
        unfold L
        rw [row]
        rfl
      rw [row,emptyL]
      change 7≤5+(7+K 52)
      omega
    | cons x T =>
      rw [row,shifted_window_cons]
      change 7≤(x+1)%10+(7+K 52)
      omega
  rw [suffix52] at first52
  have longAndFourth :
      4≤(R (53 : Nat)).length ∧ 7≤coeff (R 53) 3 := by
    cases row : S 53 with
    | nil =>
      rw [row] at first52
      change 7≤5 at first52
      omega
    | cons d T =>
      rw [row] at first52
      change 7≤d at first52
      rw [row53,row]
      constructor
      · simp only [List.length_cons]
        omega
      · exact first52
  clear edge52 whole52 suffix52 first52

  let D : Nat := coeff (R 53) 3
  let T : List Nat := (R 53).drop 4
  let E : Nat := exitCarry T.reverse (tableFrame 53).highIn
  have he : E≤1 := actual_suffix_bound R h (53 : Fin 228) 4
  have hd : 7≤D := longAndFourth.2
  have row53four := split_four (R 53) longAndFourth.1
  rw [a53,b53] at row53four
  change R 53=10::10::C 53::D::T at row53four
  rw [c53] at row53four
  have tail53 : S 53=D::T := by
    change (R 53).drop 3=D::T
    rw [row53four]
    rfl
  have quotient53 : (D+E)/10=0 := by
    have same := zero53
    change exitCarry (S 53).reverse 0=0 at same
    rw [tail53,reverse_exit] at same
    exact same
  have dsmall : D+E≤9 := by omega

  have edge53 := h 53 (by decide)
  change Accept (rightFrame (tableFrame 53) 1 1 2)
    ([10,10]++R 53) ([2,2]++R 54) at edge53
  rw [row53] at edge53
  have long54 : 4<([2,2]++R (54 : Nat)).length := by
    have width54 : 3≤(R (54 : Nat)).length := hw (54 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair54 := actual_low_value (tableFrame 53) [10,10,10] (S 53)
    ([2,2]++R 54) 10 13 1 1 2 2 rfl rfl (by omega) edge53
  change lowJointValue 10 13 1 (K 53)=
    (coeff (R 54) 0,coeff (R 54) 1) at pair54
  have fixed54 : (2,7)=(coeff (R 54) 0,coeff (R 54) 1) := by
    simpa only [zero53,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using pair54
  have a54 : coeff (R 54) 0=2 := (congrArg Prod.fst fixed54).symm
  have b54 : coeff (R 54) 1=7 := (congrArg Prod.snd fixed54).symm
  rw [tail53] at edge53
  have inner54 := actual_low_value (tableFrame 53) [10,10,10,10] T
    ([2,2]++R 54) 13 D 1 1 2 3 rfl rfl long54 edge53
  change lowJointValue 13 D 1 E=(coeff (R 54) 1,C 54) at inner54
  have c54eq := congrArg Prod.snd inner54
  change (D+(13+1)/10)%10+(D+E)%10=C 54 at c54eq
  simp only [Nat.reduceAdd,Nat.reduceDiv] at c54eq
  have c54bound : C 54≤18 := by
    have r1 : (D+1)%10<10 := Nat.mod_lt _ (by decide)
    have r2 : (D+E)%10<10 := Nat.mod_lt _ (by decide)
    omega
  clear edge53 pair54 fixed54 inner54

  have row54 := split_three (R 54) (hw (54 : Fin 228))
  rw [a54,b54] at row54
  change R 54=2::7::C 54::S 54 at row54
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have out55 := high_three (tableFrame 54) 2 2 7 (C 54) 0 2 4
    (S 54) (R 55) rfl rfl (hw (55 : Fin 228)) edge54
  change
    highPairValue 2 2 0 ((7+(C 54+K 54)/10)/10)=coeff (R 55) 0 ∧
    highPairValue 2 7 0 ((C 54+K 54)/10)=coeff (R 55) 1 ∧
    highPairValue 7 (C 54) 0 (K 54)=C 55 at out55
  have q54bound : (C 54+K 54)/10≤1 := by omega
  have outer54 : (7+(C 54+K 54)/10)/10=0 := by omega
  have a55 : coeff (R 55) 0=4 := by
    simpa only [outer54,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.1.symm
  have b55 : coeff (R 55) 1=9 := by
    simpa only [highPairValue,outer54,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.2.1.symm
  have third55 := out55.2.2
  change (C 54+(7+0)/10)%10+
    (7+(C 54+K 54)/10)%10=C 55 at third55
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at third55
  have c55range := moving53_then_high54_large_third
    D E (K 54) (C 54) (C 55) hd he hk54 dsmall c54eq third55
  clear edge54 out55 third55 row54

  have row55 := split_three (R 55) (hw (55 : Fin 228))
  rw [a55,b55] at row55
  change R 55=4::9::C 55::S 55 at row55
  have edge55 := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55
  rw [row55] at edge55
  have out56 := low_three (tableFrame 55) 4 4 9 (C 55) 0 4 8
    (S 55) (R 56) rfl rfl (hw (56 : Fin 228)) edge55
  change lowJointValue 4 9 0 ((C 55+K 55)/10)=
      (coeff (R 56) 0,coeff (R 56) 1) ∧
    lowJointValue 9 (C 55) 0 (K 55)=
      (coeff (R 56) 1,C 56) at out56
  have q55 : (C 55+K 55)/10=1 := by omega
  have first56 := congrArg Prod.fst out56.1
  have a56 : coeff (R 56) 0=9 := by
    simpa only [q55,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using first56.symm
  clear edge55 out56 first56 row55
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have cap56 : (capA 0 R ret (56 : Fin 228) : Nat)=9 := by
    change (R 56).headD 0=9
    simpa only [coeff_zero] using a56
  exact phase56_head_nine_impossible (capA 0 R ret) (capB 0 R ret) orbit cap56

end N76RightPhaseFiftyTwoPrefix141417Cut

#print axioms N76RightPhaseFiftyTwoPrefix141417Cut.right228_phase52_prefix141417_impossible
