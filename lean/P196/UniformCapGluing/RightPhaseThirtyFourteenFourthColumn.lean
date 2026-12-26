import P196.UniformCapGluing.RightPhaseThirtyFourteenTrace
import P196.UniformCapGluing.RightPhaseThirtyColumn14Arithmetic

/-!
SOURCE ONLY, UNCOMPILED.
Actual fourth-column adapter for the phase30-third14 branch of the
accepted original phase23-small trace. It uses the original right-cap
edges, independent phase widths>=4, and actual reverse suffix exits.
The six pre-moving carry variables are exits after four coefficients;
the five post-moving variables are exits after three coefficients.
They are never replaced by unrelated binary ports.

The conclusion forces phase25 third/fourth9, fourth18 at26..30,
phase31 third14, phase32 third9 and four actual carry equalities.
This finite necessary trace does not by itself exclude a cap or settle196.
Copied projection support and the accepted trace receive no new credit.
-/
namespace N76RightPhaseThirtyFourteenFourthColumn
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact projection support copy; zero new mathematical credit. -/
private theorem low_arithmetic (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm⟩
  · simp [localStep,hc] at hs

/- Exact projection support copy; zero new mathematical credit. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact projection support copy; zero new mathematical credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact projection support copy; zero new mathematical credit. -/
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

/- Exact projection support copy; zero new mathematical credit. -/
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

/- Exact projection support copy; zero new mathematical credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact projection support copy; zero new mathematical credit. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact projection support copy; zero new mathematical credit. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact projection support copy; zero new mathematical credit. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact projection support copy; zero new mathematical credit. -/
private theorem actual_local_edge
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) (t : Fin 228) :
    LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
      (coeff (R t) 0) (coeff (R t) 1)
      (coeff (R ((t.val+1)%228)) 0) (coeff (R ((t.val+1)%228)) 1) := by
  have ret := returning_right R h
  have edge := returning_right_prefix_orbit (0 : Fin 2) R ret hw t
  change LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
    ((R t).headD 0) ((R t).tail.headD 0)
    ((R ((t.val+1)%228)).headD 0) ((R ((t.val+1)%228)).tail.headD 0) at edge
  simpa only [coeff_zero,coeff_one] using edge

/- Exact projection support copy; zero new mathematical credit. -/
private theorem high18_large_third (q k y : Nat)
    (ql : 16≤q) (qu : q≤18) (hk : k≤1)
    (he : highPairValue 18 q 0 k=y) : y=q := by
  have quotient : (q+k)/10=1 := by omega
  have remainder : (q+1)%10=q-9 := by omega
  change (q+1)%10+(18+(q+k)/10)%10=y at he
  rw [quotient,remainder] at he
  have reduced : q-9+9=y := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  omega

/- Exact projection support copy; zero new mathematical credit. -/
private theorem high16_middle_third (q k y : Nat)
    (ql : 13≤q) (qu : q≤18) (hk : k≤1)
    (he : highPairValue 16 q 1 k=y) : y+2=q := by
  have quotient : (q+k)/10=1 := by omega
  have remainder : (q+1)%10=q-9 := by omega
  change (q+1)%10+(16+(q+k)/10)%10=y at he
  rw [quotient,remainder] at he
  have reduced : q-9+7=y := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  omega

/- Exact projection support copy; zero new mathematical credit. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- Exact projection support copy; zero new mathematical credit. -/
private theorem fourth_exit (V : List Nat) (hv : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  have row := split_four V hv
  have tail : V.drop 3=coeff V 3::V.drop 4 :=
    congrArg (fun W : List Nat => W.drop 3) row
  rw [tail,reverse_exit]

/-- Necessary actual next-column rigidity in the surviving third14 case. -/
theorem right228_phase23_small_phase30_fourteen_actual_fourth_column
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2≤8) (c30fourteen : coeff (R 30) 2=14) :
    coeff (R 25) 2=9 ∧ coeff (R 25) 3=9 ∧
    coeff (R 26) 3=18 ∧ coeff (R 27) 3=18 ∧
    coeff (R 28) 3=18 ∧ coeff (R 29) 3=18 ∧ coeff (R 30) 3=18 ∧
    coeff (R 31) 2=14 ∧ coeff (R 32) 2=9 ∧
    exitCarry ((R 25).drop 4).reverse (tableFrame 25).highIn=0 ∧
    exitCarry ((R 27).drop 4).reverse (tableFrame 27).highIn=1 ∧
    exitCarry ((R 29).drop 4).reverse (tableFrame 29).highIn=1 ∧
    exitCarry ((R 31).drop 3).reverse (tableFrame 31).highIn=0 := by
  have hw3 (p : Fin 228) : 3≤(R p).length := by have hp := hw p; omega
  have zlen (p : Nat) (hp : p<228) (v : Nat) :
      5<([v,v]++R p).length := by
    have lengthp : 4≤(R p).length := hw ⟨p,hp⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let C := fun p : Nat => coeff (R p) 2
  let D := fun p : Nat => coeff (R p) 3
  let S := fun p : Nat => (R p).drop 3
  let T := fun p : Nat => (R p).drop 4
  let K := fun p : Nat => exitCarry (S p).reverse (tableFrame p).highIn
  let E := fun p : Nat => exitCarry (T p).reverse (tableFrame p).highIn
  have row4 (p : Nat) (hp : p<228) :
      R p=coeff (R p) 0::coeff (R p) 1::C p::D p::T p :=
    split_four (R p) (hw ⟨p,hp⟩)
  have cbound (p : Nat) (hp : p<228) : C p≤18 :=
    (h p hp).1 (C p) (by rw [row4 p hp]; simp)
  have dbound (p : Nat) (hp : p<228) : D p≤18 :=
    (h p hp).1 (D p) (by rw [row4 p hp]; simp)
  have trace :=
    N76RightPhaseTwentyThreeSmallToThirty.right228_phase23_prefix1013_small_to_phase30_prefix26
      R h hw3 a23 b23 c23
  dsimp only at trace
  obtain ⟨choices,a26,b26,a27,b27,a28,b28,a29,b29,a30,b30,
    relation,_lower30,_upper30⟩ := trace
  change C 25=8 ∨ C 25=9 at choices
  have c30 : C 30=14 := c30fourteen
  have weighted : C 30+61=8*C 25+4*K 25+2*K 27+K 29 := relation
  have k25 : K 25≤1 := actual_suffix_bound R h (25 : Fin 228) 3
  have k27 : K 27≤1 := actual_suffix_bound R h (27 : Fin 228) 3
  have k29 : K 29≤1 := actual_suffix_bound R h (29 : Fin 228) 3
  have c25 : C 25=9 := by rcases choices with hc|hc <;> omega
  have zero25 : K 25=0 := by omega
  have one27 : K 27=1 := by omega
  have one29 : K 29=1 := by omega
  obtain ⟨_choices23,head24,head25,_head29,_head30,_lower23⟩ :=
    N76RightPhaseTwentyThreeToThirty.right228_phase23_small_to_phase30
      R h hw3 (by omega)
  have a25 : coeff (R 25) 0=4 := by omega
  have ret := returning_right R h
  have b25bound : coeff (R 25) 1≤18 := by
    change (R 25).tail.headD 0≤18
    exact Nat.le_of_lt_succ (capB 0 R ret (25 : Fin 228)).isLt
  have local25 := actual_local_edge R h hw3 (25 : Fin 228)
  change LocalEdge false false 4 (coeff (R 25) 0) (coeff (R 25) 1)
    (coeff (R 26) 0) (coeff (R 26) 1) at local25
  rw [a25,a26,b26] at local25
  obtain ⟨port25,port25bound,head26,second26⟩ :=
    low_arithmetic 4 4 (coeff (R 25) 1) 8 18 local25
  change 8=4+(4+(coeff (R 25) 1+port25)/10)%10 at head26
  change 18=coeff (R 25) 1%10+(coeff (R 25) 1+port25)%10 at second26
  have b25 : coeff (R 25) 1=9 := by omega
  have e25 : E 25≤1 := actual_suffix_bound R h (25 : Fin 228) 4
  have e26 : E 26≤1 := actual_suffix_bound R h (26 : Fin 228) 4
  have e27 : E 27≤1 := actual_suffix_bound R h (27 : Fin 228) 4
  have e28 : E 28≤1 := actual_suffix_bound R h (28 : Fin 228) 4
  have e29 : E 29≤1 := actual_suffix_bound R h (29 : Fin 228) 4
  have e30 : E 30≤1 := actual_suffix_bound R h (30 : Fin 228) 4
  have k31 : K 31≤1 := actual_suffix_bound R h (31 : Fin 228) 3
  have k32 : K 32≤1 := actual_suffix_bound R h (32 : Fin 228) 3
  have k33 : K 33≤1 := actual_suffix_bound R h (33 : Fin 228) 3
  have k34 : K 34≤1 := actual_suffix_bound R h (34 : Fin 228) 3
  have k35 : K 35≤1 := actual_suffix_bound R h (35 : Fin 228) 3
  have rel25 : K 25=(D 25+E 25)/10 :=
    fourth_exit (R 25) (hw (25 : Fin 228)) (tableFrame 25).highIn
  have rel27 : K 27=(D 27+E 27)/10 :=
    fourth_exit (R 27) (hw (27 : Fin 228)) (tableFrame 27).highIn
  have rel29 : K 29=(D 29+E 29)/10 :=
    fourth_exit (R 29) (hw (29 : Fin 228)) (tableFrame 29).highIn
  have row25 := row4 25 (by decide)
  rw [a25,b25,c25] at row25
  have edge25 := h 25 (by decide)
  change Accept (rightFrame (tableFrame 25) 0 4 8)
    ([4,4]++R 25) ([8,8]++R 26) at edge25
  rw [row25] at edge25
  have e25c := actual_low_value (tableFrame 25) [4,4,4] (D 25::T 25)
    ([8,8]++R 26) 9 9 0 4 8 3
    (by rfl) (by rfl) (by have hz := zlen 26 (by decide) 8; omega) edge25
  rw [reverse_exit] at e25c
  change lowJointValue 9 9 0 ((D 25+E 25)/10)=(coeff (R 26) 1,C 26) at e25c
  rw [← rel25,zero25] at e25c
  have c26 : C 26=18 := by
    have second := congrArg Prod.snd e25c
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using second.symm
  have e25d := actual_low_value (tableFrame 25) [4,4,4,9] (T 25)
    ([8,8]++R 26) 9 (D 25) 0 4 8 4
    (by rfl) (by rfl) (zlen 26 (by decide) 8) edge25
  change lowJointValue 9 (D 25) 0 (E 25)=(C 26,D 26) at e25d
  have snd25 := congrArg Prod.snd e25d
  change D 25%10+(D 25+E 25)%10=D 26 at snd25
  have h26 : D 26=2*D 25+E 25 := by omega
  have row26 := row4 26 (by decide)
  rw [a26,b26,c26] at row26
  have edge26 := h 26 (by decide)
  change Accept (rightFrame (tableFrame 26) 0 8 16)
    ([8,8]++R 26) ([16,16]++R 27) at edge26
  rw [row26] at edge26
  have e26c := actual_high_value (tableFrame 26) [8,8,8] (D 26::T 26)
    ([16,16]++R 27) 18 18 0 8 16 4
    (by rfl) (by rfl) (by have hz := zlen 27 (by decide) 16; omega) edge26
  rw [reverse_exit] at e26c
  change highPairValue 18 18 0 ((D 26+E 26)/10)=C 27 at e26c
  have div26bound : (D 26+E 26)/10≤1 := by have hd := dbound 26 (by decide); omega
  have c27 : C 27=18 :=
    high18_large_third 18 ((D 26+E 26)/10) (C 27)
      (by decide) (by decide) div26bound e26c
  have e26d := actual_high_value (tableFrame 26) [8,8,8,18] (T 26)
    ([16,16]++R 27) 18 (D 26) 0 8 16 5
    (by rfl) (by rfl) (zlen 27 (by decide) 16) edge26
  change (D 26+1)%10+(18+(D 26+E 26)/10)%10=D 27 at e26d
  have h27 : D 27=(D 26+1)%10+8+(D 26+E 26)/10 := by omega
  have row27 := row4 27 (by decide)
  rw [a27,b27,c27] at row27
  have edge27 := h 27 (by decide)
  change Accept (rightFrame (tableFrame 27) 1 7 14)
    ([16,16]++R 27) ([14,14]++R 28) at edge27
  rw [row27] at edge27
  have e27c := actual_low_value (tableFrame 27) [16,16,16] (D 27::T 27)
    ([14,14]++R 28) 17 18 1 7 14 3
    (by rfl) (by rfl) (by have hz := zlen 28 (by decide) 14; omega) edge27
  rw [reverse_exit] at e27c
  change lowJointValue 17 18 1 ((D 27+E 27)/10)=(coeff (R 28) 1,C 28) at e27c
  rw [← rel27,one27] at e27c
  have c28 : C 28=18 := by
    have second := congrArg Prod.snd e27c
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using second.symm
  have e27d := actual_low_value (tableFrame 27) [16,16,16,17] (T 27)
    ([14,14]++R 28) 18 (D 27) 1 7 14 4
    (by rfl) (by rfl) (zlen 28 (by decide) 14) edge27
  have snd27 := congrArg Prod.snd e27d
  change (D 27+1)%10+(D 27+E 27)%10=D 28 at snd27
  have h28 : D 28+19=2*D 27+E 27 := by
    have hd := dbound 27 (by decide)
    omega
  have row28 := row4 28 (by decide)
  rw [a28,b28,c28] at row28
  have edge28 := h 28 (by decide)
  change Accept (rightFrame (tableFrame 28) 1 5 10)
    ([14,14]++R 28) ([10,10]++R 29) at edge28
  rw [row28] at edge28
  have e28c := actual_high_value (tableFrame 28) [14,14,14] (D 28::T 28)
    ([10,10]++R 29) 16 18 1 5 10 4
    (by rfl) (by rfl) (by have hz := zlen 29 (by decide) 10; omega) edge28
  rw [reverse_exit] at e28c
  change highPairValue 16 18 1 ((D 28+E 28)/10)=C 29 at e28c
  have div28bound : (D 28+E 28)/10≤1 := by have hd := dbound 28 (by decide); omega
  have c29relation := high16_middle_third 18 ((D 28+E 28)/10) (C 29)
    (by decide) (by decide) div28bound e28c
  have c29 : C 29=16 := by omega
  have e28d := actual_high_value (tableFrame 28) [14,14,14,16] (T 28)
    ([10,10]++R 29) 18 (D 28) 1 5 10 5
    (by rfl) (by rfl) (zlen 29 (by decide) 10) edge28
  change (D 28+1)%10+(18+(D 28+E 28)/10)%10=D 29 at e28d
  have h29 : D 29=(D 28+1)%10+8+(D 28+E 28)/10 := by omega
  have row29 := row4 29 (by decide)
  rw [a29,b29,c29] at row29
  have edge29 := h 29 (by decide)
  change Accept (rightFrame (tableFrame 29) 1 1 2)
    ([10,10]++R 29) ([2,2]++R 30) at edge29
  rw [row29] at edge29
  have e29d := actual_low_value (tableFrame 29) [10,10,10,12] (T 29)
    ([2,2]++R 30) 16 (D 29) 1 1 2 4
    (by rfl) (by rfl) (zlen 30 (by decide) 2) edge29
  have snd29 := congrArg Prod.snd e29d
  change (D 29+1)%10+(D 29+E 29)%10=D 30 at snd29
  have h30 : D 30+19=2*D 29+E 29 := by
    have hd := dbound 29 (by decide)
    omega
  have row30 := row4 30 (by decide)
  rw [a30,b30,c30] at row30
  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  have e30c := actual_high_value (tableFrame 30) [2,2,2,6] (T 30)
    ([4,4]++R 31) 14 (D 30) 0 2 4 4
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30
  change (D 30+1)%10+(14+(D 30+E 30)/10)%10=C 31 at e30c
  have div30bound : (D 30+E 30)/10≤1 := by have hd := dbound 30 (by decide); omega
  have h31 : C 31=(D 30+1)%10+4+(D 30+E 30)/10 := by omega
  have later := N76RightPhaseThirtyFourteenTrace.right228_phase30_prefix2614_trace
    R h hw3 a30 b30 c30fourteen
  obtain ⟨a31,b31,a32,b32,a33,b33,a34,b34,a35,b35,a36,_a37⟩ := later
  have row31 := split_three (R 31) (hw3 (31 : Fin 228))
  rw [a31,b31] at row31
  change R 31=8::11::C 31::S 31 at row31
  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  rw [row31] at edge31
  have e31c := actual_low_value (tableFrame 31) [4,4,8] (S 31)
    ([8,8]++R 32) 11 (C 31) 0 4 8 3
    (by rfl) (by rfl) (by have hz := zlen 32 (by decide) 8; omega) edge31
  have first31 := congrArg Prod.fst e31c
  have second31 := congrArg Prod.snd e31c
  change 1+(11+(C 31+K 31)/10)%10=coeff (R 32) 1 at first31
  change (C 31+1)%10+(C 31+K 31)%10=C 32 at second31
  rw [b32] at first31
  have q31 : (C 31+K 31)/10=1 := by
    have hc := cbound 31 (by decide)
    omega
  have h32 : C 32+19=2*C 31+K 31 := by
    have hc := cbound 31 (by decide)
    omega
  have row32 := split_three (R 32) (hw3 (32 : Fin 228))
  rw [a32,b32] at row32
  change R 32=17::3::C 32::S 32 at row32
  have edge32 := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32
  rw [row32] at edge32
  have e32c := actual_high_value (tableFrame 32) [8,8,17] (S 32)
    ([16,16]++R 33) 3 (C 32) 0 8 16 4
    (by rfl) (by rfl) (by have hz := zlen 33 (by decide) 16; omega) edge32
  change C 32%10+(3+(C 32+K 32)/10)%10=C 33 at e32c
  have h33 : C 33=C 32%10+3+(C 32+K 32)/10 := by
    have hc := cbound 32 (by decide)
    omega
  have row33 := split_three (R 33) (hw3 (33 : Fin 228))
  rw [a33,b33] at row33
  change R 33=16::11::C 33::S 33 at row33
  have edge33 := h 33 (by decide)
  change Accept (rightFrame (tableFrame 33) 1 7 14)
    ([16,16]++R 33) ([14,14]++R 34) at edge33
  rw [row33] at edge33
  have e33c := actual_low_value (tableFrame 33) [16,16,16] (S 33)
    ([14,14]++R 34) 11 (C 33) 1 7 14 3
    (by rfl) (by rfl) (by have hz := zlen 34 (by decide) 14; omega) edge33
  have first33 := congrArg Prod.fst e33c
  have second33 := congrArg Prod.snd e33c
  change 2+(11+(C 33+K 33)/10)%10=coeff (R 34) 1 at first33
  change (C 33+1)%10+(C 33+K 33)%10=C 34 at second33
  rw [b34] at first33
  have q33 : (C 33+K 33)/10=1 := by
    have hc := cbound 33 (by decide)
    omega
  have h34 : C 34+19=2*C 33+K 33 := by
    have hc := cbound 33 (by decide)
    omega
  have row34 := split_three (R 34) (hw3 (34 : Fin 228))
  rw [a34,b34] at row34
  change R 34=14::4::C 34::S 34 at row34
  have edge34 := h 34 (by decide)
  change Accept (rightFrame (tableFrame 34) 1 5 10)
    ([14,14]++R 34) ([10,10]++R 35) at edge34
  rw [row34] at edge34
  have e34c := actual_high_value (tableFrame 34) [14,14,14] (S 34)
    ([10,10]++R 35) 4 (C 34) 1 5 10 4
    (by rfl) (by rfl) (by have hz := zlen 35 (by decide) 10; omega) edge34
  change C 34%10+(4+(C 34+K 34)/10)%10=C 35 at e34c
  have h35 : C 35=C 34%10+4+(C 34+K 34)/10 := by
    have hc := cbound 34 (by decide)
    omega
  have row35 := split_three (R 35) (hw3 (35 : Fin 228))
  rw [a35,b35] at row35
  change R 35=10::9::C 35::S 35 at row35
  have edge35 := h 35 (by decide)
  change Accept (rightFrame (tableFrame 35) 1 1 2)
    ([10,10]++R 35) ([2,2]++R 36) at edge35
  rw [row35] at edge35
  have e35a := actual_low_value (tableFrame 35) [10,10] (C 35::S 35)
    ([2,2]++R 36) 10 9 1 1 2 2
    (by rfl) (by rfl) (by have hz := zlen 36 (by decide) 2; omega) edge35
  rw [reverse_exit] at e35a
  have first35 := congrArg Prod.fst e35a
  change 1+(10+(9+(C 35+K 35)/10)/10)%10=coeff (R 36) 0 at first35
  rw [a36] at first35
  have q35 : (C 35+K 35)/10=1 := by
    have hc := cbound 35 (by decide)
    omega
  have rigid := N76RightPhaseThirtyColumn14Arithmetic.column_equations_force_next_nine
    (D 25) (D 26) (D 27) (D 28) (D 29) (D 30)
    (C 31) (C 32) (C 33) (C 34) (C 35)
    (E 25) (E 26) (E 27) (E 28) (E 29) (E 30)
    (K 31) (K 32) (K 33) (K 34) (K 35)
    e25 e26 e27 e28 e29 e30 k31 k32 k33 k34 k35
    (dbound 26 (by decide)) (dbound 28 (by decide)) (dbound 30 (by decide))
    h26 h27 h28 h29 h30 h31 q31 h32 h33 q33 h34 h35 q35
  exact ⟨c25,rigid⟩

end N76RightPhaseThirtyFourteenFourthColumn
#print axioms N76RightPhaseThirtyFourteenFourthColumn.right228_phase23_small_phase30_fourteen_actual_fourth_column
