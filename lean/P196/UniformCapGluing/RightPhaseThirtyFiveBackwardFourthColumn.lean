import P196.UniformCapGluing.RightPhaseThirtyFiveFourthColumn

/-!
SOURCE ONLY, UNCOMPILED.
Necessary backward fourth-column restriction in the original phase23-small
branch when the phase30 third coefficient is5. The accepted weighted trace
forces C25=8 and actual K25=0,K27=1,K29=0. Actual edges25..29 then transport
the fourth coefficient; the pending phase30-five forward restriction
leaves only D25 in {2,3,4,6,8,9}.
All widths are independently at least4. Carries retain their original
suffix and table inlet. This does not exclude the entire branch or settle196.
Copied projection support receives no new mathematical credit.
-/
namespace N76RightPhaseThirtyFiveBackwardFourthColumn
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

/- Exact reused private support: low_arithmetic; zero new credit. -/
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

/- Exact reused private support: returning_right; zero new credit. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact reused private support: reverse_exit; zero new credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact reused private support: actual_high_value; zero new credit. -/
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

/- Exact reused private support: actual_low_value; zero new credit. -/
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

/- Exact reused private support: actual_suffix_bound; zero new credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact reused private support: split_three; zero new credit. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact reused private support: coeff_zero; zero new credit. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact reused private support: coeff_one; zero new credit. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact reused private support: actual_local_edge; zero new credit. -/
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

/- Exact reused private support: high18_large_third; zero new credit. -/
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

/- Exact reused private support: high16_middle_third; zero new credit. -/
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

/- Exact reused private support: split_four; zero new credit. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- Exact reused private support: fourth_exit; zero new credit. -/
private theorem fourth_exit (V : List Nat) (hv : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  have row := split_four V hv
  have tail : V.drop 3=coeff V 3::V.drop 4 :=
    congrArg (fun W : List Nat => W.drop 3) row
  rw [tail,reverse_exit]

private theorem back29 (d e next : Nat)
    (he : e≤1) (zero : (d+e)/10=0)
    (edge : next=(d+1)%10+(d+e)%10)
    (selected : next=9 ∨ next=18) :
    d=4 ∨ d=8 ∨ d=9 := by
  rcases selected with hn|hn <;> omega

private theorem back28 (d e next : Nat)
    (hd : d≤18) (he : e≤1)
    (edge : next=(d+1)%10+4+(d+e)/10)
    (selected : next=4 ∨ next=8 ∨ next=9) :
    d=3 ∨ d=4 ∨ d=9 ∨ d=12 ∨ d=13 := by
  have qone : (d+1)/10=0 ∨ (d+1)/10=1 := by omega
  have qcarry : (d+e)/10=0 ∨ (d+e)/10=1 := by omega
  rcases qone with hqone|hqone <;>
    rcases qcarry with hqcarry|hqcarry <;>
      rcases selected with hn|hn|hn <;> omega

private theorem back27 (d e next : Nat)
    (he : e≤1) (edge : next+19=2*d+e)
    (selected : next=3 ∨ next=4 ∨ next=9 ∨ next=12 ∨ next=13) :
    d=11 ∨ d=14 ∨ d=15 ∨ d=16 := by
  rcases selected with hn|hn|hn|hn|hn <;> omega

private theorem back26 (d e next : Nat)
    (hd : d≤18) (he : e≤1)
    (edge : next=(d+1)%10+6+(d+e)/10)
    (selected : next=11 ∨ next=14 ∨ next=15 ∨ next=16) :
    d=4 ∨ d=7 ∨ d=8 ∨ d=13 ∨ d=16 ∨ d=17 ∨ d=18 := by
  have qone : (d+1)/10=0 ∨ (d+1)/10=1 := by omega
  have qcarry : (d+e)/10=0 ∨ (d+e)/10=1 := by omega
  rcases qone with hqone|hqone <;>
    rcases qcarry with hqcarry|hqcarry <;>
      rcases selected with hn|hn|hn|hn <;> omega

private theorem back25 (d e next : Nat)
    (he : e≤1) (edge : next=2*d+e)
    (selected : next=4 ∨ next=7 ∨ next=8 ∨ next=13 ∨
      next=16 ∨ next=17 ∨ next=18) :
    d=2 ∨ d=3 ∨ d=4 ∨ d=6 ∨ d=8 ∨ d=9 := by
  rcases selected with hn|hn|hn|hn|hn|hn|hn <;> omega

/-- Necessary phase25 fourth-coefficient alternatives for the original
phase23-small trace and actual phase30-third5 branch. -/
theorem right228_phase23_small_phase30_five_phase25_fourth
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2≤8) (c30five : coeff (R 30) 2=5) :
    coeff (R 25) 3=2 ∨ coeff (R 25) 3=3 ∨ coeff (R 25) 3=4 ∨
    coeff (R 25) 3=6 ∨ coeff (R 25) 3=8 ∨ coeff (R 25) 3=9 := by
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
  have dbound (p : Nat) (hp : p<228) : D p≤18 :=
    (h p hp).1 (D p) (by rw [row4 p hp]; simp)
  have trace :=
    N76RightPhaseTwentyThreeSmallToThirty.right228_phase23_prefix1013_small_to_phase30_prefix26
      R h hw3 a23 b23 c23
  dsimp only at trace
  obtain ⟨choices,a26,b26,a27,b27,a28,b28,a29,b29,a30,b30,
    relation,_lower30,_upper30⟩ := trace
  change C 25=8 ∨ C 25=9 at choices
  have c30 : C 30=5 := c30five
  have weighted : C 30+61=8*C 25+4*K 25+2*K 27+K 29 := relation
  have k25 : K 25≤1 := actual_suffix_bound R h (25 : Fin 228) 3
  have k27 : K 27≤1 := actual_suffix_bound R h (27 : Fin 228) 3
  have k29 : K 29≤1 := actual_suffix_bound R h (29 : Fin 228) 3
  have c25 : C 25=8 := by rcases choices with hc|hc <;> omega
  have zero25 : K 25=0 := by omega
  have one27 : K 27=1 := by omega
  have zero29 : K 29=0 := by omega
  obtain ⟨_choices23,head24,head25,_head29,_head30,_lower23⟩ :=
    N76RightPhaseTwentyThreeToThirty.right228_phase23_small_to_phase30
      R h hw3 (by omega)
  have a25 : coeff (R 25) 0=4 := by omega
  have ret := returning_right R h
  have b25bound : coeff (R 25) 1≤18 := by
    rw [coeff_one]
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
    ([8,8]++R 26) 9 8 0 4 8 3
    (by rfl) (by rfl) (by have hz := zlen 26 (by decide) 8; omega) edge25
  rw [reverse_exit] at e25c
  change lowJointValue 9 8 0 ((D 25+E 25)/10)=(coeff (R 26) 1,C 26) at e25c
  rw [← rel25,zero25] at e25c
  have c26 : C 26=16 := by
    have second := congrArg Prod.snd e25c
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using second.symm
  have e25d := actual_low_value (tableFrame 25) [4,4,4,9] (T 25)
    ([8,8]++R 26) 8 (D 25) 0 4 8 4
    (by rfl) (by rfl) (zlen 26 (by decide) 8) edge25
  change lowJointValue 8 (D 25) 0 (E 25)=(C 26,D 26) at e25d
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
    ([16,16]++R 27) 18 16 0 8 16 4
    (by rfl) (by rfl) (by have hz := zlen 27 (by decide) 16; omega) edge26
  rw [reverse_exit] at e26c
  change highPairValue 18 16 0 ((D 26+E 26)/10)=C 27 at e26c
  have div26bound : (D 26+E 26)/10≤1 := by have hd := dbound 26 (by decide); omega
  have c27 : C 27=16 :=
    high18_large_third 16 ((D 26+E 26)/10) (C 27)
      (by decide) (by decide) div26bound e26c
  have e26d := actual_high_value (tableFrame 26) [8,8,8,18] (T 26)
    ([16,16]++R 27) 16 (D 26) 0 8 16 5
    (by rfl) (by rfl) (zlen 27 (by decide) 16) edge26
  change (D 26+1)%10+(16+(D 26+E 26)/10)%10=D 27 at e26d
  have h27 : D 27=(D 26+1)%10+6+(D 26+E 26)/10 := by omega
  have row27 := row4 27 (by decide)
  rw [a27,b27,c27] at row27
  have edge27 := h 27 (by decide)
  change Accept (rightFrame (tableFrame 27) 1 7 14)
    ([16,16]++R 27) ([14,14]++R 28) at edge27
  rw [row27] at edge27
  have e27c := actual_low_value (tableFrame 27) [16,16,16] (D 27::T 27)
    ([14,14]++R 28) 17 16 1 7 14 3
    (by rfl) (by rfl) (by have hz := zlen 28 (by decide) 14; omega) edge27
  rw [reverse_exit] at e27c
  change lowJointValue 17 16 1 ((D 27+E 27)/10)=(coeff (R 28) 1,C 28) at e27c
  rw [← rel27,one27] at e27c
  have c28 : C 28=14 := by
    have second := congrArg Prod.snd e27c
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using second.symm
  have e27d := actual_low_value (tableFrame 27) [16,16,16,17] (T 27)
    ([14,14]++R 28) 16 (D 27) 1 7 14 4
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
    ([10,10]++R 29) 16 14 1 5 10 4
    (by rfl) (by rfl) (by have hz := zlen 29 (by decide) 10; omega) edge28
  rw [reverse_exit] at e28c
  change highPairValue 16 14 1 ((D 28+E 28)/10)=C 29 at e28c
  have div28bound : (D 28+E 28)/10≤1 := by have hd := dbound 28 (by decide); omega
  have c29relation := high16_middle_third 14 ((D 28+E 28)/10) (C 29)
    (by decide) (by decide) div28bound e28c
  have c29 : C 29=12 := by omega
  have e28d := actual_high_value (tableFrame 28) [14,14,14,16] (T 28)
    ([10,10]++R 29) 14 (D 28) 1 5 10 5
    (by rfl) (by rfl) (zlen 29 (by decide) 10) edge28
  change (D 28+1)%10+(14+(D 28+E 28)/10)%10=D 29 at e28d
  have h29 : D 29=(D 28+1)%10+4+(D 28+E 28)/10 := by omega
  have row29 := row4 29 (by decide)
  rw [a29,b29,c29] at row29
  have edge29 := h 29 (by decide)
  change Accept (rightFrame (tableFrame 29) 1 1 2)
    ([10,10]++R 29) ([2,2]++R 30) at edge29
  rw [row29] at edge29
  have e29d := actual_low_value (tableFrame 29) [10,10,10,12] (T 29)
    ([2,2]++R 30) 12 (D 29) 1 1 2 4
    (by rfl) (by rfl) (zlen 30 (by decide) 2) edge29
  have snd29 := congrArg Prod.snd e29d
  change (D 29+1)%10+(D 29+E 29)%10=D 30 at snd29
  have forward :=
    N76RightPhaseThirtyFiveFourthColumn.right228_phase30_prefix265_actual_fourth_cases
      R h hw a30 b30 c30five
  have selected30 : D 30=9 ∨ D 30=18 := by
    rcases forward.2.2.2 with h9|h18
    · exact Or.inl h9.1
    · exact Or.inr h18
  have carry29 : (D 29+E 29)/10=0 := by
    rw [← rel29,zero29]
  have selected29 := back29 (D 29) (E 29) (D 30)
    e29 carry29 snd29.symm selected30
  have selected28 := back28 (D 28) (E 28) (D 29)
    (dbound 28 (by decide)) e28 h29 selected29
  have selected27 := back27 (D 27) (E 27) (D 28)
    e27 h28 selected28
  have selected26 := back26 (D 26) (E 26) (D 27)
    (dbound 26 (by decide)) e26 h27 selected27
  exact back25 (D 25) (E 25) (D 26) e25 h26 selected26

end N76RightPhaseThirtyFiveBackwardFourthColumn
#print axioms N76RightPhaseThirtyFiveBackwardFourthColumn.right228_phase23_small_phase30_five_phase25_fourth
