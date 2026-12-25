import P196.UniformCapGluing.RightPhaseTwentyThreePrefix1013Small

/-!
SOURCE ONLY, UNCOMPILED.
The three surviving Small necessary patterns at actual phase23[10,13,C],
C<=8, force actual phase30 prefix[2,6] and a precise third-coefficient
relation using the original drop3 reverse exits at phases25,27,29.
All original Right228 R0 acceptance edges and variable widths>=3 remain.
The earlier Small theorem and all selected native inputs are unchanged.
This adapter gives a necessary trace, not a branch exclusion, independently
realizable suffix assignment, complete cap or original196 conclusion.
Its pinned ToThirty dependency has a retained compile failure; a future
native input must explicitly bind the separately reviewed repair.
-/
namespace N76RightPhaseTwentyThreeSmallToThirty
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseTwentyThreeToThirty N76RightPhaseTwentyThreePrefix1013Small
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact reused private support: carry_cases. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact reused private support: high_arithmetic. -/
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

/- Exact reused private support: low_arithmetic. -/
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

/- Exact reused private support: returning_right. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact reused private support: reverse_exit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact reused private support: actual_high_value. -/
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

/- Exact reused private support: actual_low_value. -/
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

/- Exact reused private support: actual_suffix_bound. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact reused private support: split_three. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact reused private support: coeff_zero. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact reused private support: coeff_one. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact reused private support: high24_small. -/
private theorem high24_small (b y z : Nat) (hb : b≤8)
    (h : LocalEdge true false 2 2 b y z) : y=4 ∧ z=b+2 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 2 2 b y z h
  have zero : (b+k)/10=0 := by omega
  rw [zero] at hy hz
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
  have bm : b%10=b := Nat.mod_eq_of_lt (by omega)
  rw [bm] at hz
  omega

/- Exact reused private support: actual_local_edge. -/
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

private theorem third25_eight_or_nine (c24 c25 k24 : Nat)
    (hc24 : c24=1 ∨ c24=2 ∨ c24=10 ∨ c24=11)
    (hk24 : k24≤1) (he : highPairValue 7 c24 0 k24=c25) :
    c25=8 ∨ c25=9 := by
  rcases hc24 with hc|hc|hc|hc <;>
    rcases carry_cases k24 hk24 with hk|hk
  all_goals
    rw [hc,hk] at he
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] at he
    omega

private theorem high26_eight_eighteen (y z : Nat)
    (h : LocalEdge true false 8 8 18 y z) : y=16 ∧ z=17 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 8 8 18 y z h
  rcases carry_cases k hk with hc|hc <;> subst k
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy hz
    omega

private theorem low27_sixteen_seventeen (y z : Nat)
    (h : LocalEdge false false 16 16 17 y z) : y=14 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 16 16 17 y z h
  rcases carry_cases k hk with hc|hc <;> subst k
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
    omega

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

private theorem low17_large_third (q k y z : Nat)
    (ql : 16≤q) (qu : q≤18) (hk : k≤1)
    (he : lowJointValue 17 q 1 k=(y,z)) :
    y=16 ∧ z+19=2*q+k := by
  have quotient : (q+k)/10=1 := by omega
  have remainder1 : (q+1)%10=q-9 := by omega
  have remainder2 : (q+k)%10=q+k-10 := by omega
  have first := congrArg Prod.fst he
  have second := congrArg Prod.snd he
  change 8+(17+(q+k)/10)%10=y at first
  change (q+1)%10+(q+k)%10=z at second
  rw [quotient] at first
  have hy : y=16 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using first.symm
  rw [remainder1,remainder2] at second
  exact ⟨hy,by omega⟩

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

private theorem low12_middle_third (q k y z : Nat)
    (ql : 11≤q) (qu : q≤16) (hk : k≤1)
    (he : lowJointValue 12 q 1 k=(y,z)) :
    y=6 ∧ z+19=2*q+k := by
  have quotient : (q+k)/10=1 := by omega
  have remainder1 : (q+1)%10=q-9 := by omega
  have remainder2 : (q+k)%10=q+k-10 := by omega
  have first := congrArg Prod.fst he
  have second := congrArg Prod.snd he
  change 3+(12+(q+k)/10)%10=y at first
  change (q+1)%10+(q+k)%10=z at second
  rw [quotient] at first
  have hy : y=6 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using first.symm
  rw [remainder1,remainder2] at second
  exact ⟨hy,by omega⟩

/-- All three surviving small-third patterns reach the actual phase30
prefix[2,6]. The third relation uses the same phase25,27,29 suffix exits.
This is a necessary trace, not an exclusion or a realization claim. -/
theorem right228_phase23_prefix1013_small_to_phase30_prefix26
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2≤8) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    (coeff (R 25) 2=8 ∨ coeff (R 25) 2=9) ∧
    coeff (R 26) 0=8 ∧ coeff (R 26) 1=18 ∧
    coeff (R 27) 0=16 ∧ coeff (R 27) 1=17 ∧
    coeff (R 28) 0=14 ∧ coeff (R 28) 1=16 ∧
    coeff (R 29) 0=10 ∧ coeff (R 29) 1=12 ∧
    coeff (R 30) 0=2 ∧ coeff (R 30) 1=6 ∧
    coeff (R 30) 2+61=
      8*coeff (R 25) 2+4*K 25+2*K 27+K 29 ∧
    3≤coeff (R 30) 2 ∧ coeff (R 30) 2≤14 := by
  dsimp only
  have zlen (p : Fin 228) (v : Nat) : 4<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_choices,_a24eq,_a25eq,a29,a30,_b23bound⟩ :=
    right228_phase23_small_to_phase30 R h hw (by omega)
  let C23 := coeff (R 23) 2
  let T23 := (R 23).drop 3
  let S23 := (R 23).drop 2
  let k23 := exitCarry T23.reverse (tableFrame 23).highIn
  let j23 := exitCarry S23.reverse (tableFrame 23).highIn
  have hk23 : k23≤1 := actual_suffix_bound R h (23 : Fin 228) 3
  have hc23 : C23≤8 := c23
  have row23 := split_three (R 23) (hw (23 : Fin 228))
  rw [a23,b23] at row23
  change R 23=10::13::C23::T23 at row23
  have tail23 : S23=C23::T23 :=
    congrArg (fun W : List Nat => W.drop 2) row23
  have div23 : j23=(C23+k23)/10 := by
    change exitCarry S23.reverse (tableFrame 23).highIn=
      (C23+exitCarry T23.reverse (tableFrame 23).highIn)/10
    rw [tail23,reverse_exit]
  have j23zero : j23=0 := by omega
  have row23two : R 23=10::13::S23 := by
    simpa only [tail23] using row23
  have edge23 := h 23 (by decide)
  change Accept (rightFrame (tableFrame 23) 1 1 2)
    ([10,10]++R 23) ([2,2]++R 24) at edge23
  have edge23two := edge23
  rw [row23two] at edge23two
  have e23ab := actual_low_value (tableFrame 23) [10,10] S23
    ([2,2]++R 24) 10 13 1 1 2 2
    (by rfl) (by rfl)
    (by have hz : 4<([2,2]++R (24 : Nat)).length := zlen (24 : Fin 228) 2; omega)
    edge23two
  change lowJointValue 10 13 1 j23=
    (coeff (R 24) 0,coeff (R 24) 1) at e23ab
  rw [j23zero] at e23ab
  have pair24 : (2,7)=(coeff (R 24) 0,coeff (R 24) 1) := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using e23ab
  have a24 : coeff (R 24) 0=2 := (congrArg Prod.fst pair24).symm
  have b24 : coeff (R 24) 1=7 := (congrArg Prod.snd pair24).symm
  rw [row23] at edge23
  have e23c := actual_low_value (tableFrame 23) [10,10,10] T23
    ([2,2]++R 24) 13 C23 1 1 2 3
    (by rfl) (by rfl) (zlen (24 : Fin 228) 2) edge23
  change lowJointValue 13 C23 1 k23=
    (coeff (R 24) 1,coeff (R 24) 2) at e23c
  have ec23 := congrArg Prod.snd e23c
  change N76RightLowPairProjection.lowPairValue 13 C23 1 k23=
    coeff (R 24) 2 at ec23
  have mod23 : (C23+1)%10=C23+1 :=
    Nat.mod_eq_of_lt (by omega)
  have mod23carry : (C23+k23)%10=C23+k23 :=
    Nat.mod_eq_of_lt (by omega)
  change (C23+1)%10+(C23+k23)%10=coeff (R 24) 2 at ec23
  rw [mod23,mod23carry] at ec23
  have c24eq : coeff (R 24) 2=2*C23+1+k23 := by omega

  have local24 := actual_local_edge R h hw (24 : Fin 228)
  change LocalEdge true false 2 (coeff (R 24) 0) (coeff (R 24) 1)
    (coeff (R 25) 0) (coeff (R 25) 1) at local24
  rw [a24,b24] at local24
  obtain ⟨a25,b25eq⟩ := high24_small _ _ _ (by decide) local24
  have b25 : coeff (R 25) 1=9 := by omega
  let C24 := coeff (R 24) 2
  let T24 := (R 24).drop 3
  let k24 := exitCarry T24.reverse (tableFrame 24).highIn
  have hk24 : k24≤1 := actual_suffix_bound R h (24 : Fin 228) 3
  have row24 := split_three (R 24) (hw (24 : Fin 228))
  rw [a24,b24] at row24
  change R 24=2::7::C24::T24 at row24
  have edge24 := h 24 (by decide)
  change Accept (rightFrame (tableFrame 24) 0 2 4)
    ([2,2]++R 24) ([4,4]++R 25) at edge24
  rw [row24] at edge24
  have e24c := actual_high_value (tableFrame 24) [2,2,2] T24
    ([4,4]++R 25) 7 C24 0 2 4 4
    (by rfl) (by rfl) (zlen (25 : Fin 228) 4) edge24
  change highPairValue 7 C24 0 k24=coeff (R 25) 2 at e24c

  let C25 := coeff (R 25) 2
  let T25 := (R 25).drop 3
  let S25 := (R 25).drop 2
  let k25 := exitCarry T25.reverse (tableFrame 25).highIn
  let j25 := exitCarry S25.reverse (tableFrame 25).highIn
  have hk25 : k25≤1 := actual_suffix_bound R h (25 : Fin 228) 3
  have row25 := split_three (R 25) (hw (25 : Fin 228))
  rw [a25,b25] at row25
  change R 25=4::9::C25::T25 at row25
  have tail25 : S25=C25::T25 :=
    congrArg (fun W : List Nat => W.drop 2) row25
  have div25 : j25=(C25+k25)/10 := by
    change exitCarry S25.reverse (tableFrame 25).highIn=
      (C25+exitCarry T25.reverse (tableFrame 25).highIn)/10
    rw [tail25,reverse_exit]
  change C24=2*C23+1+k23 at c24eq
  change highPairValue 7 C24 0 k24=C25 at e24c
  have prior := right228_phase23_prefix1013_small_third_actual_carry_options
    R h hw a23 b23 c23
  dsimp only at prior
  have inlet23 : (tableFrame 23).highIn=0 := rfl
  have inlet25 : (tableFrame 25).highIn=0 := rfl
  have priorActual : j25=0 ∧
      ((C23=0 ∧ (k23=1 → k25=0)) ∨
       (C23=4 ∧ k23=1) ∨
       (C23=5 ∧ k23=0 ∧ k25=0)) := by
    simpa only [j25,S25,k23,T23,k25,T25,C23,inlet23,inlet25] using prior
  obtain ⟨j25zero,cases23⟩ := priorActual
  have upper25 : C25+k25≤9 := by omega
  have c24choices : C24=1 ∨ C24=2 ∨ C24=10 ∨ C24=11 := by
    rcases cases23 with ⟨hc,_hk⟩|⟨hc,hk⟩|⟨hc,hk,_hk25⟩ <;> omega
  have c25choices : C25=8 ∨ C25=9 :=
    third25_eight_or_nine C24 C25 k24 c24choices hk24 e24c
  have c25lo : 8≤C25 := by omega
  have c25hi : C25≤9 := by omega
  have row25two : R 25=4::9::S25 := by
    simpa only [tail25] using row25
  have edge25 := h 25 (by decide)
  change Accept (rightFrame (tableFrame 25) 0 4 8)
    ([4,4]++R 25) ([8,8]++R 26) at edge25
  rw [row25two] at edge25
  have e25ab := actual_low_value (tableFrame 25) [4,4] S25
    ([8,8]++R 26) 4 9 0 4 8 2
    (by rfl) (by rfl)
    (by have hz : 4<([8,8]++R (26 : Nat)).length := zlen (26 : Fin 228) 8; omega)
    edge25
  change lowJointValue 4 9 0 j25=
    (coeff (R 26) 0,coeff (R 26) 1) at e25ab
  rw [j25zero] at e25ab
  have pair26 : (8,18)=(coeff (R 26) 0,coeff (R 26) 1) := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using e25ab
  have a26 : coeff (R 26) 0=8 := (congrArg Prod.fst pair26).symm
  have b26 : coeff (R 26) 1=18 := (congrArg Prod.snd pair26).symm

  let C26 := coeff (R 26) 2
  have edge25three := edge25
  rw [tail25] at edge25three
  have e25c := actual_low_value (tableFrame 25) [4,4,4] T25
    ([8,8]++R 26) 9 C25 0 4 8 3
    (by rfl) (by rfl) (zlen (26 : Fin 228) 8) edge25three
  change lowJointValue 9 C25 0 k25=
    (coeff (R 26) 1,C26) at e25c
  have e25snd := congrArg Prod.snd e25c
  change C25%10+(C25+k25)%10=C26 at e25snd
  have mod25 : C25%10=C25 := Nat.mod_eq_of_lt (by omega)
  have mod25carry : (C25+k25)%10=C25+k25 := Nat.mod_eq_of_lt (by omega)
  rw [mod25,mod25carry] at e25snd
  have c26relation : C26=2*C25+k25 := by omega
  have c26lo : 16≤C26 := by omega
  have c26hi : C26≤18 := by omega

  have local26 := actual_local_edge R h hw (26 : Fin 228)
  change LocalEdge true false 8 (coeff (R 26) 0) (coeff (R 26) 1)
    (coeff (R 27) 0) (coeff (R 27) 1) at local26
  rw [a26,b26] at local26
  obtain ⟨a27,b27⟩ := high26_eight_eighteen _ _ local26
  let T26 := (R 26).drop 3
  let k26 := exitCarry T26.reverse (tableFrame 26).highIn
  have hk26 : k26≤1 := actual_suffix_bound R h (26 : Fin 228) 3
  have row26 := split_three (R 26) (hw (26 : Fin 228))
  rw [a26,b26] at row26
  change R 26=8::18::C26::T26 at row26
  have edge26 := h 26 (by decide)
  change Accept (rightFrame (tableFrame 26) 0 8 16)
    ([8,8]++R 26) ([16,16]++R 27) at edge26
  rw [row26] at edge26
  let C27 := coeff (R 27) 2
  have e26c := actual_high_value (tableFrame 26) [8,8,8] T26
    ([16,16]++R 27) 18 C26 0 8 16 4
    (by rfl) (by rfl) (zlen (27 : Fin 228) 16) edge26
  change highPairValue 18 C26 0 k26=C27 at e26c
  have c27relation : C27=C26 :=
    high18_large_third C26 k26 C27 c26lo c26hi hk26 e26c
  have c27lo : 16≤C27 := by omega
  have c27hi : C27≤18 := by omega

  have local27 := actual_local_edge R h hw (27 : Fin 228)
  change LocalEdge false false 16 (coeff (R 27) 0) (coeff (R 27) 1)
    (coeff (R 28) 0) (coeff (R 28) 1) at local27
  rw [a27,b27] at local27
  have a28 : coeff (R 28) 0=14 :=
    low27_sixteen_seventeen _ _ local27
  let T27 := (R 27).drop 3
  let k27 := exitCarry T27.reverse (tableFrame 27).highIn
  have hk27 : k27≤1 := actual_suffix_bound R h (27 : Fin 228) 3
  have row27 := split_three (R 27) (hw (27 : Fin 228))
  rw [a27,b27] at row27
  change R 27=16::17::C27::T27 at row27
  have edge27 := h 27 (by decide)
  change Accept (rightFrame (tableFrame 27) 1 7 14)
    ([16,16]++R 27) ([14,14]++R 28) at edge27
  rw [row27] at edge27
  let C28 := coeff (R 28) 2
  have e27c := actual_low_value (tableFrame 27) [16,16,16] T27
    ([14,14]++R 28) 17 C27 1 7 14 3
    (by rfl) (by rfl) (zlen (28 : Fin 228) 14) edge27
  change lowJointValue 17 C27 1 k27=
    (coeff (R 28) 1,C28) at e27c
  obtain ⟨b28,c28relation⟩ := low17_large_third
    C27 k27 (coeff (R 28) 1) C28 c27lo c27hi hk27 e27c
  have c28lo : 13≤C28 := by omega
  have c28hi : C28≤18 := by omega

  let T28 := (R 28).drop 3
  let k28 := exitCarry T28.reverse (tableFrame 28).highIn
  have hk28 : k28≤1 := actual_suffix_bound R h (28 : Fin 228) 3
  have row28 := split_three (R 28) (hw (28 : Fin 228))
  rw [a28,b28] at row28
  change R 28=14::16::C28::T28 at row28
  have edge28 := h 28 (by decide)
  change Accept (rightFrame (tableFrame 28) 1 5 10)
    ([14,14]++R 28) ([10,10]++R 29) at edge28
  rw [row28] at edge28
  have e28b := actual_high_value (tableFrame 28) [14,14] (C28::T28)
    ([10,10]++R 29) 14 16 1 5 10 3
    (by rfl) (by rfl)
    (by have hz : 4<([10,10]++R (29 : Nat)).length := zlen (29 : Fin 228) 10; omega)
    edge28
  rw [reverse_exit] at e28b
  change highPairValue 14 16 1 ((C28+k28)/10)=coeff (R 29) 1 at e28b
  have quotient28 : (C28+k28)/10=1 := by omega
  rw [quotient28] at e28b
  have b29 : coeff (R 29) 1=12 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using e28b.symm
  let C29 := coeff (R 29) 2
  have e28c := actual_high_value (tableFrame 28) [14,14,14] T28
    ([10,10]++R 29) 16 C28 1 5 10 4
    (by rfl) (by rfl) (zlen (29 : Fin 228) 10) edge28
  change highPairValue 16 C28 1 k28=C29 at e28c
  have c29relation : C29+2=C28 :=
    high16_middle_third C28 k28 C29 c28lo c28hi hk28 e28c
  have c29lo : 11≤C29 := by omega
  have c29hi : C29≤16 := by omega

  let T29 := (R 29).drop 3
  let k29 := exitCarry T29.reverse (tableFrame 29).highIn
  have hk29 : k29≤1 := actual_suffix_bound R h (29 : Fin 228) 3
  have row29 := split_three (R 29) (hw (29 : Fin 228))
  rw [a29,b29] at row29
  change R 29=10::12::C29::T29 at row29
  have edge29 := h 29 (by decide)
  change Accept (rightFrame (tableFrame 29) 1 1 2)
    ([10,10]++R 29) ([2,2]++R 30) at edge29
  rw [row29] at edge29
  let C30 := coeff (R 30) 2
  have e29c := actual_low_value (tableFrame 29) [10,10,10] T29
    ([2,2]++R 30) 12 C29 1 1 2 3
    (by rfl) (by rfl) (zlen (30 : Fin 228) 2) edge29
  change lowJointValue 12 C29 1 k29=
    (coeff (R 30) 1,C30) at e29c
  obtain ⟨b30,c30relation⟩ := low12_middle_third
    C29 k29 (coeff (R 30) 1) C30 c29lo c29hi hk29 e29c
  have totalRelation : C30+61=8*C25+4*k25+2*k27+k29 := by omega
  have c30lo : 3≤C30 := by omega
  have c30hi : C30≤14 := by omega
  exact ⟨c25choices,a26,b26,a27,b27,a28,b28,a29,b29,a30,b30,
    totalRelation,c30lo,c30hi⟩

end N76RightPhaseTwentyThreeSmallToThirty
#print axioms N76RightPhaseTwentyThreeSmallToThirty.right228_phase23_prefix1013_small_to_phase30_prefix26
