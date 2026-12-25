import P196.UniformCapGluing.RightPhaseEightFourteenFifth

/-!
Uncompiled actual-row forward propagation for the remaining q14 branch.
The actual phase8 fourth coefficient is9,17 or18. Its shared high8 suffix
forces the next low9 carry in the only ambiguous branch. Consequently the
actual phase12 prefix is [2,0,c] with1<=c<=6. Independent exterior carries
would admit an extra phase12(1,9) branch; this source does not use them.
No rank8, Check019, new finite table, cap-exhaustion or actual196 entry
claim is introduced. Earlier source packets remain unchanged.
-/
namespace N76RightPhaseEightFourteenForward
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightWidthFour N76UniformCapAccounting
open N76RightPhaseEightResidualCuts N76RightPhaseEightFourteenStructure
open N76RightPhaseEightFourteenFifth
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem carry_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  cases c with
  | zero => exact Or.inl rfl
  | succ c =>
      have hz : c=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hc)
      subst c
      exact Or.inr rfl

private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

/- EXACT REUSED SUPPORT: six_trace_only_wrapper -/

private theorem split_five (W : List Nat) (hw : 5≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::coeff W 4::W.drop 5 := by
  match W with
  | a::b::q::r::s::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw
  | [_,_,_,_] => simp at hw

/-- Exact reused decomposition of a reverse suffix carry. -/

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

private theorem coeff_lt (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) (j : Nat) : coeff (R t) j<19 := by
  have hb : bounded (R t) := by
    intro x hx
    exact (h t t.isLt).1 x (by simp [hx])
  unfold coeff
  cases he : (R t).drop j with
  | nil => simp
  | cons a T =>
    have hm : a∈(R t).drop j := by simp [he]
    have ha := hb a (List.mem_of_mem_drop hm)
    simp only [List.headD_cons]
    omega

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep, value_eq, carry_eq, digit_eq,
    Nat.mod_eq_of_lt ht, sixValue_mod228] using h t ht

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem high_carries (a q y : Nat) (h : HighPairAllowed a q y) :
    ∃ lo hi : Nat, lo≤1 ∧ hi≤1 ∧ highPairValue a q lo hi=y := by
  simp only [HighPairAllowed,highPairOutputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  · exact ⟨0,0,by decide,by decide,h.symm⟩
  · exact ⟨0,1,by decide,by decide,h.symm⟩
  · exact ⟨1,0,by decide,by decide,h.symm⟩
  · exact ⟨1,1,by decide,by decide,h.symm⟩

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

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem actual_local_edge
    (R : Nat -> List Nat) (h : Right228 R 0)
    (hw : forall p : Fin 228,4<=(R p).length) (t : Fin 228) :
    LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
      (coeff (R t) 0) (coeff (R t) 1)
      (coeff (R ((t.val+1)%228)) 0) (coeff (R ((t.val+1)%228)) 1) := by
  have ret := returning_right R h
  have hw3 : forall p : Fin 228,3<=(R p).length := by
    intro p
    exact Nat.le_trans (by decide : 3<=4) (hw p)
  have edge := returning_right_prefix_orbit (0 : Fin 2) R ret hw3 t
  change LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
    ((R t).headD 0) ((R t).tail.headD 0)
    ((R ((t.val+1)%228)).headD 0) ((R ((t.val+1)%228)).tail.headD 0) at edge
  simpa only [coeff_zero,coeff_one] using edge

private theorem high18_small_options (x y : Nat)
    (hx : x<=18) (hy : y<=9) (h : HighPairAllowed 18 x y) :
    y=8 ∨ y=9 := by
  obtain ⟨lo,hi,hl,hh,he⟩ := high_carries 18 x y h
  have zl : (18+lo)/10=1 := by omega
  have bh : (x+hi)/10<=1 := by omega
  rcases carry_cases ((x+hi)/10) bh with hc|hc
  all_goals
    simp only [highPairValue,zl,hc,Nat.reduceAdd,Nat.reduceMod] at he
    omega

private theorem low14_small_options (e l z : Nat)
    (he : e=8 ∨ e=9) (hl : l<=1) (hc : (e+l)/10=0)
    (step : lowJointValue 14 e 1 l=(9,z)) :
    z=9 ∨ z=17 ∨ z=18 := by
  have hs := congrArg Prod.snd step
  change (e+1)%10+(e+l)%10=z at hs
  rcases he with rfl|rfl <;> rcases carry_cases l hl with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hc hs <;> omega

private theorem local8_pair (y z : Nat)
    (h : LocalEdge true false 8 17 3 y z) : y=16 ∧ z=11 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 8 17 3 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy hz
    omega

private theorem local9_head (y z : Nat)
    (h : LocalEdge false false 16 16 11 y z) : y=14 := by
  obtain ⟨k,hk,hy,_hz⟩ := low_arithmetic 16 16 11 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    omega

private theorem local10_pair (y z : Nat)
    (h : LocalEdge true false 14 14 4 y z) : y=10 ∧ z=9 := by
  obtain ⟨k,hk,hy,hz⟩ := high_arithmetic 14 14 4 y z h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy hz
    omega

private theorem local11_head (y : Nat)
    (h : LocalEdge false false 10 10 9 y 0) : y=2 := by
  obtain ⟨k,hk,hy,hz⟩ := low_arithmetic 10 10 9 y 0 h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy hz
    omega

private theorem high3_nine (k y : Nat) (hk : k<=1)
    (step : highPairValue 3 9 1 k=y) : y=12+k := by
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at step
    omega

private theorem high9_positive_next (d n y : Nat)
    (hd : 0<d) (hk : (d+n)/10=0)
    (step : highPairValue 9 d 0 n=y) : 10<=y := by
  have dm : d%10=d := Nat.mod_eq_of_lt (by omega)
  simp only [highPairValue,hk,Nat.reduceAdd,Nat.reduceDiv,
    Nat.add_zero,Nat.reduceMod,dm] at step
  omega

private theorem low11_coherent_third (k8 k9 x b z : Nat)
    (h8 : k8<=1) (h9 : k9<=1) (hx : x=12+k8)
    (shared : k8=0 -> k9=1)
    (step : lowJointValue 11 x 1 k9=(b,z)) :
    b=4 ∧ 6<=z ∧ z<=8 := by
  have first := congrArg Prod.fst step
  have second := congrArg Prod.snd step
  change (11+1)%10+(11+(x+k9)/10)%10=b at first
  change (x+1)%10+(x+k9)%10=z at second
  rcases carry_cases k8 h8 with hz|ho
  · have hk9 := shared hz
    have vx : x=12 := by omega
    simp only [vx,hk9,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first second
    omega
  · have vx : x=13 := by omega
    rcases carry_cases k9 h9 with rfl|rfl
    all_goals
      simp only [vx,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first second
      omega

private theorem high4_middle (x k y : Nat)
    (hl : 6<=x) (hu : x<=8) (hk : k<=1)
    (step : highPairValue 4 x 1 k=y) : 10<=y ∧ y<=12 := by
  have hz : (x+k)/10=0 := by omega
  simp only [highPairValue,hz,Nat.reduceAdd,Nat.reduceDiv,
    Nat.add_zero,Nat.reduceMod] at step
  omega

private theorem low9_middle (x k b z : Nat)
    (hl : 10<=x) (hu : x<=12) (hk : k<=1)
    (step : lowJointValue 9 x 1 k=(b,z)) :
    b=0 ∧ 1<=z ∧ z<=6 := by
  have ho : (x+k)/10=1 := by omega
  have hs := congrArg Prod.fst step
  have ht := congrArg Prod.snd step
  change (9+1)%10+(9+(x+k)/10)%10=b at hs
  change (x+1)%10+(x+k)%10=z at ht
  simp only [ho,Nat.reduceAdd,Nat.reduceMod] at hs
  omega

/-- The q14 branch forces a positive fourth coefficient at actual phase8.
The low7 equation retains the same reverse exit already fixed by the
fourth-column trace; no independent carry table is substituted. -/
theorem right228_root22_head17_fourteen_phase8_fourth_options
    (R : Nat -> List Nat) (h : Right228 R 0)
    (hw : forall p : Fin 228,4<=(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) (fourteen : coeff (R 6) 2=14)
    (second8 : coeff (R 8) 1=3) (third8 : coeff (R 8) 2=9) :
    coeff (R 8) 3=9 ∨ coeff (R 8) 3=17 ∨ coeff (R 8) 3=18 := by
  have hw5 : forall p : Fin 228,5<=(R p).length := by
    intro p
    have hb := hw p
    have hn := right228_phase_width_ne_four R h p
    omega
  have ht := right228_root22_head17_fourteen_fourth_trace
    R h hw W hroot head8 fourteen second8 third8
  rcases ht with ⟨_a0,_a1,_a2,_a3,_a4,_a5,a6,a7,_k1,_k2,_k3,_k5,k7⟩
  change coeff (R 6) 3=18 at a6
  change coeff (R 7) 3=14 at a7
  have opening := right228_root22_head17_opening_pairs R h hw W hroot head8
  have head6 := (opening 6 (by decide)).2
  change coeff (R 6) 1=6 at head6
  have q7 := right228_high_pair_projection R 0 h (6 : Fin 228) 1
    (by rfl) (fun p => Nat.le_trans (by decide) (hw p))
  change HighPairAllowed (coeff (R 6) 1) (coeff (R 6) 2)
    (coeff (R 7) 2) at q7
  rw [head6,fourteen] at q7
  have v7 : coeff (R 7) 2=11 := by
    simpa only [HighPairAllowed,highPairOutputs,highPairValue,
      List.mem_cons,List.mem_singleton,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,List.not_mem_nil,or_false,or_self] using q7
  have p7 := opening 7 (by decide)
  change coeff (R 7) 0=4 ∧ coeff (R 7) 1=8 at p7
  have row7 := split_five (R 7) (hw5 (7 : Fin 228))
  rw [p7.1,p7.2,v7,a7] at row7
  let e := coeff (R 7) 4
  let T := (R 7).drop 5
  let l := exitCarry T.reverse (tableFrame 7).highIn
  change R 7=4::8::11::14::e::T at row7
  have tail7 : (R 7).drop 4=e::T := by
    calc
      (R 7).drop 4=(4::8::11::14::e::T).drop 4 :=
        congrArg (fun V : List Nat => V.drop 4) row7
      _ = _ := rfl
  change exitCarry ((R 7).drop 4).reverse (tableFrame 7).highIn=0 at k7
  rw [tail7,reverse_exit] at k7
  change (e+l)/10=0 at k7
  have le : e<=9 := by omega
  have bl : l<=1 := actual_suffix_bound R h (7 : Fin 228) 5
  have hp := right228_high_pair_projection R 0 h (6 : Fin 228) 3
    (by rfl) hw5
  change HighPairAllowed (coeff (R 6) 3) (coeff (R 6) 4) e at hp
  rw [a6] at hp
  have be : coeff (R 6) 4<=18 :=
    Nat.le_of_lt_succ (coeff_lt R h (6 : Fin 228) 4)
  have options := high18_small_options (coeff (R 6) 4) e be le hp
  have edge7 := h 7 (by decide)
  change Accept (rightFrame (tableFrame 7) 0 4 8)
    ([4,4]++R 7) ([8,8]++R 8) at edge7
  rw [row7] at edge7
  have hz : 4+1<([8,8]++R 8).length := by
    have hh := hw5 (8 : Fin 228)
    change 5<=(R 8).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have step := actual_low_value (tableFrame 7) [4,4,4,8,11] T
    ([8,8]++R 8) 14 e 0 4 8 4 (by rfl) (by rfl) hz edge7
  change lowJointValue 14 e 1 l=(coeff (R 8) 2,coeff (R 8) 3) at step
  rw [third8] at step
  exact low14_small_options e l (coeff (R 8) 3) options bl k7 step

/-- Actual phase8-to-phase12 propagation with the same finite suffixes.
The implication from the phase8 reverse exit to the phase9 reverse exit
is derived from the physical fourth cell, not from independent local ports. -/
theorem right228_phase8_prefix1739_positive_fourth_forward12
    (R : Nat -> List Nat) (h : Right228 R 0)
    (hw : forall p : Fin 228,4<=(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3)
    (c8 : coeff (R 8) 2=9) (d8 : 0<coeff (R 8) 3) :
    coeff (R 12) 0=2 ∧ coeff (R 12) 1=0 ∧
      1<=coeff (R 12) 2 ∧ coeff (R 12) 2<=6 := by
  have local8 := actual_local_edge R h hw (8 : Fin 228)
  change LocalEdge true false 8 (coeff (R 8) 0) (coeff (R 8) 1)
    (coeff (R 9) 0) (coeff (R 9) 1) at local8
  rw [a8,b8] at local8
  obtain ⟨a9,b9⟩ := local8_pair _ _ local8
  let T8 := (R 8).drop 3
  let U8 := (R 8).drop 4
  let k8 := exitCarry T8.reverse (tableFrame 8).highIn
  let n8 := exitCarry U8.reverse (tableFrame 8).highIn
  let T9 := (R 9).drop 3
  let U9 := (R 9).drop 4
  let k9 := exitCarry T9.reverse (tableFrame 9).highIn
  let n9 := exitCarry U9.reverse (tableFrame 9).highIn
  have bk8 : k8<=1 := actual_suffix_bound R h (8 : Fin 228) 3
  have bk9 : k9<=1 := actual_suffix_bound R h (9 : Fin 228) 3
  have row8three := split_three (R 8)
    (Nat.le_trans (by decide : 3<=4) (hw (8 : Fin 228)))
  rw [a8,b8,c8] at row8three
  change R 8=17::3::9::T8 at row8three
  have row8four := split_four (R 8) (hw (8 : Fin 228))
  rw [a8,b8,c8] at row8four
  change R 8=17::3::9::coeff (R 8) 3::U8 at row8four
  have tail8 : T8=coeff (R 8) 3::U8 := by
    calc
      T8=(17::3::9::coeff (R 8) 3::U8).drop 3 :=
        congrArg (fun V : List Nat => V.drop 3) row8four
      _ = _ := rfl
  have exit8 : k8=(coeff (R 8) 3+n8)/10 := by
    dsimp only [k8]
    rw [tail8,reverse_exit]
  have edge8 := h 8 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 8 16)
    ([8,8]++R 8) ([16,16]++R 9) at edge8
  have edge8three := edge8
  rw [row8three] at edge8three
  have hz9third : 4<([16,16]++R 9).length := by
    have hh := hw (9 : Fin 228)
    change 4<=(R 9).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third9 := actual_high_value (tableFrame 8) [8,8,17] T8
    ([16,16]++R 9) 3 9 0 8 16 4 (by rfl) (by rfl) hz9third edge8three
  change highPairValue 3 9 1 k8=coeff (R 9) 2 at third9
  have c9 := high3_nine k8 (coeff (R 9) 2) bk8 third9
  have edge8four := edge8
  rw [row8four] at edge8four
  have hz9fourth : 5<([16,16]++R 9).length := by
    have hh := hw (9 : Fin 228)
    change 4<=(R 9).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth9 := actual_high_value (tableFrame 8) [8,8,17,3] U8
    ([16,16]++R 9) 9 (coeff (R 8) 3) 0 8 16 5
    (by rfl) (by rfl) hz9fourth edge8four
  change highPairValue 9 (coeff (R 8) 3) 0 n8=coeff (R 9) 3 at fourth9
  have row9four := split_four (R 9) (hw (9 : Fin 228))
  have tail9 : T9=coeff (R 9) 3::U9 := by
    calc
      T9=(coeff (R 9) 0::coeff (R 9) 1::coeff (R 9) 2::
          coeff (R 9) 3::U9).drop 3 :=
        congrArg (fun V : List Nat => V.drop 3) row9four
      _ = _ := rfl
  have exit9 : k9=(coeff (R 9) 3+n9)/10 := by
    dsimp only [k9]
    rw [tail9,reverse_exit]
  have shared : k8=0 -> k9=1 := by
    intro hz
    have hc : (coeff (R 8) 3+n8)/10=0 := by omega
    have hd := high9_positive_next (coeff (R 8) 3) n8
      (coeff (R 9) 3) d8 hc fourth9
    omega
  have local9 := actual_local_edge R h hw (9 : Fin 228)
  change LocalEdge false false 16 (coeff (R 9) 0) (coeff (R 9) 1)
    (coeff (R 10) 0) (coeff (R 10) 1) at local9
  rw [a9,b9] at local9
  have a10 := local9_head _ _ local9
  have row9three := split_three (R 9)
    (Nat.le_trans (by decide : 3<=4) (hw (9 : Fin 228)))
  rw [a9,b9] at row9three
  change R 9=16::11::coeff (R 9) 2::T9 at row9three
  have edge9 := h 9 (by decide)
  change Accept (rightFrame (tableFrame 9) 1 7 14)
    ([16,16]++R 9) ([14,14]++R 10) at edge9
  rw [row9three] at edge9
  have hz10 : 3+1<([14,14]++R 10).length := by
    have hh := hw (10 : Fin 228)
    change 4<=(R 10).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third10 := actual_low_value (tableFrame 9) [16,16,16] T9
    ([14,14]++R 10) 11 (coeff (R 9) 2) 1 7 14 3
    (by rfl) (by rfl) hz10 edge9
  change lowJointValue 11 (coeff (R 9) 2) 1 k9=
    (coeff (R 10) 1,coeff (R 10) 2) at third10
  obtain ⟨b10,c10low,c10high⟩ := low11_coherent_third
    k8 k9 (coeff (R 9) 2) (coeff (R 10) 1) (coeff (R 10) 2)
    bk8 bk9 c9 shared third10
  have local10 := actual_local_edge R h hw (10 : Fin 228)
  change LocalEdge true false 14 (coeff (R 10) 0) (coeff (R 10) 1)
    (coeff (R 11) 0) (coeff (R 11) 1) at local10
  rw [a10,b10] at local10
  obtain ⟨a11,b11⟩ := local10_pair _ _ local10
  let T10 := (R 10).drop 3
  let k10 := exitCarry T10.reverse (tableFrame 10).highIn
  have bk10 : k10<=1 := actual_suffix_bound R h (10 : Fin 228) 3
  have row10 := split_three (R 10)
    (Nat.le_trans (by decide : 3<=4) (hw (10 : Fin 228)))
  rw [a10,b10] at row10
  change R 10=14::4::coeff (R 10) 2::T10 at row10
  have edge10 := h 10 (by decide)
  change Accept (rightFrame (tableFrame 10) 1 5 10)
    ([14,14]++R 10) ([10,10]++R 11) at edge10
  rw [row10] at edge10
  have hz11 : 4<([10,10]++R 11).length := by
    have hh := hw (11 : Fin 228)
    change 4<=(R 11).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third11 := actual_high_value (tableFrame 10) [14,14,14] T10
    ([10,10]++R 11) 4 (coeff (R 10) 2) 1 5 10 4
    (by rfl) (by rfl) hz11 edge10
  change highPairValue 4 (coeff (R 10) 2) 1 k10=coeff (R 11) 2 at third11
  obtain ⟨c11low,c11high⟩ := high4_middle (coeff (R 10) 2) k10
    (coeff (R 11) 2) c10low c10high bk10 third11
  let T11 := (R 11).drop 3
  let k11 := exitCarry T11.reverse (tableFrame 11).highIn
  have bk11 : k11<=1 := actual_suffix_bound R h (11 : Fin 228) 3
  have row11 := split_three (R 11)
    (Nat.le_trans (by decide : 3<=4) (hw (11 : Fin 228)))
  rw [a11,b11] at row11
  change R 11=10::9::coeff (R 11) 2::T11 at row11
  have edge11 := h 11 (by decide)
  change Accept (rightFrame (tableFrame 11) 1 1 2)
    ([10,10]++R 11) ([2,2]++R 12) at edge11
  rw [row11] at edge11
  have hz12 : 3+1<([2,2]++R 12).length := by
    have hh := hw (12 : Fin 228)
    change 4<=(R 12).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third12 := actual_low_value (tableFrame 11) [10,10,10] T11
    ([2,2]++R 12) 9 (coeff (R 11) 2) 1 1 2 3
    (by rfl) (by rfl) hz12 edge11
  change lowJointValue 9 (coeff (R 11) 2) 1 k11=
    (coeff (R 12) 1,coeff (R 12) 2) at third12
  obtain ⟨b12,c12low,c12high⟩ := low9_middle (coeff (R 11) 2) k11
    (coeff (R 12) 1) (coeff (R 12) 2) c11low c11high bk11 third12
  have local11 := actual_local_edge R h hw (11 : Fin 228)
  change LocalEdge false false 10 (coeff (R 11) 0) (coeff (R 11) 1)
    (coeff (R 12) 0) (coeff (R 12) 1) at local11
  rw [a11,b11,b12] at local11
  have a12 := local11_head _ local11
  exact ⟨a12,b12,c12low,c12high⟩

/-- The original q14 branch reaches the actual phase12 prefix [2,0,c].
The third coefficient lies between1 and6; this is a necessary condition,
not a claim that any of these six alternatives extends to a full cap. -/
theorem right228_root22_head17_fourteen_phase12_prefix20
    (R : Nat -> List Nat) (h : Right228 R 0)
    (hw : forall p : Fin 228,4<=(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) (fourteen : coeff (R 6) 2=14)
    (second8 : coeff (R 8) 1=3) (third8 : coeff (R 8) 2=9) :
    coeff (R 12) 0=2 ∧ coeff (R 12) 1=0 ∧
      1<=coeff (R 12) 2 ∧ coeff (R 12) 2<=6 := by
  have options := right228_root22_head17_fourteen_phase8_fourth_options
    R h hw W hroot head8 fourteen second8 third8
  have positive : 0<coeff (R 8) 3 := by omega
  exact right228_phase8_prefix1739_positive_fourth_forward12
    R h hw head8 second8 third8 positive

end N76RightPhaseEightFourteenForward
#print axioms N76RightPhaseEightFourteenForward.right228_root22_head17_fourteen_phase8_fourth_options
#print axioms N76RightPhaseEightFourteenForward.right228_phase8_prefix1739_positive_fourth_forward12
#print axioms N76RightPhaseEightFourteenForward.right228_root22_head17_fourteen_phase12_prefix20
