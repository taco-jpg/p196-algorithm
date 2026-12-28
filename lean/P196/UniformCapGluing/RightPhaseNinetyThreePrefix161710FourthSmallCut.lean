import P196.UniformCapPrefixGraph.ExistingRankCertificateApplied
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original93 prefix[16,17,10] with fourth coefficient at most11 is
incompatible with Right228 at rotation0 under explicit all-row width4.
The fourth-column correlation prevents a false free-carry branch at95.
The original98 pair[8,15] then contradicts the retained complete rank4.
All clocks and suffixes remain actual, and existing classifications receive
no repeated mathematical credit.
-/
namespace N76RightPhaseNinetyThreePrefix161710FourthSmallCut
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem low_ten_one_small
    (d e y : Nat) (hd : d≤11) (he : e≤1) (hk : (d+e)/10=1)
    (hy : lowPairValue 10 d 1 e=y) : y≤4 := by
  have ds : d=9 ∨ d=10 ∨ d=11 := by omega
  have es : e=0 ∨ e=1 := by omega
  rcases ds with hd|hd|hd <;> rcases es with he|he <;>
    subst d <;> subst e <;>
    simp_all only [lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;>
    omega

private theorem original95_quotient_zero
    (d93 e93 k93 d94 e94 d95 e95 k95 : Nat)
    (hd93 : d93≤11) (he93 : e93≤1) (he94 : e94≤1) (he95 : e95≤1)
    (kb93 : k93≤1) (kb95 : k95≤1)
    (hk93 : k93=(d93+e93)/10)
    (hd94 : lowPairValue 10 d93 1 e93=d94)
    (hd95 : highPairValue (1+k93) d94 1 e94=d95)
    (hk95 : k95=(d95+e95)/10) : ((8+k93)+k95)/10=0 := by
  by_cases hz : k93=0
  · omega
  have ho : k93=1 := by omega
  have small94 : d94≤4 :=
    low_ten_one_small d93 e93 d94 hd93 he93 (hk93.symm.trans ho) hd94
  have q94 : (d94+e94)/10=0 := by omega
  have rem94 : d94%10=d94 := Nat.mod_eq_of_lt (by omega)
  rw [ho] at hd95
  change d94%10+(2+(d94+e94)/10)%10=d95 at hd95
  rw [q94,rem94] at hd95
  simp only [Nat.reduceAdd,Nat.reduceMod] at hd95
  omega

private theorem original93_scalar
    (k a b c : Nat) (hk : k≤1)
    (hout :
      lowJointValue 16 17 1 ((10+k)/10)=(a,b) ∧
      lowJointValue 17 10 1 k=(b,c)) :
    a=14 ∧ b=16 ∧ c=1+k := by
  have ks : k=0 ∨ k=1 := by omega
  rcases ks with hk|hk <;> subst k <;>
    simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem original94_scalar
    (k j a b c : Nat) (hk : k≤1) (hj : j≤1)
    (hout :
      highPairValue 14 14 1 ((16+((1+k)+j)/10)/10)=a ∧
      highPairValue 14 16 1 (((1+k)+j)/10)=b ∧
      highPairValue 16 (1+k) 1 j=c) :
    a=10 ∧ b=12 ∧ c=8+k := by
  have ks : k=0 ∨ k=1 := by omega
  have js : j=0 ∨ j=1 := by omega
  rcases ks with hk|hk <;> rcases js with hj|hj <;>
    subst k <;> subst j <;>
    simp_all only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;>
    simp_all

private theorem original95_scalar
    (k j a b c : Nat) (hk : k≤1) (hj : j≤1)
    (hq : ((8+k)+j)/10=0)
    (hout :
      lowJointValue 10 12 1 (((8+k)+j)/10)=(a,b) ∧
      lowJointValue 12 (8+k) 1 j=(b,c)) :
    a=2 ∧ b=5 ∧ (c=9 ∨ c=17 ∨ c=18) := by
  have ks : k=0 ∨ k=1 := by omega
  have js : j=0 ∨ j=1 := by omega
  rcases ks with hk|hk <;> rcases js with hj|hj <;>
    subst k <;> subst j <;>
    simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] <;> simp_all
  exact False.elim ((by decide : (5 : Nat) ≠ 4)
    (hout.1.2.trans hout.2.1.symm))

private theorem original96_scalar
    (c k a b z : Nat) (hc : c=9 ∨ c=17 ∨ c=18) (hk : k≤1)
    (hout :
      highPairValue 2 2 0 ((5+(c+k)/10)/10)=a ∧
      highPairValue 2 5 0 ((c+k)/10)=b ∧
      highPairValue 5 c 0 k=z) :
    a=4 ∧ b=7 ∧ (z=13 ∨ z=14 ∨ z=15) := by
  have ks : k=0 ∨ k=1 := by omega
  rcases hc with hc|hc|hc <;> rcases ks with hk|hk <;>
    subst c <;> subst k <;>
    simp_all only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;>
    simp_all

private theorem original97_scalar
    (c k a b : Nat) (hc : c=13 ∨ c=14 ∨ c=15) (hk : k≤1)
    (hout : lowJointValue 4 7 0 ((c+k)/10)=(a,b)) :
    a=8 ∧ b=15 := by
  have ks : k=0 ∨ k=1 := by omega
  rcases hc with hc|hc|hc <;> rcases ks with hk|hk <;>
    subst c <;> subst k <;>
    simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem existing_phase98_pair815_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a98 : coeff (R 98) 0=8) (b98 : coeff (R 98) 1=15) : False := by
  have zero := ExistingRankCertificate.right228_rank_zero (0 : Fin 2) R h hw
    (98 : Fin 228)
  have z : Six.rank (0 : Fin 2) (98 : Fin 228)
      (coeff (R 98) 0) (coeff (R 98) 1)=0 := by
    simpa only [coeff_zero,coeff_one] using zero
  have rank : Six.rank (0 : Fin 2) (98 : Fin 228) 8 15=4 := by decide
  rw [a98,b98,rank] at z
  exact (by decide : (4 : Nat)≠0) z

theorem right228_phase93_prefix161710_small_fourth_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw4 : ∀ p : Fin 228,4≤(R p).length)
    (a93 : coeff (R 93) 0=16) (b93 : coeff (R 93) 1=17)
    (c93 : coeff (R 93) 2=10) (d93 : coeff (R 93) 3≤11) : False := by
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw4 p)
  let D := fun t : Nat => coeff (R t) 3
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  have kb (p : Fin 228) : K p≤1 := actual_suffix_bound R h p 3
  have eb (p : Fin 228) : E p≤1 := actual_suffix_bound R h p 4
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw4 p) (tableFrame (p.val%76)).highIn
  change D 93≤11 at d93

  have row93 := split_three (R 93) (hw3 (93 : Fin 228))
  rw [a93,b93,c93] at row93
  have edge93 := h 93 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 7 14)
    ([16,16]++R 93) ([14,14]++R 94) at edge93
  rw [row93] at edge93
  have out94 := low_three (tableFrame 17) 16 16 17 10 1 7 14
    ((R 93).drop 3) (R 94) rfl rfl (hw3 (94 : Fin 228)) edge93
  change lowJointValue 16 17 1 ((10+K 93)/10)=
      (coeff (R 94) 0,coeff (R 94) 1) ∧
    lowJointValue 17 10 1 (K 93)=
      (coeff (R 94) 1,coeff (R 94) 2) at out94
  obtain ⟨a94,b94,c94⟩ := original93_scalar (K 93)
    (coeff (R 94) 0) (coeff (R 94) 1) (coeff (R 94) 2)
    (kb (93 : Fin 228)) out94
  clear row93 edge93 out94

  have row93four := split_four (R 93) (hw4 (93 : Fin 228))
  rw [a93,b93,c93] at row93four
  change R 93=16::17::10::D 93::(R 93).drop 4 at row93four
  have edge93four := h 93 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 7 14)
    ([16,16]++R 93) ([14,14]++R 94) at edge93four
  rw [row93four] at edge93four
  have fourth94 := congrArg Prod.snd
    (actual_low_value (tableFrame 17) [16,16,16,17]
      ((R 93).drop 4) ([14,14]++R 94) 10 (D 93) 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 94) (hw4 (94 : Fin 228))) edge93four)
  change lowPairValue 10 (D 93) 1 (E 93)=D 94 at fourth94

  have row94 := split_three (R 94) (hw3 (94 : Fin 228))
  rw [a94,b94,c94] at row94
  have edge94 := h 94 (by decide)
  change Accept (rightFrame (tableFrame 18) 1 5 10)
    ([14,14]++R 94) ([10,10]++R 95) at edge94
  rw [row94] at edge94
  have out95 := high_three (tableFrame 18) 14 14 16 (1+K 93) 1 5 10
    ((R 94).drop 3) (R 95) rfl rfl (hw3 (95 : Fin 228)) edge94
  change highPairValue 14 14 1 ((16+((1+K 93)+K 94)/10)/10)=coeff (R 95) 0 ∧
    highPairValue 14 16 1 (((1+K 93)+K 94)/10)=coeff (R 95) 1 ∧
    highPairValue 16 (1+K 93) 1 (K 94)=coeff (R 95) 2 at out95
  obtain ⟨a95,b95,c95⟩ := original94_scalar (K 93) (K 94)
    (coeff (R 95) 0) (coeff (R 95) 1) (coeff (R 95) 2)
    (kb (93 : Fin 228)) (kb (94 : Fin 228)) out95
  clear row94 edge94 out95

  have row94four := split_four (R 94) (hw4 (94 : Fin 228))
  rw [a94,b94,c94] at row94four
  change R 94=14::16::(1+K 93)::D 94::(R 94).drop 4 at row94four
  have edge94four := h 94 (by decide)
  change Accept (rightFrame (tableFrame 18) 1 5 10)
    ([14,14]++R 94) ([10,10]++R 95) at edge94four
  rw [row94four] at edge94four
  have fourth95 := actual_high_value (tableFrame 18) [14,14,14,16]
    ((R 94).drop 4) ([10,10]++R 95) (1+K 93) (D 94) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 95) (hw4 (95 : Fin 228))) edge94four
  change highPairValue (1+K 93) (D 94) 1 (E 94)=D 95 at fourth95
  have q95 : ((8+K 93)+K 95)/10=0 :=
    original95_quotient_zero (D 93) (E 93) (K 93) (D 94) (E 94)
      (D 95) (E 95) (K 95) d93
      (eb (93 : Fin 228)) (eb (94 : Fin 228)) (eb (95 : Fin 228))
      (kb (93 : Fin 228)) (kb (95 : Fin 228))
      (relK (93 : Fin 228)) fourth94 fourth95 (relK (95 : Fin 228))
  clear row93four edge93four fourth94 row94four edge94four fourth95

  have row95 := split_three (R 95) (hw3 (95 : Fin 228))
  rw [a95,b95,c95] at row95
  have edge95 := h 95 (by decide)
  change Accept (rightFrame (tableFrame 19) 1 1 2)
    ([10,10]++R 95) ([2,2]++R 96) at edge95
  rw [row95] at edge95
  have out96 := low_three (tableFrame 19) 10 10 12 (8+K 93) 1 1 2
    ((R 95).drop 3) (R 96) rfl rfl (hw3 (96 : Fin 228)) edge95
  change lowJointValue 10 12 1 (((8+K 93)+K 95)/10)=
      (coeff (R 96) 0,coeff (R 96) 1) ∧
    lowJointValue 12 (8+K 93) 1 (K 95)=
      (coeff (R 96) 1,coeff (R 96) 2) at out96
  obtain ⟨a96,b96,c96⟩ := original95_scalar (K 93) (K 95)
    (coeff (R 96) 0) (coeff (R 96) 1) (coeff (R 96) 2)
    (kb (93 : Fin 228)) (kb (95 : Fin 228)) q95 out96
  clear row95 edge95 out96

  have row96 := split_three (R 96) (hw3 (96 : Fin 228))
  rw [a96,b96] at row96
  have edge96 := h 96 (by decide)
  change Accept (rightFrame (tableFrame 20) 0 2 4)
    ([2,2]++R 96) ([4,4]++R 97) at edge96
  rw [row96] at edge96
  have out97 := high_three (tableFrame 20) 2 2 5 (coeff (R 96) 2) 0 2 4
    ((R 96).drop 3) (R 97) rfl rfl (hw3 (97 : Fin 228)) edge96
  change highPairValue 2 2 0 ((5+((coeff (R 96) 2)+K 96)/10)/10)=coeff (R 97) 0 ∧
    highPairValue 2 5 0 (((coeff (R 96) 2)+K 96)/10)=coeff (R 97) 1 ∧
    highPairValue 5 (coeff (R 96) 2) 0 (K 96)=coeff (R 97) 2 at out97
  obtain ⟨a97,b97,c97⟩ := original96_scalar (coeff (R 96) 2) (K 96)
    (coeff (R 97) 0) (coeff (R 97) 1) (coeff (R 97) 2)
    c96 (kb (96 : Fin 228)) out97
  clear row96 edge96 out97

  have row97 := split_three (R 97) (hw3 (97 : Fin 228))
  rw [a97,b97] at row97
  have edge97 := h 97 (by decide)
  change Accept (rightFrame (tableFrame 21) 0 4 8)
    ([4,4]++R 97) ([8,8]++R 98) at edge97
  rw [row97] at edge97
  have out98 := low_three (tableFrame 21) 4 4 7 (coeff (R 97) 2) 0 4 8
    ((R 97).drop 3) (R 98) rfl rfl (hw3 (98 : Fin 228)) edge97
  change lowJointValue 4 7 0 (((coeff (R 97) 2)+K 97)/10)=
      (coeff (R 98) 0,coeff (R 98) 1) ∧
    lowJointValue 7 (coeff (R 97) 2) 0 (K 97)=
      (coeff (R 98) 1,coeff (R 98) 2) at out98
  obtain ⟨a98,b98⟩ := original97_scalar (coeff (R 97) 2) (K 97)
    (coeff (R 98) 0) (coeff (R 98) 1)
    c97 (kb (97 : Fin 228)) out98.1
  exact existing_phase98_pair815_impossible R h hw3 a98 b98

#print axioms right228_phase93_prefix161710_small_fourth_impossible
end N76RightPhaseNinetyThreePrefix161710FourthSmallCut
