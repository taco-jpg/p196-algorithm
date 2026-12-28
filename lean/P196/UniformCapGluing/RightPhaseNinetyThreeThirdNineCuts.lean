import P196.UniformCapPrefixGraph.ExistingRankCertificateApplied
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original93 prefix[16,17,9] is impossible under explicit all-row width3.
Original93 prefix[16,18,9] is impossible when its actual drop3 reverse
exit is0 under the same width premise. Every tail remains symbolic.
Only original93--97 frames are used, including original96 highIn1;
no moving-frame restart or generic head restriction is assumed.
The terminal pairs use the retained complete rank certificate:
original96[2,3] has rank6, original98[8,15] has rank4, and
original98[9,9] has rank1. Existing supports receive zero repeated credit.
-/
namespace N76RightPhaseNinetyThreeThirdNineCuts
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

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem binary_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  omega

private theorem original93_seventeen_zero_scalar
    (a b c : Nat)
    (hout :
      lowJointValue 16 17 1 ((9+0)/10)=(a,b) ∧
      lowJointValue 17 9 1 0=(b,c)) :
    a=14 ∧ b=15 ∧ c=9 := by
  simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem original93_seventeen_one_scalar
    (a b c : Nat)
    (hout :
      lowJointValue 16 17 1 ((9+1)/10)=(a,b) ∧
      lowJointValue 17 9 1 1=(b,c)) :
    a=14 ∧ b=16 ∧ c=0 := by
  simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem original93_eighteen_zero_scalar
    (a b c : Nat)
    (hout :
      lowJointValue 16 18 1 ((9+0)/10)=(a,b) ∧
      lowJointValue 18 9 1 0=(b,c)) :
    a=14 ∧ b=17 ∧ c=9 := by
  simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem original94_zero_scalar
    (k a b c : Nat) (hk : k≤1)
    (hout :
      highPairValue 14 14 1 ((15+(9+k)/10)/10)=a ∧
      highPairValue 14 15 1 ((9+k)/10)=b ∧
      highPairValue 15 9 1 k=c) :
    a=10 ∧ b=11 ∧ (c=5 ∨ c=6) := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases ks with hk|hk <;> subst k <;>
    simp_all only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;>
    simp_all

private theorem original94_one_scalar
    (k a b c : Nat) (hk : k≤1)
    (hout :
      highPairValue 14 14 1 ((16+(0+k)/10)/10)=a ∧
      highPairValue 14 16 1 ((0+k)/10)=b ∧
      highPairValue 16 0 1 k=c) :
    a=10 ∧ b=12 ∧ c=7 := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases ks with hk|hk <;> subst k <;>
    simp_all only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;>
    simp_all

private theorem original94_eighteen_scalar
    (k a b c : Nat) (hk : k≤1)
    (hout :
      highPairValue 14 14 1 ((17+(9+k)/10)/10)=a ∧
      highPairValue 14 17 1 ((9+k)/10)=b ∧
      highPairValue 17 9 1 k=c) :
    a=10 ∧ b=13 ∧ (c=7 ∨ c=8) := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases ks with hk|hk <;> subst k <;>
    simp_all only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;>
    simp_all

private theorem original95_zero_scalar
    (c k a b : Nat) (hc : c=5 ∨ c=6) (hk : k≤1)
    (hout : lowJointValue 10 11 1 ((c+k)/10)=(a,b)) :
    a=2 ∧ b=3 := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases hc with hc|hc <;> rcases ks with hk|hk <;>
    subst c <;> subst k <;>
    simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem original95_one_scalar
    (k a b c : Nat) (hk : k≤1)
    (hout :
      lowJointValue 10 12 1 ((7+k)/10)=(a,b) ∧
      lowJointValue 12 7 1 k=(b,c)) :
    a=2 ∧ b=5 ∧ (c=15 ∨ c=16) := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases ks with hk|hk <;> subst k <;>
    simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem original95_eighteen_scalar
    (c k a b z : Nat) (hc : c=7 ∨ c=8) (hk : k≤1)
    (hout :
      lowJointValue 10 13 1 ((c+k)/10)=(a,b) ∧
      lowJointValue 13 c 1 k=(b,z)) :
    a=2 ∧ b=7 ∧ (z=15 ∨ z=16 ∨ z=17 ∨ z=18) := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases hc with hc|hc <;> rcases ks with hk|hk <;>
    subst c <;> subst k <;>
    simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem original96_one_scalar
    (c k a b z : Nat) (hc : c=15 ∨ c=16) (hk : k≤1)
    (hout :
      highPairValue 2 2 0 ((5+(c+k)/10)/10)=a ∧
      highPairValue 2 5 0 ((c+k)/10)=b ∧
      highPairValue 5 c 0 k=z) :
    a=4 ∧ b=7 ∧ (z=11 ∨ z=12) := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases hc with hc|hc <;> rcases ks with hk|hk <;>
    subst c <;> subst k <;>
    simp_all only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;>
    simp_all

private theorem original96_eighteen_scalar
    (c k a b z : Nat) (hc : c=15 ∨ c=16 ∨ c=17 ∨ c=18) (hk : k≤1)
    (hout :
      highPairValue 2 2 0 ((7+(c+k)/10)/10)=a ∧
      highPairValue 2 7 0 ((c+k)/10)=b ∧
      highPairValue 7 c 0 k=z) :
    a=4 ∧ b=9 ∧ (z=13 ∨ z=14 ∨ z=15 ∨ z=16) := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases hc with hc|hc|hc|hc <;> rcases ks with hk|hk <;>
    subst c <;> subst k <;>
    simp_all only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;>
    simp_all

private theorem original97_one_scalar
    (c k a b : Nat) (hc : c=11 ∨ c=12) (hk : k≤1)
    (hout : lowJointValue 4 7 0 ((c+k)/10)=(a,b)) :
    a=8 ∧ b=15 := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases hc with hc|hc <;> rcases ks with hk|hk <;>
    subst c <;> subst k <;>
    simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] <;> simp_all

private theorem original97_eighteen_scalar
    (c k a b : Nat) (hc : c=13 ∨ c=14 ∨ c=15 ∨ c=16) (hk : k≤1)
    (hout : lowJointValue 4 9 0 ((c+k)/10)=(a,b)) :
    a=9 ∧ b=9 := by
  have ks : k=0 ∨ k=1 := binary_cases k hk
  rcases hc with hc|hc|hc|hc <;> rcases ks with hk|hk <;>
    subst c <;> subst k <;>
    simp_all only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] <;> simp_all <;>
    exact hout.2.symm.trans hout.1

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

private theorem existing_phase96_pair23_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a96 : coeff (R 96) 0=2) (b96 : coeff (R 96) 1=3) : False := by
  have zero := ExistingRankCertificate.right228_rank_zero (0 : Fin 2) R h hw
    (96 : Fin 228)
  have z : Six.rank (0 : Fin 2) (96 : Fin 228)
      (coeff (R 96) 0) (coeff (R 96) 1)=0 := by
    simpa only [coeff_zero,coeff_one] using zero
  have rank : Six.rank (0 : Fin 2) (96 : Fin 228) 2 3=6 := by decide
  rw [a96,b96,rank] at z
  exact (by decide : (6 : Nat)≠0) z

private theorem existing_phase98_pair99_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a98 : coeff (R 98) 0=9) (b98 : coeff (R 98) 1=9) : False := by
  have zero := ExistingRankCertificate.right228_rank_zero (0 : Fin 2) R h hw
    (98 : Fin 228)
  have z : Six.rank (0 : Fin 2) (98 : Fin 228)
      (coeff (R 98) 0) (coeff (R 98) 1)=0 := by
    simpa only [coeff_zero,coeff_one] using zero
  have rank : Six.rank (0 : Fin 2) (98 : Fin 228) 9 9=1 := by decide
  rw [a98,b98,rank] at z
  exact (by decide : (1 : Nat)≠0) z

theorem right228_phase93_prefix16179_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw3 : ∀ p : Fin 228,3≤(R p).length)
    (a93 : coeff (R 93) 0=16) (b93 : coeff (R 93) 1=17)
    (c93 : coeff (R 93) 2=9) : False := by
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  have kb (p : Fin 228) : K p≤1 := actual_suffix_bound R h p 3

  have row93 := split_three (R 93) (hw3 (93 : Fin 228))
  rw [a93,b93,c93] at row93
  have edge93 := h 93 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 7 14)
    ([16,16]++R 93) ([14,14]++R 94) at edge93
  rw [row93] at edge93
  have out94 := low_three (tableFrame 17) 16 16 17 9 1 7 14
    ((R 93).drop 3) (R 94) rfl rfl (hw3 (94 : Fin 228)) edge93
  change lowJointValue 16 17 1 ((9+K 93)/10)=
        (coeff (R 94) 0,coeff (R 94) 1) ∧
      lowJointValue 17 9 1 (K 93)=
        (coeff (R 94) 1,coeff (R 94) 2) at out94
  have ks : K 93=0 ∨ K 93=1 := binary_cases (K 93) (kb (93 : Fin 228))
  rcases ks with zero93|one93
  · rw [zero93] at out94
    obtain ⟨a94,b94,c94⟩ := original93_seventeen_zero_scalar
      (coeff (R 94) 0) (coeff (R 94) 1) (coeff (R 94) 2) out94
    clear row93 edge93 out94

    have row94 := split_three (R 94) (hw3 (94 : Fin 228))
    rw [a94,b94,c94] at row94
    have edge94 := h 94 (by decide)
    change Accept (rightFrame (tableFrame 18) 1 5 10)
      ([14,14]++R 94) ([10,10]++R 95) at edge94
    rw [row94] at edge94
    have out95 := high_three (tableFrame 18) 14 14 15 9 1 5 10
      ((R 94).drop 3) (R 95) rfl rfl (hw3 (95 : Fin 228)) edge94
    change highPairValue 14 14 1 ((15+(9+K 94)/10)/10)=coeff (R 95) 0 ∧
        highPairValue 14 15 1 ((9+K 94)/10)=coeff (R 95) 1 ∧
        highPairValue 15 9 1 (K 94)=coeff (R 95) 2 at out95
    obtain ⟨a95,b95,c95⟩ := original94_zero_scalar (K 94)
      (coeff (R 95) 0) (coeff (R 95) 1) (coeff (R 95) 2)
      (kb (94 : Fin 228)) out95
    clear row94 edge94 out95

    have row95 := split_three (R 95) (hw3 (95 : Fin 228))
    rw [a95,b95] at row95
    have edge95 := h 95 (by decide)
    change Accept (rightFrame (tableFrame 19) 1 1 2)
      ([10,10]++R 95) ([2,2]++R 96) at edge95
    rw [row95] at edge95
    have out96 := low_three (tableFrame 19) 10 10 11 (coeff (R 95) 2) 1 1 2
      ((R 95).drop 3) (R 96) rfl rfl (hw3 (96 : Fin 228)) edge95
    change lowJointValue 10 11 1 (((coeff (R 95) 2)+K 95)/10)=
          (coeff (R 96) 0,coeff (R 96) 1) ∧
        lowJointValue 11 (coeff (R 95) 2) 1 (K 95)=
          (coeff (R 96) 1,coeff (R 96) 2) at out96
    obtain ⟨a96,b96⟩ := original95_zero_scalar (coeff (R 95) 2) (K 95)
      (coeff (R 96) 0) (coeff (R 96) 1) c95 (kb (95 : Fin 228)) out96.1
    exact existing_phase96_pair23_impossible R h hw3 a96 b96
  · rw [one93] at out94
    obtain ⟨a94,b94,c94⟩ := original93_seventeen_one_scalar
      (coeff (R 94) 0) (coeff (R 94) 1) (coeff (R 94) 2) out94
    clear row93 edge93 out94

    have row94 := split_three (R 94) (hw3 (94 : Fin 228))
    rw [a94,b94,c94] at row94
    have edge94 := h 94 (by decide)
    change Accept (rightFrame (tableFrame 18) 1 5 10)
      ([14,14]++R 94) ([10,10]++R 95) at edge94
    rw [row94] at edge94
    have out95 := high_three (tableFrame 18) 14 14 16 0 1 5 10
      ((R 94).drop 3) (R 95) rfl rfl (hw3 (95 : Fin 228)) edge94
    change highPairValue 14 14 1 ((16+(0+K 94)/10)/10)=coeff (R 95) 0 ∧
        highPairValue 14 16 1 ((0+K 94)/10)=coeff (R 95) 1 ∧
        highPairValue 16 0 1 (K 94)=coeff (R 95) 2 at out95
    obtain ⟨a95,b95,c95⟩ := original94_one_scalar (K 94)
      (coeff (R 95) 0) (coeff (R 95) 1) (coeff (R 95) 2)
      (kb (94 : Fin 228)) out95
    clear row94 edge94 out95

    have row95 := split_three (R 95) (hw3 (95 : Fin 228))
    rw [a95,b95,c95] at row95
    have edge95 := h 95 (by decide)
    change Accept (rightFrame (tableFrame 19) 1 1 2)
      ([10,10]++R 95) ([2,2]++R 96) at edge95
    rw [row95] at edge95
    have out96 := low_three (tableFrame 19) 10 10 12 7 1 1 2
      ((R 95).drop 3) (R 96) rfl rfl (hw3 (96 : Fin 228)) edge95
    change lowJointValue 10 12 1 ((7+K 95)/10)=
          (coeff (R 96) 0,coeff (R 96) 1) ∧
        lowJointValue 12 7 1 (K 95)=
          (coeff (R 96) 1,coeff (R 96) 2) at out96
    obtain ⟨a96,b96,c96⟩ := original95_one_scalar (K 95)
      (coeff (R 96) 0) (coeff (R 96) 1) (coeff (R 96) 2)
      (kb (95 : Fin 228)) out96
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
    obtain ⟨a97,b97,c97⟩ := original96_one_scalar (coeff (R 96) 2) (K 96)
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
    obtain ⟨a98,b98⟩ := original97_one_scalar (coeff (R 97) 2) (K 97)
      (coeff (R 98) 0) (coeff (R 98) 1)
      c97 (kb (97 : Fin 228)) out98.1
    exact existing_phase98_pair815_impossible R h hw3 a98 b98

theorem right228_phase93_prefix16189_zero_third_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw3 : ∀ p : Fin 228,3≤(R p).length)
    (a93 : coeff (R 93) 0=16) (b93 : coeff (R 93) 1=18)
    (c93 : coeff (R 93) 2=9)
    (zero93 : exitCarry ((R 93).drop 3).reverse (tableFrame 17).highIn=0) :
    False := by
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  have kb (p : Fin 228) : K p≤1 := actual_suffix_bound R h p 3
  change K 93=0 at zero93

  have row93 := split_three (R 93) (hw3 (93 : Fin 228))
  rw [a93,b93,c93] at row93
  have edge93 := h 93 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 7 14)
    ([16,16]++R 93) ([14,14]++R 94) at edge93
  rw [row93] at edge93
  have out94 := low_three (tableFrame 17) 16 16 18 9 1 7 14
    ((R 93).drop 3) (R 94) rfl rfl (hw3 (94 : Fin 228)) edge93
  change lowJointValue 16 18 1 ((9+K 93)/10)=
        (coeff (R 94) 0,coeff (R 94) 1) ∧
      lowJointValue 18 9 1 (K 93)=
        (coeff (R 94) 1,coeff (R 94) 2) at out94
  rw [zero93] at out94
  obtain ⟨a94,b94,c94⟩ := original93_eighteen_zero_scalar
    (coeff (R 94) 0) (coeff (R 94) 1) (coeff (R 94) 2) out94
  clear row93 edge93 out94

  have row94 := split_three (R 94) (hw3 (94 : Fin 228))
  rw [a94,b94,c94] at row94
  have edge94 := h 94 (by decide)
  change Accept (rightFrame (tableFrame 18) 1 5 10)
    ([14,14]++R 94) ([10,10]++R 95) at edge94
  rw [row94] at edge94
  have out95 := high_three (tableFrame 18) 14 14 17 9 1 5 10
    ((R 94).drop 3) (R 95) rfl rfl (hw3 (95 : Fin 228)) edge94
  change highPairValue 14 14 1 ((17+(9+K 94)/10)/10)=coeff (R 95) 0 ∧
      highPairValue 14 17 1 ((9+K 94)/10)=coeff (R 95) 1 ∧
      highPairValue 17 9 1 (K 94)=coeff (R 95) 2 at out95
  obtain ⟨a95,b95,c95⟩ := original94_eighteen_scalar (K 94)
    (coeff (R 95) 0) (coeff (R 95) 1) (coeff (R 95) 2)
    (kb (94 : Fin 228)) out95
  clear row94 edge94 out95

  have row95 := split_three (R 95) (hw3 (95 : Fin 228))
  rw [a95,b95] at row95
  have edge95 := h 95 (by decide)
  change Accept (rightFrame (tableFrame 19) 1 1 2)
    ([10,10]++R 95) ([2,2]++R 96) at edge95
  rw [row95] at edge95
  have out96 := low_three (tableFrame 19) 10 10 13 (coeff (R 95) 2) 1 1 2
    ((R 95).drop 3) (R 96) rfl rfl (hw3 (96 : Fin 228)) edge95
  change lowJointValue 10 13 1 (((coeff (R 95) 2)+K 95)/10)=
        (coeff (R 96) 0,coeff (R 96) 1) ∧
      lowJointValue 13 (coeff (R 95) 2) 1 (K 95)=
        (coeff (R 96) 1,coeff (R 96) 2) at out96
  obtain ⟨a96,b96,c96⟩ := original95_eighteen_scalar (coeff (R 95) 2) (K 95)
    (coeff (R 96) 0) (coeff (R 96) 1) (coeff (R 96) 2)
    c95 (kb (95 : Fin 228)) out96
  clear row95 edge95 out96

  have row96 := split_three (R 96) (hw3 (96 : Fin 228))
  rw [a96,b96] at row96
  have edge96 := h 96 (by decide)
  change Accept (rightFrame (tableFrame 20) 0 2 4)
    ([2,2]++R 96) ([4,4]++R 97) at edge96
  rw [row96] at edge96
  have out97 := high_three (tableFrame 20) 2 2 7 (coeff (R 96) 2) 0 2 4
    ((R 96).drop 3) (R 97) rfl rfl (hw3 (97 : Fin 228)) edge96
  change highPairValue 2 2 0 ((7+((coeff (R 96) 2)+K 96)/10)/10)=coeff (R 97) 0 ∧
      highPairValue 2 7 0 (((coeff (R 96) 2)+K 96)/10)=coeff (R 97) 1 ∧
      highPairValue 7 (coeff (R 96) 2) 0 (K 96)=coeff (R 97) 2 at out97
  obtain ⟨a97,b97,c97⟩ := original96_eighteen_scalar (coeff (R 96) 2) (K 96)
    (coeff (R 97) 0) (coeff (R 97) 1) (coeff (R 97) 2)
    c96 (kb (96 : Fin 228)) out97
  clear row96 edge96 out97

  have row97 := split_three (R 97) (hw3 (97 : Fin 228))
  rw [a97,b97] at row97
  have edge97 := h 97 (by decide)
  change Accept (rightFrame (tableFrame 21) 0 4 8)
    ([4,4]++R 97) ([8,8]++R 98) at edge97
  rw [row97] at edge97
  have out98 := low_three (tableFrame 21) 4 4 9 (coeff (R 97) 2) 0 4 8
    ((R 97).drop 3) (R 98) rfl rfl (hw3 (98 : Fin 228)) edge97
  change lowJointValue 4 9 0 (((coeff (R 97) 2)+K 97)/10)=
        (coeff (R 98) 0,coeff (R 98) 1) ∧
      lowJointValue 9 (coeff (R 97) 2) 0 (K 97)=
        (coeff (R 98) 1,coeff (R 98) 2) at out98
  obtain ⟨a98,b98⟩ := original97_eighteen_scalar (coeff (R 97) 2) (K 97)
    (coeff (R 98) 0) (coeff (R 98) 1)
    c97 (kb (97 : Fin 228)) out98.1
  exact existing_phase98_pair99_impossible R h hw3 a98 b98

#print axioms right228_phase93_prefix16179_impossible
#print axioms right228_phase93_prefix16189_zero_third_impossible
end N76RightPhaseNinetyThreeThirdNineCuts
