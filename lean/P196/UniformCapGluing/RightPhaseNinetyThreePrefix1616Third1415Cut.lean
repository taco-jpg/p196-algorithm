import P196.UniformCapPrefixGraph.ExistingRankCertificateApplied
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual93 prefix[16,16,C], C14 or15, reaches actual96 pair[2,1],
whose retained original two-cell rank is6. The preceding actual92
prefix[8,8,C], C6 or7, is therefore also impossible.
Both endpoints derive global width3 from the actual nonzero third.
Only original92--95 frames and arbitrary actual tails are used.
The existing rank certificate and copied coefficient projections
receive no repeated mathematical credit. No graph is a premise.
-/
namespace N76RightPhaseNinetyThreePrefix1616Third1415Cut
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

private theorem original93_scalar
    (c k a b e : Nat) (hk : k≤1)
    (clo : 14≤c) (chi : c≤15)
    (steps : lowJointValue 16 16 1 ((c+k)/10)=(a,b) ∧
      lowJointValue 16 c 1 k=(b,e)) :
    a=14 ∧ b=14 ∧ 9≤e ∧ e≤12 := by
  have cc : c=14 ∨ c=15 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases cc with rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq]
      at steps <;> omega

private theorem original94_scalar
    (c k a b e : Nat) (hk : k≤1)
    (clo : 9≤c) (chi : c≤12)
    (steps : highPairValue 14 14 1 ((14+(c+k)/10)/10)=a ∧
      highPairValue 14 14 1 ((c+k)/10)=b ∧ highPairValue 14 c 1 k=e) :
    a=10 ∧ b=10 ∧ e≤8 := by
  have cc : c=9 ∨ c=10 ∨ c=11 ∨ c=12 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases cc with rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq]
      at steps <;> omega

private theorem original95_scalar
    (c k a b e : Nat) (hk : k≤1)
    (chi : c≤8)
    (steps : lowJointValue 10 10 1 ((c+k)/10)=(a,b) ∧
      lowJointValue 10 c 1 k=(b,e)) :
    a=2 ∧ b=1 := by
  have cc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases cc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq]
      at steps <;> omega

private theorem original92_scalar
    (c k a b e : Nat) (hk : k≤1)
    (clo : 6≤c) (chi : c≤7)
    (steps : highPairValue 8 8 0 ((8+(c+k)/10)/10)=a ∧
      highPairValue 8 8 0 ((c+k)/10)=b ∧ highPairValue 8 c 0 k=e) :
    a=16 ∧ b=16 ∧ 14≤e ∧ e≤15 := by
  have cc : c=6 ∨ c=7 := by omega
  have kk : k=0 ∨ k=1 := by omega
  rcases cc with rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add,Prod.mk.injEq]
      at steps <;> omega

private theorem existing_phase96_pair21_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a96 : coeff (R 96) 0=2) (b96 : coeff (R 96) 1=1) : False := by
  have zero := ExistingRankCertificate.right228_rank_zero (0 : Fin 2) R h hw
    (96 : Fin 228)
  have z : Six.rank (0 : Fin 2) (96 : Fin 228)
      (coeff (R 96) 0) (coeff (R 96) 1)=0 := by
    simpa only [coeff_zero,coeff_one] using zero
  have rank : Six.rank (0 : Fin 2) (96 : Fin 228) 2 1=6 := by decide
  rw [a96,b96,rank] at z
  exact (by decide : (6 : Nat)≠0) z

private theorem nonzero_third_width (V : List Nat)
    (hc : coeff V 2≠0) : 3≤V.length := by
  match V with
  | a::b::c::T =>
      simp only [List.length_cons]
      omega
  | [] => simp [coeff] at hc
  | [_] => simp [coeff] at hc
  | [_,_] => simp [coeff] at hc

theorem right228_phase93_prefix1616_third14to15_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (a93 : coeff (R 93) 0=16) (b93 : coeff (R 93) 1=16)
    (c93lo : 14≤coeff (R 93) 2) (c93hi : coeff (R 93) 2≤15) : False := by
  have local3 : 3≤(R 93).length :=
    nonzero_third_width (R 93) (by omega)
  have hw3 : ∀ p : Fin 228,3≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (93 : Fin 228) 3 local3
  let K (t : Nat) :=
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  have kb93 : K 93≤1 := actual_suffix_bound R h (93 : Fin 228) 3
  have row93 := split_three (R 93) (hw3 (93 : Fin 228))
  rw [a93,b93] at row93
  have edge93 := h 93 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 7 14)
    ([16,16]++R 93) ([14,14]++R 94) at edge93
  rw [row93] at edge93
  have out94 := low_three (tableFrame 17) 16 16 16 (coeff (R 93) 2)
    1 7 14 ((R 93).drop 3) (R 94) rfl rfl (hw3 (94 : Fin 228)) edge93
  change lowJointValue 16 16 1 (((coeff (R 93) 2)+(K 93))/10)=
      (coeff (R 94) 0,coeff (R 94) 1) ∧
    lowJointValue 16 (coeff (R 93) 2) 1 (K 93)=
      (coeff (R 94) 1,coeff (R 94) 2) at out94
  obtain ⟨a94,b94,c94lo,c94hi⟩ := original93_scalar
    (coeff (R 93) 2) (K 93)
    (coeff (R 94) 0) (coeff (R 94) 1) (coeff (R 94) 2)
    kb93 c93lo c93hi out94
  have kb94 : K 94≤1 := actual_suffix_bound R h (94 : Fin 228) 3
  have row94 := split_three (R 94) (hw3 (94 : Fin 228))
  rw [a94,b94] at row94
  have edge94 := h 94 (by decide)
  change Accept (rightFrame (tableFrame 18) 1 5 10)
    ([14,14]++R 94) ([10,10]++R 95) at edge94
  rw [row94] at edge94
  have out95 := high_three (tableFrame 18) 14 14 14 (coeff (R 94) 2)
    1 5 10 ((R 94).drop 3) (R 95) rfl rfl (hw3 (95 : Fin 228)) edge94
  change highPairValue 14 14 1 ((14+((coeff (R 94) 2)+(K 94))/10)/10)=
      coeff (R 95) 0 ∧
    highPairValue 14 14 1 (((coeff (R 94) 2)+(K 94))/10)=coeff (R 95) 1 ∧
    highPairValue 14 (coeff (R 94) 2) 1 (K 94)=coeff (R 95) 2 at out95
  obtain ⟨a95,b95,c95hi⟩ := original94_scalar
    (coeff (R 94) 2) (K 94)
    (coeff (R 95) 0) (coeff (R 95) 1) (coeff (R 95) 2)
    kb94 c94lo c94hi out95
  have kb95 : K 95≤1 := actual_suffix_bound R h (95 : Fin 228) 3
  have row95 := split_three (R 95) (hw3 (95 : Fin 228))
  rw [a95,b95] at row95
  have edge95 := h 95 (by decide)
  change Accept (rightFrame (tableFrame 19) 1 1 2)
    ([10,10]++R 95) ([2,2]++R 96) at edge95
  rw [row95] at edge95
  have out96 := low_three (tableFrame 19) 10 10 10 (coeff (R 95) 2)
    1 1 2 ((R 95).drop 3) (R 96) rfl rfl (hw3 (96 : Fin 228)) edge95
  change lowJointValue 10 10 1 (((coeff (R 95) 2)+(K 95))/10)=
      (coeff (R 96) 0,coeff (R 96) 1) ∧
    lowJointValue 10 (coeff (R 95) 2) 1 (K 95)=
      (coeff (R 96) 1,coeff (R 96) 2) at out96
  obtain ⟨a96,b96⟩ := original95_scalar
    (coeff (R 95) 2) (K 95)
    (coeff (R 96) 0) (coeff (R 96) 1) (coeff (R 96) 2)
    kb95 c95hi out96
  exact existing_phase96_pair21_impossible R h hw3 a96 b96

theorem right228_phase92_prefix88_third6to7_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (a92 : coeff (R 92) 0=8) (b92 : coeff (R 92) 1=8)
    (c92lo : 6≤coeff (R 92) 2) (c92hi : coeff (R 92) 2≤7) : False := by
  have local3 : 3≤(R 92).length :=
    nonzero_third_width (R 92) (by omega)
  have hw3 : ∀ p : Fin 228,3≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (92 : Fin 228) 3 local3
  let K := exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn
  have kb92 : K≤1 := actual_suffix_bound R h (92 : Fin 228) 3
  have row92 := split_three (R 92) (hw3 (92 : Fin 228))
  rw [a92,b92] at row92
  have edge92 := h 92 (by decide)
  change Accept (rightFrame (tableFrame 16) 0 8 16)
    ([8,8]++R 92) ([16,16]++R 93) at edge92
  rw [row92] at edge92
  have out93 := high_three (tableFrame 16) 8 8 8 (coeff (R 92) 2)
    0 8 16 ((R 92).drop 3) (R 93) rfl rfl (hw3 (93 : Fin 228)) edge92
  change highPairValue 8 8 0 ((8+((coeff (R 92) 2)+K)/10)/10)=
      coeff (R 93) 0 ∧
    highPairValue 8 8 0 (((coeff (R 92) 2)+K)/10)=coeff (R 93) 1 ∧
    highPairValue 8 (coeff (R 92) 2) 0 K=coeff (R 93) 2 at out93
  obtain ⟨a93,b93,c93lo,c93hi⟩ := original92_scalar
    (coeff (R 92) 2) K
    (coeff (R 93) 0) (coeff (R 93) 1) (coeff (R 93) 2)
    kb92 c92lo c92hi out93
  exact right228_phase93_prefix1616_third14to15_impossible
    R h a93 b93 c93lo c93hi

#print axioms right228_phase93_prefix1616_third14to15_impossible
#print axioms right228_phase92_prefix88_third6to7_impossible
end N76RightPhaseNinetyThreePrefix1616Third1415Cut
