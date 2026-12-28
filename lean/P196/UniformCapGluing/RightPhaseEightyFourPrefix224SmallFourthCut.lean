import P196.UniformCapPrefixGraph.ExistingRankCertificateApplied
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual original84 prefix[2,2,4] with fourth coefficient at most4
forces original90 pair[2,1], which the existing complete rank excludes.
The actual fourth stream is essential: when K87=1 it forces K89=0.
No later carry is free and the original physical frames are retained.
Fourteen exact private support copies receive zero new mathematical credit.
-/
namespace N76RightPhaseEightyFourPrefix224SmallFourthCut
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

private theorem existing_phase90_pair21_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a90 : coeff (R 90) 0=2) (b90 : coeff (R 90) 1=1) : False := by
  have zero := ExistingRankCertificate.right228_rank_zero (0 : Fin 2) R h hw
    (90 : Fin 228)
  have z : Six.rank (0 : Fin 2) (90 : Fin 228)
      (coeff (R 90) 0) (coeff (R 90) 1)=0 := by
    simpa only [coeff_zero,coeff_one] using zero
  have rank : Six.rank (0 : Fin 2) (90 : Fin 228) 2 1=6 := by decide
  rw [a90,b90,rank] at z
  omega

private theorem high_four_small
    (f g z : Nat) (hf : f≤4) (hg : g≤1)
    (he : highPairValue 4 f 1 g=z) : z=f+4 := by
  have q : (f+g)/10=0 := by omega
  have r : f%10=f := Nat.mod_eq_of_lt (by omega)
  simpa only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero,Nat.zero_add,r] using he.symm

private theorem high_twelve_bounded
    (d e z : Nat) (hdlo : 8≤d) (hdhi : d≤17) (he : e≤1)
    (hz : highPairValue 12 d 0 e=z) : 2≤z ∧ z≤11 := by
  have ds : d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨
      d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 := by omega
  have es : e=0 ∨ e=1 := by omega
  rcases ds with hd|hd|hd|hd|hd|hd|hd|hd|hd|hd <;>
    rcases es with hE|hE <;> rw [hd,hE] at hz <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hz <;>
    omega

private theorem low_eleven_one_small
    (d e z : Nat) (hdhi : d≤11) (he : e≤1)
    (hk : (d+e)/10=1)
    (hz : lowPairValue 11 d 1 e=z) : z≤4 := by
  have ds : d=9 ∨ d=10 ∨ d=11 := by omega
  have es : e=0 ∨ e=1 := by omega
  rcases ds with hd|hd|hd <;> rcases es with hE|hE <;>
    rw [hd,hE] at hz <;>
    simp only [lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hz <;>
    omega

theorem right228_phase84_prefix224_small_fourth_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw4 : ∀ p : Fin 228,4≤(R p).length)
    (a84 : coeff (R 84) 0=2) (b84 : coeff (R 84) 1=2)
    (c84 : coeff (R 84) 2=4) (d84 : coeff (R 84) 3≤4) : False := by
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw4 p)
  let D := fun t : Nat => coeff (R t) 3
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  change D 84≤4 at d84
  have kb (p : Fin 228) : K p≤1 := actual_suffix_bound R h p 3
  have eb (p : Fin 228) : E p≤1 := actual_suffix_bound R h p 4
  have relK (p : Fin 228) : K p=(D p+E p)/10 :=
    fourth_exit (R p) (hw4 p) (tableFrame (p.val%76)).highIn
  have e84bound : E 84≤1 := eb (84 : Fin 228)
  have k84rel : K 84=(D 84+E 84)/10 := relK (84 : Fin 228)
  have k84 : K 84=0 := by omega

  have row84 := split_three (R 84) (hw3 (84 : Fin 228))
  rw [a84,b84,c84] at row84
  have edge84 := h 84 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 2 4)
    ([2,2]++R 84) ([4,4]++R 85) at edge84
  rw [row84] at edge84
  have out85 := high_three (tableFrame 8) 2 2 2 4 0 2 4
    ((R 84).drop 3) (R 85) rfl rfl (hw3 (85 : Fin 228)) edge84
  change highPairValue 2 2 0 ((2+(4+K 84)/10)/10)=coeff (R 85) 0 ∧
    highPairValue 2 2 0 ((4+K 84)/10)=coeff (R 85) 1 ∧
    highPairValue 2 4 0 (K 84)=coeff (R 85) 2 at out85
  have triple85 : coeff (R 85) 0=4 ∧ coeff (R 85) 1=4 ∧
      coeff (R 85) 2=6 := by
    rw [k84] at out85
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at out85
    omega
  obtain ⟨a85,b85,c85⟩ := triple85
  clear row84 edge84 out85

  have row84four := split_four (R 84) (hw4 (84 : Fin 228))
  rw [a84,b84,c84] at row84four
  change R 84=2::2::4::D 84::(R 84).drop 4 at row84four
  have edge84four := h 84 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 2 4)
    ([2,2]++R 84) ([4,4]++R 85) at edge84four
  rw [row84four] at edge84four
  have fourth85 := actual_high_value (tableFrame 8) [2,2,2,2]
    ((R 84).drop 4) ([4,4]++R 85) 4 (D 84) 0 2 4 5 rfl rfl
    (padded_four_bound 4 (R 85) (hw4 (85 : Fin 228))) edge84four
  change highPairValue 4 (D 84) 0 (E 84)=D 85 at fourth85
  have q84 : (D 84+E 84)/10=0 := by omega
  have r84 : D 84%10=D 84 := Nat.mod_eq_of_lt (by omega)
  have d85eq : D 85=D 84+4 := by
    simpa only [highPairValue,q84,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,r84] using fourth85.symm
  have d85bounds : 4≤D 85 ∧ D 85≤8 := by omega
  clear row84four edge84four fourth85
  have e85bound : E 85≤1 := eb (85 : Fin 228)
  have k85rel : K 85=(D 85+E 85)/10 := relK (85 : Fin 228)
  have k85 : K 85=0 := by omega

  have row85 := split_three (R 85) (hw3 (85 : Fin 228))
  rw [a85,b85,c85] at row85
  have edge85 := h 85 (by decide)
  change Accept (rightFrame (tableFrame 9) 0 4 8)
    ([4,4]++R 85) ([8,8]++R 86) at edge85
  rw [row85] at edge85
  have out86 := low_three (tableFrame 9) 4 4 4 6 0 4 8
    ((R 85).drop 3) (R 86) rfl rfl (hw3 (86 : Fin 228)) edge85
  change lowJointValue 4 4 0 ((6+K 85)/10)=
      (coeff (R 86) 0,coeff (R 86) 1) ∧
    lowJointValue 4 6 0 (K 85)=
      (coeff (R 86) 1,coeff (R 86) 2) at out86
  have triple86 : coeff (R 86) 0=8 ∧ coeff (R 86) 1=8 ∧
      coeff (R 86) 2=12 := by
    rw [k85] at out86
    simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at out86
    omega
  obtain ⟨a86,b86,c86⟩ := triple86
  clear row85 edge85 out86

  have row85four := split_four (R 85) (hw4 (85 : Fin 228))
  rw [a85,b85,c85] at row85four
  change R 85=4::4::6::D 85::(R 85).drop 4 at row85four
  have edge85four := h 85 (by decide)
  change Accept (rightFrame (tableFrame 9) 0 4 8)
    ([4,4]++R 85) ([8,8]++R 86) at edge85four
  rw [row85four] at edge85four
  have fourth86 := congrArg Prod.snd
    (actual_low_value (tableFrame 9) [4,4,4,4]
      ((R 85).drop 4) ([8,8]++R 86) 6 (D 85) 0 4 8 4 rfl rfl
      (padded_four_bound 8 (R 86) (hw4 (86 : Fin 228))) edge85four)
  change lowPairValue 6 (D 85) 0 (E 85)=D 86 at fourth86
  have r85 : D 85%10=D 85 := Nat.mod_eq_of_lt (by omega)
  have r85e : (D 85+E 85)%10=D 85+E 85 := Nat.mod_eq_of_lt (by omega)
  have d86eq : D 86=2*D 85+E 85 := by
    simp only [lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,
      r85,r85e] at fourth86
    omega
  have d86bounds : 8≤D 86 ∧ D 86≤17 := by omega
  clear row85four edge85four fourth86

  have row86 := split_three (R 86) (hw3 (86 : Fin 228))
  rw [a86,b86,c86] at row86
  have edge86 := h 86 (by decide)
  change Accept (rightFrame (tableFrame 10) 0 8 16)
    ([8,8]++R 86) ([16,16]++R 87) at edge86
  rw [row86] at edge86
  have out87 := high_three (tableFrame 10) 8 8 8 12 0 8 16
    ((R 86).drop 3) (R 87) rfl rfl (hw3 (87 : Fin 228)) edge86
  change highPairValue 8 8 0 ((8+(12+K 86)/10)/10)=coeff (R 87) 0 ∧
    highPairValue 8 8 0 ((12+K 86)/10)=coeff (R 87) 1 ∧
    highPairValue 8 12 0 (K 86)=coeff (R 87) 2 at out87
  have triple87 : coeff (R 87) 0=16 ∧ coeff (R 87) 1=16 ∧
      coeff (R 87) 2=11 := by
    have bound : K 86≤1 := kb (86 : Fin 228)
    have ks : K 86=0 ∨ K 86=1 := by omega
    rcases ks with hk|hk <;> rw [hk] at out87 <;>
      simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at out87 <;> omega
  obtain ⟨a87,b87,c87⟩ := triple87
  clear row86 edge86 out87

  have row86four := split_four (R 86) (hw4 (86 : Fin 228))
  rw [a86,b86,c86] at row86four
  change R 86=8::8::12::D 86::(R 86).drop 4 at row86four
  have edge86four := h 86 (by decide)
  change Accept (rightFrame (tableFrame 10) 0 8 16)
    ([8,8]++R 86) ([16,16]++R 87) at edge86four
  rw [row86four] at edge86four
  have fourth87 := actual_high_value (tableFrame 10) [8,8,8,8]
    ((R 86).drop 4) ([16,16]++R 87) 12 (D 86) 0 8 16 5 rfl rfl
    (padded_four_bound 16 (R 87) (hw4 (87 : Fin 228))) edge86four
  change highPairValue 12 (D 86) 0 (E 86)=D 87 at fourth87
  have e86bound : E 86≤1 := eb (86 : Fin 228)
  have d87bounds : 2≤D 87 ∧ D 87≤11 :=
    high_twelve_bounded (D 86) (E 86) (D 87)
      d86bounds.1 d86bounds.2 e86bound fourth87
  clear row86four edge86four fourth87

  have row87 := split_three (R 87) (hw3 (87 : Fin 228))
  rw [a87,b87,c87] at row87
  have edge87 := h 87 (by decide)
  change Accept (rightFrame (tableFrame 11) 1 7 14)
    ([16,16]++R 87) ([14,14]++R 88) at edge87
  rw [row87] at edge87
  have out88 := low_three (tableFrame 11) 16 16 16 11 1 7 14
    ((R 87).drop 3) (R 88) rfl rfl (hw3 (88 : Fin 228)) edge87
  change lowJointValue 16 16 1 ((11+K 87)/10)=
      (coeff (R 88) 0,coeff (R 88) 1) ∧
    lowJointValue 16 11 1 (K 87)=
      (coeff (R 88) 1,coeff (R 88) 2) at out88
  have triple88 : coeff (R 88) 0=14 ∧ coeff (R 88) 1=14 ∧
      coeff (R 88) 2=3+K 87 := by
    have bound : K 87≤1 := kb (87 : Fin 228)
    have ks : K 87=0 ∨ K 87=1 := by omega
    rcases ks with hk|hk <;> rw [hk] at out88 <;>
      simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at out88 <;> omega
  obtain ⟨a88,b88,c88⟩ := triple88
  clear row87 edge87 out88

  have row87four := split_four (R 87) (hw4 (87 : Fin 228))
  rw [a87,b87,c87] at row87four
  change R 87=16::16::11::D 87::(R 87).drop 4 at row87four
  have edge87four := h 87 (by decide)
  change Accept (rightFrame (tableFrame 11) 1 7 14)
    ([16,16]++R 87) ([14,14]++R 88) at edge87four
  rw [row87four] at edge87four
  have fourth88 := congrArg Prod.snd
    (actual_low_value (tableFrame 11) [16,16,16,16]
      ((R 87).drop 4) ([14,14]++R 88) 11 (D 87) 1 7 14 4 rfl rfl
      (padded_four_bound 14 (R 88) (hw4 (88 : Fin 228))) edge87four)
  change lowPairValue 11 (D 87) 1 (E 87)=D 88 at fourth88
  clear row87four edge87four

  have row88 := split_three (R 88) (hw3 (88 : Fin 228))
  rw [a88,b88,c88] at row88
  have edge88 := h 88 (by decide)
  change Accept (rightFrame (tableFrame 12) 1 5 10)
    ([14,14]++R 88) ([10,10]++R 89) at edge88
  rw [row88] at edge88
  have out89 := high_three (tableFrame 12) 14 14 14 (3+K 87) 1 5 10
    ((R 88).drop 3) (R 89) rfl rfl (hw3 (89 : Fin 228)) edge88
  change highPairValue 14 14 1 ((14+((3+K 87)+K 88)/10)/10)=coeff (R 89) 0 ∧
    highPairValue 14 14 1 (((3+K 87)+K 88)/10)=coeff (R 89) 1 ∧
    highPairValue 14 (3+K 87) 1 (K 88)=coeff (R 89) 2 at out89
  have triple89 : coeff (R 89) 0=10 ∧ coeff (R 89) 1=10 ∧
      coeff (R 89) 2=8+K 87 := by
    have k87bound : K 87≤1 := kb (87 : Fin 228)
    have k88bound : K 88≤1 := kb (88 : Fin 228)
    have ks87 : K 87=0 ∨ K 87=1 := by omega
    have ks88 : K 88=0 ∨ K 88=1 := by omega
    rcases ks87 with h87|h87 <;> rcases ks88 with h88|h88 <;>
      rw [h87,h88] at out89 <;>
      simp only [highPairValue,lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at out89 <;> omega
  obtain ⟨a89,b89,c89⟩ := triple89
  clear row88 edge88 out89

  have row88four := split_four (R 88) (hw4 (88 : Fin 228))
  rw [a88,b88,c88] at row88four
  change R 88=14::14::(3+K 87)::D 88::(R 88).drop 4 at row88four
  have edge88four := h 88 (by decide)
  change Accept (rightFrame (tableFrame 12) 1 5 10)
    ([14,14]++R 88) ([10,10]++R 89) at edge88four
  rw [row88four] at edge88four
  have fourth89 := actual_high_value (tableFrame 12) [14,14,14,14]
    ((R 88).drop 4) ([10,10]++R 89) (3+K 87) (D 88) 1 5 10 5 rfl rfl
    (padded_four_bound 10 (R 89) (hw4 (89 : Fin 228))) edge88four
  change highPairValue (3+K 87) (D 88) 1 (E 88)=D 89 at fourth89
  have e87bound : E 87≤1 := eb (87 : Fin 228)
  have e88bound : E 88≤1 := eb (88 : Fin 228)
  have e89bound : E 89≤1 := eb (89 : Fin 228)
  have k87rel : K 87=(D 87+E 87)/10 := relK (87 : Fin 228)
  have k89rel : K 89=(D 89+E 89)/10 := relK (89 : Fin 228)
  have k87bound : K 87≤1 := kb (87 : Fin 228)
  have k89bound : K 89≤1 := kb (89 : Fin 228)
  have one87_zero89 : K 87=1 → K 89=0 := by
    intro one87
    have carry87 : (D 87+E 87)/10=1 := by omega
    have d88small : D 88≤4 :=
      low_eleven_one_small (D 87) (E 87) (D 88)
        d87bounds.2 e87bound carry87 fourth88
    have eq89 := fourth89
    rw [one87] at eq89
    change highPairValue 4 (D 88) 1 (E 88)=D 89 at eq89
    have d89eq : D 89=D 88+4 :=
      high_four_small (D 88) (E 88) (D 89) d88small e88bound eq89
    have d89small : D 89≤8 := by omega
    omega
  have q89zero : (coeff (R 89) 2+K 89)/10=0 := by
    by_cases zero87 : K 87=0
    · omega
    · have one87 : K 87=1 := by omega
      have zero89 := one87_zero89 one87
      omega
  clear row88four edge88four fourth88 fourth89

  have row89 := split_three (R 89) (hw3 (89 : Fin 228))
  rw [a89,b89,c89] at row89
  have edge89 := h 89 (by decide)
  change Accept (rightFrame (tableFrame 13) 1 1 2)
    ([10,10]++R 89) ([2,2]++R 90) at edge89
  rw [row89] at edge89
  have out90 := low_three (tableFrame 13) 10 10 10 (8+K 87) 1 1 2
    ((R 89).drop 3) (R 90) rfl rfl (hw3 (90 : Fin 228)) edge89
  change lowJointValue 10 10 1 (((8+K 87)+K 89)/10)=
      (coeff (R 90) 0,coeff (R 90) 1) ∧
    lowJointValue 10 (8+K 87) 1 (K 89)=
      (coeff (R 90) 1,coeff (R 90) 2) at out90
  have q89expr : ((8+K 87)+K 89)/10=0 := by omega
  have pair90 : coeff (R 90) 0=2 ∧ coeff (R 90) 1=1 := by
    have pair := out90.1
    rw [q89expr] at pair
    simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] at pair
    omega
  exact existing_phase90_pair21_impossible R h hw3 pair90.1 pair90.2

#print axioms right228_phase84_prefix224_small_fourth_impossible
end N76RightPhaseEightyFourPrefix224SmallFourthCut
