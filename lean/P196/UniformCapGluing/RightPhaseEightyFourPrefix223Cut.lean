import P196.UniformCapGluing.RightPhaseNinetyTwoHeadTenFifteenCut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Correction of the held original84 prefix223 draft. The original86
physical projection gives second87=16, not17. Keeping that exact value,
the original84--91 third stream forces head90=1 or head92=6.
The original moving91 collar or retained original93--95 obstruction
then closes the branch. No fourth-column correlation is used.
The old public width4 type is preserved exactly; original clocks,
same-row suffix exits, and independent widths are unchanged.
All reused declarations and prior classification receive zero new credit.
The failed source and its dependent metadata remain immutable history.
-/
namespace N76RightPhaseEightyFourPrefix223Cut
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

private theorem high88_small_tail
    (b c k y z : Nat) (hk : k≤1)
    (hcase : (b=13 ∧ c=9) ∨ (b=14 ∧ c≤2))
    (hy : y=(b+1)%10+5)
    (hz : z=(c+1)%10+(b+(c+k)/10)%10) :
    (y=9 ∧ 3≤z ∧ z≤4) ∨ (y=10 ∧ 5≤z ∧ z≤7) := by
  have ks : k=0 ∨ k=1 := by omega
  rcases hcase with ⟨hb,hc⟩|⟨hb,hc⟩
  · rcases ks with hk|hk <;> rw [hb,hc,hk] at hz <;> rw [hb] at hy <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy hz <;> omega
  · have cs : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases cs with hc|hc|hc <;> rcases ks with hk|hk <;>
      rw [hb,hc,hk] at hz <;> rw [hb] at hy <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy hz <;> omega

private theorem low89_ten_small_third
    (c k a b d : Nat) (hclo : 5≤c) (hchi : c≤7) (hk : k≤1)
    (first : lowJointValue 10 10 1 ((c+k)/10)=(a,b))
    (second : lowJointValue 10 c 1 k=(b,d)) :
    a=2 ∧ b=1 ∧ 11≤d ∧ d≤16 := by
  have cs : c=5 ∨ c=6 ∨ c=7 := by omega
  have ks : k=0 ∨ k=1 := by omega
  rcases cs with hc|hc|hc <;> rcases ks with hk|hk <;>
    rw [hc,hk] at first second <;>
    simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Prod.mk.injEq] at first second <;> omega

private theorem high90_prefix21_third
    (c k a b d : Nat) (hclo : 11≤c) (hchi : c≤16) (hk : k≤1)
    (first : highPairValue 2 2 0 ((1+(c+k)/10)/10)=a)
    (second : highPairValue 2 1 0 ((c+k)/10)=b)
    (third : highPairValue 1 c 0 k=d) :
    a=4 ∧ b=3 ∧ 3≤d ∧ d≤8 := by
  have q : (c+k)/10=1 := by omega
  have qc : c/10=1 := by omega
  have balance := Nat.mod_add_div c 10
  rw [qc] at balance
  rw [q] at first second
  change c%10+(1+(c+k)/10)%10=d at third
  rw [q] at third
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    at first second third
  omega

theorem right228_phase84_prefix223_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a84 : coeff (R 84) 0=2) (b84 : coeff (R 84) 1=2)
    (c84 : coeff (R 84) 2=3) : False := by
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have kb (p : Fin 228) : K p≤1 := actual_suffix_bound R h p 3
  have cb (p : Fin 228) : coeff (R p) 2≤18 := by
    have member : coeff (R p) 2 ∈
        coeff (R p) 0::coeff (R p) 1::coeff (R p) 2::(R p).drop 3 := by simp
    rw [←split_three (R p) (hw3 p)] at member
    exact (h p p.isLt).1 _ (by simp [member])
  have k84b : K 84≤1 := kb (84 : Fin 228)
  have k85b : K 85≤1 := kb (85 : Fin 228)
  have k86b : K 86≤1 := kb (86 : Fin 228)
  have k87b : K 87≤1 := kb (87 : Fin 228)
  have k88b : K 88≤1 := kb (88 : Fin 228)
  have k89b : K 89≤1 := kb (89 : Fin 228)
  have k90b : K 90≤1 := kb (90 : Fin 228)
  have k91b : K 91≤1 := kb (91 : Fin 228)

  have row84 := split_three (R 84) (hw3 (84 : Fin 228))
  rw [a84,b84,c84] at row84
  have edge84 := h 84 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 2 4)
    ([2,2]++R 84) ([4,4]++R 85) at edge84
  rw [row84] at edge84
  have out85 := high_three (tableFrame 8) 2 2 2 3 0 2 4
    ((R 84).drop 3) (R 85) rfl rfl (hw3 (85 : Fin 228)) edge84
  change highPairValue 2 2 0 ((2+(3+K 84)/10)/10)=coeff (R 85) 0 ∧
    highPairValue 2 2 0 ((3+K 84)/10)=coeff (R 85) 1 ∧
    highPairValue 2 3 0 (K 84)=coeff (R 85) 2 at out85
  have pair85 : coeff (R 85) 0=4 ∧ coeff (R 85) 1=4 ∧
      coeff (R 85) 2=5 := by
    have cases84 : K 84=0 ∨ K 84=1 := by omega
    rcases cases84 with hk|hk <;> rw [hk] at out85 <;>
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at out85 <;>
      rcases out85 with ⟨ha,hb,hc⟩ <;> exact ⟨ha.symm,hb.symm,hc.symm⟩
  rcases pair85 with ⟨a85,b85,c85⟩
  clear row84 edge84 out85

  have row85 := split_three (R 85) (hw3 (85 : Fin 228))
  rw [a85,b85,c85] at row85
  have edge85 := h 85 (by decide)
  change Accept (rightFrame (tableFrame 9) 0 4 8)
    ([4,4]++R 85) ([8,8]++R 86) at edge85
  rw [row85] at edge85
  have out86 := low_three (tableFrame 9) 4 4 4 5 0 4 8
    ((R 85).drop 3) (R 86) rfl rfl (hw3 (86 : Fin 228)) edge85
  change lowJointValue 4 4 0 ((5+K 85)/10)=
      (coeff (R 86) 0,coeff (R 86) 1) ∧
    lowJointValue 4 5 0 (K 85)=(coeff (R 86) 1,coeff (R 86) 2) at out86
  have pair86 : coeff (R 86) 0=8 ∧ coeff (R 86) 1=8 ∧
      coeff (R 86) 2=10+K 85 := by
    have cases85 : K 85=0 ∨ K 85=1 := by omega
    rcases cases85 with hk|hk <;> rw [hk] at out86 ⊢ <;>
      simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Prod.mk.injEq] at out86 <;> omega
  rcases pair86 with ⟨a86,b86,c86⟩
  clear row85 edge85 out86

  have row86 := split_three (R 86) (hw3 (86 : Fin 228))
  rw [a86,b86,c86] at row86
  have edge86 := h 86 (by decide)
  change Accept (rightFrame (tableFrame 10) 0 8 16)
    ([8,8]++R 86) ([16,16]++R 87) at edge86
  rw [row86] at edge86
  have out87 := high_three (tableFrame 10) 8 8 8 (10+K 85) 0 8 16
    ((R 86).drop 3) (R 87) rfl rfl (hw3 (87 : Fin 228)) edge86
  change highPairValue 8 8 0 ((8+(10+K 85+K 86)/10)/10)=coeff (R 87) 0 ∧
    highPairValue 8 8 0 ((10+K 85+K 86)/10)=coeff (R 87) 1 ∧
    highPairValue 8 (10+K 85) 0 (K 86)=coeff (R 87) 2 at out87
  have pair87 : coeff (R 87) 0=16 ∧ coeff (R 87) 1=16 ∧
      coeff (R 87) 2=9+K 85 := by
    have cases85 : K 85=0 ∨ K 85=1 := by omega
    have cases86 : K 86=0 ∨ K 86=1 := by omega
    rcases cases85 with h5|h5 <;> rcases cases86 with h6|h6 <;>
      rw [h5,h6] at out87 <;> rw [h5] <;>
      simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at out87 <;>
      omega
  rcases pair87 with ⟨a87,b87,c87⟩
  clear row86 edge86 out87

  have row87 := split_three (R 87) (hw3 (87 : Fin 228))
  rw [a87,b87,c87] at row87
  have edge87 := h 87 (by decide)
  change Accept (rightFrame (tableFrame 11) 1 7 14)
    ([16,16]++R 87) ([14,14]++R 88) at edge87
  rw [row87] at edge87
  have out88 := low_three (tableFrame 11) 16 16 16 (9+K 85) 1 7 14
    ((R 87).drop 3) (R 88) rfl rfl (hw3 (88 : Fin 228)) edge87
  change lowJointValue 16 16 1 ((9+K 85+K 87)/10)=
      (coeff (R 88) 0,coeff (R 88) 1) ∧
    lowJointValue 16 (9+K 85) 1 (K 87)=
      (coeff (R 88) 1,coeff (R 88) 2) at out88
  have pair88 : coeff (R 88) 0=14 ∧
      coeff (R 88) 1=13+(9+K 85+K 87)/10 ∧
      coeff (R 88) 2=(9+K 85+1)%10+(9+K 85+K 87)%10 := by
    have cases85 : K 85=0 ∨ K 85=1 := by omega
    have cases87 : K 87=0 ∨ K 87=1 := by omega
    rcases cases85 with h5|h5 <;> rcases cases87 with h7|h7 <;>
      rw [h5,h7] at out88 ⊢ <;>
      simp only [lowJointValue,lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Prod.mk.injEq] at out88 <;> omega
  rcases pair88 with ⟨a88,b88,c88⟩
  have b88range : 13≤coeff (R 88) 1 ∧ coeff (R 88) 1≤14 := by omega
  have small88 :
      (coeff (R 88) 1=13 ∧ coeff (R 88) 2=9) ∨
      (coeff (R 88) 1=14 ∧ coeff (R 88) 2≤2) := by
    have cases85 : K 85=0 ∨ K 85=1 := by omega
    have cases87 : K 87=0 ∨ K 87=1 := by omega
    rcases cases85 with h5|h5 <;> rcases cases87 with h7|h7 <;>
      rw [h5,h7] at b88 c88 <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at b88 c88 <;> omega
  clear row87 edge87 out88

  have row88 := split_three (R 88) (hw3 (88 : Fin 228))
  rw [a88] at row88
  have edge88 := h 88 (by decide)
  change Accept (rightFrame (tableFrame 12) 1 5 10)
    ([14,14]++R 88) ([10,10]++R 89) at edge88
  rw [row88] at edge88
  have out89 := high_three (tableFrame 12) 14 14 (coeff (R 88) 1)
    (coeff (R 88) 2) 1 5 10 ((R 88).drop 3) (R 89)
    rfl rfl (hw3 (89 : Fin 228)) edge88
  change highPairValue 14 14 1
      ((coeff (R 88) 1+(coeff (R 88) 2+K 88)/10)/10)=coeff (R 89) 0 ∧
    highPairValue 14 (coeff (R 88) 1) 1
      ((coeff (R 88) 2+K 88)/10)=coeff (R 89) 1 ∧
    highPairValue (coeff (R 88) 1) (coeff (R 88) 2) 1 (K 88)=
      coeff (R 89) 2 at out89
  have c88bound : coeff (R 88) 2≤18 := cb (88 : Fin 228)
  have q88bound : (coeff (R 88) 2+K 88)/10≤1 := by omega
  have middle88 : (coeff (R 88) 1+(coeff (R 88) 2+K 88)/10)/10=1 := by omega
  have forward88 : (coeff (R 88) 1+1)/10=1 := by omega
  have a89 : coeff (R 89) 0=10 := by
    have he := out89.1
    rw [middle88] at he
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using he.symm
  have b89 : coeff (R 89) 1=(coeff (R 88) 1+1)%10+5 := by
    have he := out89.2.1
    change (coeff (R 88) 1+1)%10+
      (14+(coeff (R 88) 1+(coeff (R 88) 2+K 88)/10)/10)%10=
      coeff (R 89) 1 at he
    rw [middle88] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he.symm
  have c89 : coeff (R 89) 2=(coeff (R 88) 2+1)%10+
      (coeff (R 88) 1+(coeff (R 88) 2+K 88)/10)%10 := by
    have he := out89.2.2
    change (coeff (R 88) 2+(coeff (R 88) 1+1)/10)%10+
      (coeff (R 88) 1+(coeff (R 88) 2+K 88)/10)%10=
      coeff (R 89) 2 at he
    rw [forward88] at he
    exact he.symm
  have b89range : 9≤coeff (R 89) 1 ∧ coeff (R 89) 1≤10 := by omega
  have cases89 :
      (coeff (R 89) 1=9 ∧ 3≤coeff (R 89) 2 ∧ coeff (R 89) 2≤4) ∨
      (coeff (R 89) 1=10 ∧ 5≤coeff (R 89) 2 ∧ coeff (R 89) 2≤7) :=
    high88_small_tail _ _ _ _ _ k88b small88 b89 c89
  clear row88 edge88 out89

  have row89 := split_three (R 89) (hw3 (89 : Fin 228))
  rw [a89] at row89
  have edge89 := h 89 (by decide)
  change Accept (rightFrame (tableFrame 13) 1 1 2)
    ([10,10]++R 89) ([2,2]++R 90) at edge89
  rw [row89] at edge89
  have out90 := low_three (tableFrame 13) 10 10 (coeff (R 89) 1)
    (coeff (R 89) 2) 1 1 2 ((R 89).drop 3) (R 90)
    rfl rfl (hw3 (90 : Fin 228)) edge89
  change lowJointValue 10 (coeff (R 89) 1) 1
      ((coeff (R 89) 2+K 89)/10)=(coeff (R 90) 0,coeff (R 90) 1) ∧
    lowJointValue (coeff (R 89) 1) (coeff (R 89) 2) 1 (K 89)=
      (coeff (R 90) 1,coeff (R 90) 2) at out90
  rcases cases89 with ⟨hb89,hc89lo,hc89hi⟩|⟨hb89,hc89lo,hc89hi⟩
  · have q89zero : (coeff (R 89) 2+K 89)/10=0 := by omega
    have a90one : coeff (R 90) 0=1 := by
      have he := congrArg Prod.fst out90.1
      rw [hb89,q89zero] at he
      simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using he.symm
    exact N76RightPhaseNinetyTwoHeadTenFifteenCut.right228_phase90_one_or_phase92_six_impossible
      R h hw3 (Or.inl a90one)
  · rw [hb89] at out90
    have pair90 := low89_ten_small_third
      (coeff (R 89) 2) (K 89) (coeff (R 90) 0) (coeff (R 90) 1)
      (coeff (R 90) 2) hc89lo hc89hi k89b out90.1 out90.2
    rcases pair90 with ⟨a90,b90,c90lo,c90hi⟩
    clear row89 edge89 out90

    have row90 := split_three (R 90) (hw3 (90 : Fin 228))
    rw [a90,b90] at row90
    have edge90 := h 90 (by decide)
    change Accept (rightFrame (tableFrame 14) 0 2 4)
      ([2,2]++R 90) ([4,4]++R 91) at edge90
    rw [row90] at edge90
    have out91 := high_three (tableFrame 14) 2 2 1 (coeff (R 90) 2) 0 2 4
      ((R 90).drop 3) (R 91) rfl rfl (hw3 (91 : Fin 228)) edge90
    change highPairValue 2 2 0 ((1+(coeff (R 90) 2+K 90)/10)/10)=
        coeff (R 91) 0 ∧
      highPairValue 2 1 0 ((coeff (R 90) 2+K 90)/10)=coeff (R 91) 1 ∧
      highPairValue 1 (coeff (R 90) 2) 0 (K 90)=coeff (R 91) 2 at out91
    have pair91 := high90_prefix21_third
      (coeff (R 90) 2) (K 90) (coeff (R 91) 0) (coeff (R 91) 1)
      (coeff (R 91) 2) c90lo c90hi k90b out91.1 out91.2.1 out91.2.2
    rcases pair91 with ⟨a91,b91,c91lo,c91hi⟩
    clear row90 edge90 out91

    have row91 := split_three (R 91) (hw3 (91 : Fin 228))
    rw [a91,b91] at row91
    have edge91 := h 91 (by decide)
    change Accept (rightFrame (tableFrame 15) 0 4 8)
      ([4,4]++R 91) ([8,8]++R 92) at edge91
    rw [row91] at edge91
    have out92 := actual_low_value (tableFrame 15) [4,4,4]
      ((R 91).drop 3) ([8,8]++R 92) 3 (coeff (R 91) 2) 0 4 8 2 rfl rfl
      (by have width : 3≤(R (92 : Nat)).length := hw3 (92 : Fin 228)
          simp only [List.length_append,List.length_cons,List.length_nil]
          omega) edge91
    change lowJointValue 3 (coeff (R 91) 2) 0 (K 91)=
      (coeff (R 92) 0,coeff (R 92) 1) at out92
    have q91zero : (coeff (R 91) 2+K 91)/10=0 := by omega
    have a92six : coeff (R 92) 0=6 := by
      have he := congrArg Prod.fst out92
      change (3+0)%10+(3+(coeff (R 91) 2+K 91)/10)%10=coeff (R 92) 0 at he
      rw [q91zero] at he
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using he.symm
    exact N76RightPhaseNinetyTwoHeadTenFifteenCut.right228_phase90_one_or_phase92_six_impossible
      R h hw3 (Or.inr a92six)

#print axioms right228_phase84_prefix223_impossible
end N76RightPhaseEightyFourPrefix223Cut
