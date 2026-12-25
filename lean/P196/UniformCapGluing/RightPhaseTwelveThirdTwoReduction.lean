import P196.UniformCapGluing.RightPhaseSixteenPair517
import P196.UniformCapGluing.RightPhaseSixteenPair518
import P196.UniformCapGluing.RightPhaseTwelvePrefix204

/-!
SOURCE ONLY, UNCOMPILED.
For actual original Right228 rows, phase12 prefix[2,0,2] with fourth9..12
has fourth9. The actual moving phase15 edge sends fourth10/11 to
phase16 pair(5,18), and fourth12 to pair(5,17). The two existing source-only
physical cuts remove those alternatives. The remaining alternative has
phase16 prefix[5,9] and third9,15,16,17,18; no existence claim is made.
Each scalar projection uses a suffix of the same original row.
The phase16(6,0) alternative is removed by the existing phase16..22
prefix-orbit trace. There is no moving23 assumption, rank premise,
independent-port identification, common-width assumption or actual196 entry.
All imported proposals and this module still require native acceptance.
-/
namespace N76RightPhaseTwelveThirdTwoReduction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76UniformCapAccounting
open N76LiteralBridge N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseTwelvePrefix204
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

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

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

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

private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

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


private theorem initial_heads
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0) :
    coeff (R 13) 0=4 ∧ coeff (R 13) 1=2 ∧ coeff (R 14) 0=8 := by
  have e12 := actual_local_edge R h hw (12 : Fin 228)
  change LocalEdge true false 2 (coeff (R 12) 0) (coeff (R 12) 1)
    (coeff (R 13) 0) (coeff (R 13) 1) at e12
  rw [a12,b12] at e12
  obtain ⟨k,hk,ha,hb⟩ := high_arithmetic _ _ _ _ _ e12
  have pair13 : coeff (R 13) 0=4 ∧ coeff (R 13) 1=2 := by
    rcases carry_cases k hk with rfl|rfl
    all_goals
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at ha hb
      omega
  have e13 := actual_local_edge R h hw (13 : Fin 228)
  change LocalEdge false false 4 (coeff (R 13) 0) (coeff (R 13) 1)
    (coeff (R 14) 0) (coeff (R 14) 1) at e13
  rw [pair13.1,pair13.2] at e13
  obtain ⟨k,hk,ha,_hb⟩ := low_arithmetic _ _ _ _ _ e13
  have a14 : coeff (R 14) 0=8 := by
    rcases carry_cases k hk with rfl|rfl
    all_goals
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at ha
      omega
  exact ⟨pair13.1,pair13.2,a14⟩

private theorem low_two_first (k b c : Nat) (hk : k≤1)
    (h : lowJointValue 2 2 0 k=(b,c)) : b=4 := by
  have hf : (2+0)%10+(2+(2+k)/10)%10=b := congrArg Prod.fst h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hf
    omega

private theorem high_fourteen_pair (a b : Nat)
    (h : LocalEdge true false 8 8 4 a b) : a=16 ∧ b=12 := by
  obtain ⟨k,hk,ha,hb⟩ := high_arithmetic _ _ _ _ _ h
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at ha hb
    omega

private theorem scalar_fourth_partition
    (d12 d13 c14 d14 c15 d15 a16 b16 c16 k12 k13 k14 k15 : Nat)
    (hd : d12=9 ∨ d12=10 ∨ d12=11 ∨ d12=12)
    (hk12 : k12≤1) (hk13 : k13≤1) (hk14 : k14≤1) (hk15 : k15≤1)
    (e12 : highPairValue 2 d12 0 k12=d13)
    (e13 : lowJointValue 2 d13 0 k13=(c14,d14))
    (e14c : highPairValue 4 c14 0 ((d14+k14)/10)=c15)
    (e14d : highPairValue c14 d14 0 k14=d15)
    (e15ab : lowJointValue 12 c15 1 ((d15+k15)/10)=(a16,b16))
    (e15bc : lowJointValue c15 d15 1 k15=(b16,c16)) :
    ((d12=10 ∨ d12=11) ∧ a16=5 ∧ b16=18) ∨
    (d12=12 ∧ a16=5 ∧ b16=17) ∨
    (d12=9 ∧ ((a16=6 ∧ b16=0) ∨
      (a16=5 ∧ b16=9 ∧ (c16=9 ∨ c16=15 ∨ c16=16 ∨ c16=17 ∨ c16=18)))) := by
  rcases hd with rfl|rfl|rfl|rfl <;>
    rcases carry_cases k12 hk12 with rfl|rfl <;>
    rcases carry_cases k13 hk13 with rfl|rfl <;>
    rcases carry_cases k14 hk14 with rfl|rfl <;>
    rcases carry_cases k15 hk15 with rfl|rfl
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e12
    subst d13
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.mk.injEq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e13
    rcases e13 with ⟨hc14,hd14⟩
    subst c14
    subst d14
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e14c
    subst c15
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e14d
    subst d15
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Prod.mk.injEq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e15ab
    rcases e15ab with ⟨ha16,hb16⟩
    subst a16
    subst b16
    have hc16 := congrArg Prod.snd e15bc
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hc16
    subst c16
    omega

private theorem actual_pair_six_zero_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b16 : coeff (R 16) 1=0) : False := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have a16' : (capA 0 R ret (16 : Fin 228) : Nat)=6 := by
    change (R 16).headD 0=6
    simpa only [coeff,List.drop_zero] using a16
  have trace := prefix_orbit_phase16_six_to_phase22_five
    (capA 0 R ret) (capB 0 R ret) orbit a16'
  have lo : 9≤coeff (R 17) 1 := by
    have hb := trace.2.2.2.2.2.2.1
    change 9≤(R 17).tail.headD 0 at hb
    simpa only [coeff_one] using hb
  have e16 := actual_local_edge R h hw (16 : Fin 228)
  change LocalEdge true false 14 (coeff (R 16) 0) (coeff (R 16) 1)
    (coeff (R 17) 0) (coeff (R 17) 1) at e16
  rw [a16,b16] at e16
  obtain ⟨k,hk,_ha,hb⟩ := high_arithmetic _ _ _ _ _ e16
  rcases carry_cases k hk with rfl|rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at hb
    omega

private theorem actual_fourth_equations
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0)
    (c12 : coeff (R 12) 2=2) :
    let C := fun t : Nat => coeff (R t) 2
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    K 12≤1 ∧ K 13≤1 ∧ K 14≤1 ∧ K 15≤1 ∧
    highPairValue 2 (D 12) 0 (K 12)=D 13 ∧
    lowJointValue 2 (D 13) 0 (K 13)=(C 14,D 14) ∧
    highPairValue 4 (C 14) 0 ((D 14+K 14)/10)=C 15 ∧
    highPairValue (C 14) (D 14) 0 (K 14)=D 15 ∧
    lowJointValue 12 (C 15) 1 ((D 15+K 15)/10)=
      (coeff (R 16) 0,coeff (R 16) 1) ∧
    lowJointValue (C 15) (D 15) 1 (K 15)=
      (coeff (R 16) 1,C 16) := by
  dsimp only
  have hw3 : ∀ p : Fin 228,3≤(R p).length :=
    fun p => Nat.le_trans (by decide : 3≤4) (hw p)
  obtain ⟨a13,b13,a14⟩ := initial_heads R h hw3 a12 b12
  have hc13 := right228_high_pair_projection R 0 h (12 : Fin 228) 1 (by rfl) hw3
  change HighPairAllowed (coeff (R 12) 1) (coeff (R 12) 2)
    (coeff (R 13) 2) at hc13
  rw [b12,c12] at hc13
  have c13 : coeff (R 13) 2=2 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hc13
  have zlen (p : Fin 228) (v : Nat) : 5<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have l13 : 5<([4,4]++R 13).length := zlen (13 : Fin 228) 4
  have l14 : 5<([8,8]++R 14).length := zlen (14 : Fin 228) 8
  have l15 : 5<([16,16]++R 15).length := zlen (15 : Fin 228) 16
  have l16 : 5<([14,14]++R 16).length := zlen (16 : Fin 228) 14
  let T12 := (R 12).drop 4
  let T13 := (R 13).drop 4
  let T14 := (R 14).drop 4
  let T15 := (R 15).drop 4
  let k12 := exitCarry T12.reverse (tableFrame 12).highIn
  let k13 := exitCarry T13.reverse (tableFrame 13).highIn
  let k14 := exitCarry T14.reverse (tableFrame 14).highIn
  let k15 := exitCarry T15.reverse (tableFrame 15).highIn
  have bk12 : k12≤1 := actual_suffix_bound R h (12 : Fin 228) 4
  have bk13 : k13≤1 := actual_suffix_bound R h (13 : Fin 228) 4
  have bk14 : k14≤1 := actual_suffix_bound R h (14 : Fin 228) 4
  have bk15 : k15≤1 := actual_suffix_bound R h (15 : Fin 228) 4

  have row12 := split_four (R 12) (hw (12 : Fin 228))
  rw [a12,b12,c12] at row12
  change R 12=2::0::2::coeff (R 12) 3::T12 at row12
  have edge12 := h 12 (by decide)
  change Accept (rightFrame (tableFrame 12) 0 2 4)
    ([2,2]++R 12) ([4,4]++R 13) at edge12
  rw [row12] at edge12
  have e12 := actual_high_value (tableFrame 12) [2,2,2,0]
    T12 ([4,4]++R 13) 2 (coeff (R 12) 3) 0 2 4 5
    (by rfl) (by rfl) l13 edge12
  change highPairValue 2 (coeff (R 12) 3) 0 k12=coeff (R 13) 3 at e12

  have row13 := split_four (R 13) (hw (13 : Fin 228))
  rw [a13,b13,c13] at row13
  change R 13=4::2::2::coeff (R 13) 3::T13 at row13
  have edge13 := h 13 (by decide)
  change Accept (rightFrame (tableFrame 13) 0 4 8)
    ([4,4]++R 13) ([8,8]++R 14) at edge13
  rw [row13] at edge13
  have e13bc := actual_low_value (tableFrame 13) [4,4,4]
    (coeff (R 13) 3::T13) ([8,8]++R 14) 2 2 0 4 8 3
    (by rfl) (by rfl) (by omega) edge13
  rw [reverse_exit] at e13bc
  change lowJointValue 2 2 0 ((coeff (R 13) 3+k13)/10)=
    (coeff (R 14) 1,coeff (R 14) 2) at e13bc
  have bd13 : coeff (R 13) 3<19 := coeff_lt R h (13 : Fin 228) 3
  have inner13 : (coeff (R 13) 3+k13)/10≤1 := by omega
  have b14 := low_two_first _ _ _ inner13 e13bc
  have e13 := actual_low_value (tableFrame 13) [4,4,4,2]
    T13 ([8,8]++R 14) 2 (coeff (R 13) 3) 0 4 8 4
    (by rfl) (by rfl) l14 edge13
  change lowJointValue 2 (coeff (R 13) 3) 0 k13=
    (coeff (R 14) 2,coeff (R 14) 3) at e13

  have local14 := actual_local_edge R h hw3 (14 : Fin 228)
  change LocalEdge true false 8 (coeff (R 14) 0) (coeff (R 14) 1)
    (coeff (R 15) 0) (coeff (R 15) 1) at local14
  rw [a14,b14] at local14
  have pair15 := high_fourteen_pair _ _ local14
  have row14 := split_four (R 14) (hw (14 : Fin 228))
  rw [a14,b14] at row14
  change R 14=8::4::coeff (R 14) 2::coeff (R 14) 3::T14 at row14
  have edge14 := h 14 (by decide)
  change Accept (rightFrame (tableFrame 14) 0 8 16)
    ([8,8]++R 14) ([16,16]++R 15) at edge14
  rw [row14] at edge14
  have e14c := actual_high_value (tableFrame 14) [8,8,8]
    (coeff (R 14) 3::T14) ([16,16]++R 15) 4 (coeff (R 14) 2) 0 8 16 4
    (by rfl) (by rfl) (by omega) edge14
  rw [reverse_exit] at e14c
  change highPairValue 4 (coeff (R 14) 2) 0 ((coeff (R 14) 3+k14)/10)=
    coeff (R 15) 2 at e14c
  have e14d := actual_high_value (tableFrame 14) [8,8,8,4]
    T14 ([16,16]++R 15) (coeff (R 14) 2) (coeff (R 14) 3) 0 8 16 5
    (by rfl) (by rfl) l15 edge14
  change highPairValue (coeff (R 14) 2) (coeff (R 14) 3) 0 k14=
    coeff (R 15) 3 at e14d

  have row15 := split_four (R 15) (hw (15 : Fin 228))
  rw [pair15.1,pair15.2] at row15
  change R 15=16::12::coeff (R 15) 2::coeff (R 15) 3::T15 at row15
  have edge15 := h 15 (by decide)
  change Accept (rightFrame (tableFrame 15) 1 7 14)
    ([16,16]++R 15) ([14,14]++R 16) at edge15
  rw [row15] at edge15
  have e15ab := actual_low_value (tableFrame 15) [16,16,16]
    (coeff (R 15) 3::T15) ([14,14]++R 16) 12 (coeff (R 15) 2) 1 7 14 2
    (by rfl) (by rfl) (by omega) edge15
  rw [reverse_exit] at e15ab
  change lowJointValue 12 (coeff (R 15) 2) 1 ((coeff (R 15) 3+k15)/10)=
    (coeff (R 16) 0,coeff (R 16) 1) at e15ab
  have e15bc := actual_low_value (tableFrame 15) [16,16,16,12]
    T15 ([14,14]++R 16) (coeff (R 15) 2) (coeff (R 15) 3) 1 7 14 3
    (by rfl) (by rfl) (by omega) edge15
  change lowJointValue (coeff (R 15) 2) (coeff (R 15) 3) 1 k15=
    (coeff (R 16) 1,coeff (R 16) 2) at e15bc
  exact ⟨bk12,bk13,bk14,bk15,e12,e13,e14c,e14d,e15ab,e15bc⟩

/-- The actual phase12 third2 branch has fourth9 and can only reach the
stated phase16 prefix. The suffix carries in the proof belong to the same
original Right228 family; imported physical cuts remain required. -/
theorem right228_phase12_prefix202_fourth_nine_phase16_prefix59
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0)
    (c12 : coeff (R 12) 2=2)
    (dl : 9≤coeff (R 12) 3) (du : coeff (R 12) 3≤12) :
    coeff (R 12) 3=9 ∧ coeff (R 16) 0=5 ∧ coeff (R 16) 1=9 ∧
      (coeff (R 16) 2=9 ∨ coeff (R 16) 2=15 ∨ coeff (R 16) 2=16 ∨
        coeff (R 16) 2=17 ∨ coeff (R 16) 2=18) := by
  obtain ⟨hk12,hk13,hk14,hk15,e12,e13,e14c,e14d,e15ab,e15bc⟩ :=
    actual_fourth_equations R h hw a12 b12 c12
  have hd : coeff (R 12) 3=9 ∨ coeff (R 12) 3=10 ∨
      coeff (R 12) 3=11 ∨ coeff (R 12) 3=12 := by omega
  have cases16 := scalar_fourth_partition _ _ _ _ _ _ _ _ _ _ _ _ _
    hd hk12 hk13 hk14 hk15 e12 e13 e14c e14d e15ab e15bc
  have hw3 : ∀ p : Fin 228,3≤(R p).length :=
    fun p => Nat.le_trans (by decide : 3≤4) (hw p)
  rcases cases16 with bad18|bad17|good
  · exact False.elim (N76RightPhaseSixteenPair518.right228_phase16_ne_5_18
      R h hw3 ⟨bad18.2.1,bad18.2.2⟩)
  · exact False.elim (N76RightPhaseSixteenPair517.right228_phase16_ne_5_17
      R h hw3 ⟨bad17.2.1,bad17.2.2⟩)
  · rcases good.2 with bad60|remaining
    · exact False.elim (actual_pair_six_zero_impossible R h hw3 bad60.1 bad60.2)
    · exact ⟨good.1,remaining⟩

end N76RightPhaseTwelveThirdTwoReduction
#print axioms N76RightPhaseTwelveThirdTwoReduction.right228_phase12_prefix202_fourth_nine_phase16_prefix59
