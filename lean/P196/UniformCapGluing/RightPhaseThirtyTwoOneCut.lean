import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch
import P196.UniformCapGluing.RightPhaseThirtySixPrefix204

/-!
SOURCE ONLY, UNCOMPILED, NOT SELECTED FOR A NATIVE GATE.

An actual phase32 prefix[17,3,9] cannot have drop-three reverse exit one.
The finite zero-inlet latch first forces the actual phase33 exit to zero.
The original physical projections then give phase33 third13, phase34
third7 and phase35 third11. The same phase35 suffix carry produces
phase36 prefix[2,0,3] or[2,0,4], excluded by the original36..45 clocks.

Both imported new cuts remain source-only dependencies. All widths are
independently at least three, rotation is zero, and actual high inlets
at32/33/34/35 are0/0/1/0. This excludes one actual carry configuration;
it does not exclude every phase30-third14 cap or establish196 entry.
-/
namespace N76RightPhaseThirtyTwoOneCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseThirtyTwoZeroLatch N76RightPhaseThirtySixPrefix204
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact existing private support: carry_cases. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact existing private support: high_arithmetic. -/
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

/- Exact existing private support: low_arithmetic. -/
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

/- Exact existing private support: returning_right. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact existing private support: reverse_exit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact existing private support: actual_high_value. -/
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

/- Exact existing private support: actual_low_value. -/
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

/- Exact existing private support: actual_suffix_bound. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact existing private support: split_three. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact existing private support: coeff_zero. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact existing private support: coeff_one. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/-- The original phase32 triple[17,3,9] excludes actual reverse suffix
carry one. Every projected value uses the same physical row and inlet. -/
theorem right228_phase32_prefix1739_one_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a32 : coeff (R 32) 0=17) (b32 : coeff (R 32) 1=3)
    (c32 : coeff (R 32) 2=9)
    (one32 : exitCarry ((R 32).drop 3).reverse (tableFrame 32).highIn=1) :
    False := by
  let T32 := (R 32).drop 3
  let T33 := (R 33).drop 3
  let T34 := (R 34).drop 3
  let T35 := (R 35).drop 3
  let k32 := exitCarry T32.reverse (tableFrame 32).highIn
  let k33 := exitCarry T33.reverse (tableFrame 33).highIn
  let k34 := exitCarry T34.reverse (tableFrame 34).highIn
  let k35 := exitCarry T35.reverse (tableFrame 35).highIn
  have k32one : k32=1 := one32
  have hk33 : k33≤1 := actual_suffix_bound R h (33 : Fin 228) 3
  have hk34 : k34≤1 := actual_suffix_bound R h (34 : Fin 228) 3
  have hk35 : k35≤1 := actual_suffix_bound R h (35 : Fin 228) 3
  have k33zero : k33=0 := by
    rcases carry_cases k33 hk33 with hz|ho
    · exact hz
    · have one33 : exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=1 := ho
      exact False.elim
        (right228_phase32_prefix1739_no_double_one R h hw a32 b32 c32 one32 one33)
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have first32 : (capA 0 R ret (32 : Fin 228) : Nat)=17 := by
    change (R 32).headD 0=17
    simpa only [coeff_zero] using a32
  have second32 : (capB 0 R ret (32 : Fin 228) : Nat)=3 := by
    change (R 32).tail.headD 0=3
    simpa only [coeff_one] using b32
  have local32 := orbit (32 : Fin 228)
  change LocalEdge true false 8 (capA 0 R ret 32) (capB 0 R ret 32)
    (capA 0 R ret 33) (capB 0 R ret 33) at local32
  rw [first32,second32] at local32
  obtain ⟨j32,hj32,h33a,h33b⟩ := high_arithmetic 8 17 3 _ _ local32
  have q32 : (3+j32)/10=0 := by omega
  rw [q32] at h33a h33b
  have a33 : coeff (R 33) 0=16 := by
    simpa only [coeff_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h33a
  have b33 : coeff (R 33) 1=11 := by
    simpa only [coeff_one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h33b
  have length32 : 3≤(R (32 : Nat)).length := hw (32 : Fin 228)
  have length33 : 3≤(R (33 : Nat)).length := hw (33 : Fin 228)
  have length34 : 3≤(R (34 : Nat)).length := hw (34 : Fin 228)
  have length35 : 3≤(R (35 : Nat)).length := hw (35 : Fin 228)
  have length36 : 3≤(R (36 : Nat)).length := hw (36 : Fin 228)
  have row32 := split_three (R 32) length32
  rw [a32,b32,c32] at row32
  change R 32=17::3::9::T32 at row32
  have edge32 := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32
  rw [row32] at edge32
  have long33 : 4<([16,16]++R (33 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third33 := actual_high_value (tableFrame 32) [8,8,17] T32
    ([16,16]++R 33) 3 9 0 8 16 4 (by rfl) (by rfl) long33 edge32
  change highPairValue 3 9 1 k32=coeff (R 33) 2 at third33
  rw [k32one] at third33
  have c33 : coeff (R 33) 2=13 := by
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using third33.symm
  have first33 : (capA 0 R ret (33 : Fin 228) : Nat)=16 := by
    change (R 33).headD 0=16
    simpa only [coeff_zero] using a33
  have second33 : (capB 0 R ret (33 : Fin 228) : Nat)=11 := by
    change (R 33).tail.headD 0=11
    simpa only [coeff_one] using b33
  have local33 := orbit (33 : Fin 228)
  change LocalEdge false false 16 (capA 0 R ret 33) (capB 0 R ret 33)
    (capA 0 R ret 34) (capB 0 R ret 34) at local33
  rw [first33,second33] at local33
  obtain ⟨j33,hj33,h34a,_h34b⟩ := low_arithmetic 16 16 11 _ _ local33
  have q33 : (11+j33)/10=1 := by omega
  rw [q33] at h34a
  have a34 : coeff (R 34) 0=14 := by
    simpa only [coeff_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h34a
  have row33 := split_three (R 33) length33
  rw [a33,b33,c33] at row33
  change R 33=16::11::13::T33 at row33
  have edge33 := h 33 (by decide)
  change Accept (rightFrame (tableFrame 33) 1 7 14)
    ([16,16]++R 33) ([14,14]++R 34) at edge33
  rw [row33] at edge33
  have long34 : 3+1<([14,14]++R (34 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair34 := actual_low_value (tableFrame 33) [16,16,16] T33
    ([14,14]++R 34) 11 13 1 7 14 3 (by rfl) (by rfl) long34 edge33
  change lowJointValue 11 13 1 k33=(coeff (R 34) 1,coeff (R 34) 2) at pair34
  rw [k33zero] at pair34
  have b34 : coeff (R 34) 1=4 := by
    have hh := congrArg Prod.fst pair34
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using hh.symm
  have c34 : coeff (R 34) 2=7 := by
    have hh := congrArg Prod.snd pair34
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hh.symm
  have first34 : (capA 0 R ret (34 : Fin 228) : Nat)=14 := by
    change (R 34).headD 0=14
    simpa only [coeff_zero] using a34
  have second34 : (capB 0 R ret (34 : Fin 228) : Nat)=4 := by
    change (R 34).tail.headD 0=4
    simpa only [coeff_one] using b34
  have local34 := orbit (34 : Fin 228)
  change LocalEdge true false 14 (capA 0 R ret 34) (capB 0 R ret 34)
    (capA 0 R ret 35) (capB 0 R ret 35) at local34
  rw [first34,second34] at local34
  obtain ⟨j34,hj34,h35a,h35b⟩ := high_arithmetic 14 14 4 _ _ local34
  have q34 : (4+j34)/10=0 := by omega
  rw [q34] at h35a h35b
  have a35 : coeff (R 35) 0=10 := by
    simpa only [coeff_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h35a
  have b35 : coeff (R 35) 1=9 := by
    simpa only [coeff_one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using h35b
  have row34 := split_three (R 34) length34
  rw [a34,b34,c34] at row34
  change R 34=14::4::7::T34 at row34
  have edge34 := h 34 (by decide)
  change Accept (rightFrame (tableFrame 34) 1 5 10)
    ([14,14]++R 34) ([10,10]++R 35) at edge34
  rw [row34] at edge34
  have long35 : 4<([10,10]++R (35 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third35 := actual_high_value (tableFrame 34) [14,14,14] T34
    ([10,10]++R 35) 4 7 1 5 10 4 (by rfl) (by rfl) long35 edge34
  change highPairValue 4 7 1 k34=coeff (R 35) 2 at third35
  have quotient34 : (7+k34)/10=0 := by omega
  have c35 : coeff (R 35) 2=11 := by
    simpa only [highPairValue,quotient34,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using third35.symm
  have row35 := split_three (R 35) length35
  rw [a35,b35,c35] at row35
  change R 35=10::9::11::T35 at row35
  have edge35 := h 35 (by decide)
  change Accept (rightFrame (tableFrame 35) 1 1 2)
    ([10,10]++R 35) ([2,2]++R 36) at edge35
  rw [row35] at edge35
  have long36 : 3+1<([2,2]++R (36 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pairAB := actual_low_value (tableFrame 35) [10,10] (11::T35)
    ([2,2]++R 36) 10 9 1 1 2 2 (by rfl) (by rfl) (by omega) edge35
  rw [reverse_exit] at pairAB
  change lowJointValue 10 9 1 ((11+k35)/10)=
    (coeff (R 36) 0,coeff (R 36) 1) at pairAB
  have quotient35 : (11+k35)/10=1 := by omega
  rw [quotient35] at pairAB
  have a36 : coeff (R 36) 0=2 := by
    have hh := congrArg Prod.fst pairAB
    simpa only [lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh.symm
  have b36 : coeff (R 36) 1=0 := by
    have hh := congrArg Prod.snd pairAB
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh.symm
  have pairBC := actual_low_value (tableFrame 35) [10,10,10] T35
    ([2,2]++R 36) 9 11 1 1 2 3 (by rfl) (by rfl) long36 edge35
  change lowJointValue 9 11 1 k35=(coeff (R 36) 1,coeff (R 36) 2) at pairBC
  have third36 := congrArg Prod.snd pairBC
  change 2+(11+k35)%10=coeff (R 36) 2 at third36
  have options : coeff (R 36) 2=3 ∨ coeff (R 36) 2=4 := by omega
  rcases options with hc|hc
  · exact right228_phase36_prefix203_impossible R h hw a36 b36 hc
  · exact right228_phase36_prefix204_impossible R h hw a36 b36 hc

end N76RightPhaseThirtyTwoOneCut
#print axioms N76RightPhaseThirtyTwoOneCut.right228_phase32_prefix1739_one_impossible
