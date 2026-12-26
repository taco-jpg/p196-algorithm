import P196.UniformCapGluing.RightPhaseFiftyFourHeadSelection
import P196.UniformCapGluing.RightLowJointProjection

/-!
Exact relocation of the generic phase49 pair814 orbit/carry proofs.
Their original proofs do not use the later phase46 or phase30/C9
specializations. The original source and its public compatibility API
are retained separately. This factoring receives no new mathematical
credit and remains uncompiled until canonical verification.
-/
namespace N76RightPhaseFortyNinePair814Carry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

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

private theorem low_arithmetic_with_collar (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 ∧
      (u+(a+(b+k)/10)/10)%10=(u+u/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm,hc⟩
  · simp [localStep,hc] at hs

private theorem moving53_head (a b y z : Nat)
    (ha : a≤18) (hb : b≤18)
    (h : LocalEdge false true 10 a b y z) : a=10 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  change (if decide ((10+(a+(b+(e+k)/10)/10)/10)%10=1) &&
      decide ((a+1)%10+(a+(b+(e+k)/10)/10)%10=2) then
      some ((b+(a+1)/10)%10+(b+(e+k)/10)%10,
        (e+(b+(a+1)/10)/10)%10+(e+k)%10)
    else none)=some (y,z) at hs
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have outer : (a+(b+(e+k)/10)/10)/10≤1 := by omega
  have collar : (10+(a+(b+(e+k)/10)/10)/10)%10=1 := by
    by_cases hc : (10+(a+(b+(e+k)/10)/10)/10)%10=1
    · exact hc
    · simp [hc] at hs
      simpa only [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod] using hs.1.1
  have first : (a+1)%10+(a+(b+(e+k)/10)/10)%10=2 := by
    by_cases hf : (a+1)%10+(a+(b+(e+k)/10)/10)%10=2
    · exact hf
    · simp [collar,hf] at hs
  have outer_one : (a+(b+(e+k)/10)/10)/10=1 := by omega
  have lower : 9≤a := by omega
  have left_one : (a+1)/10=1 := by omega
  omega

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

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

private theorem split_two (V : List Nat) (hv : 2≤V.length) :
    V=coeff V 0::coeff V 1::V.drop 2 := by
  match V with
  | a::b::T => rfl
  | [] => simp at hv
  | [_] => simp at hv

theorem prefix_orbit_phase49_prefix814_next_second_eight
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a49 : (A (49 : Fin 228) : Nat)=8)
    (b49 : (B (49 : Fin 228) : Nat)=14) :
    (B (50 : Fin 228) : Nat)=8 := by
  have boundA (t : Fin 228) : (A t : Nat)≤18 :=
    Nat.le_of_lt_succ (A t).isLt
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have e49 := h (49 : Fin 228)
  change LocalEdge false false 4 (A 49) (B 49) (A 50) (B 50) at e49
  rw [a49,b49] at e49
  obtain ⟨k49,hk49,first49,second49,_collar49⟩ :=
    low_arithmetic_with_collar 4 8 14 _ _ e49
  have q49 : (14+k49)/10=1 := by omega
  have a50 : (A (50 : Fin 228) : Nat)=17 := by
    simpa only [q49,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using first49
  have b50 : (B (50 : Fin 228) : Nat)=8+k49 := by
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      at second49
    omega
  clear first49 second49 _collar49 e49
  have zero49 : k49=0 := by
    by_cases zero : k49=0
    · exact zero
    have one49 : k49=1 := by omega
    have b50nine : (B (50 : Fin 228) : Nat)=9 := by omega
    have e50 := h (50 : Fin 228)
    change LocalEdge true false 8 (A 50) (B 50) (A 51) (B 51) at e50
    rw [a50,b50nine] at e50
    obtain ⟨k50,hk50,first50,second50⟩ := high_arithmetic 8 17 9 _ _ e50
    have q50 : (9+k50)/10≤1 := by omega
    have outer50 : (17+(9+k50)/10)/10=1 := by omega
    have a51 : (A (51 : Fin 228) : Nat)=16 := by
      simpa only [outer50,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero] using first50
    have cases51 : (B (51 : Fin 228) : Nat)=7 ∨
        (B (51 : Fin 228) : Nat)=8 := by
      have casesK : k50=0 ∨ k50=1 := by omega
      rcases casesK with hk|hk <;>
        simp only [hk,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
          Nat.add_zero,Nat.zero_add] at second50 <;> omega
    clear e50 first50 second50
    have e51 := h (51 : Fin 228)
    change LocalEdge false false 16 (A 51) (B 51) (A 52) (B 52) at e51
    rw [a51] at e51
    obtain ⟨k51,hk51,first51,_second51,_collar51⟩ :=
      low_arithmetic_with_collar 16 16 _ _ _ e51
    have q51 : ((B (51 : Fin 228) : Nat)+k51)/10=0 := by
      rcases cases51 with seven|eight <;> omega
    have a52 : (A (52 : Fin 228) : Nat)=13 := by
      simpa only [q51,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero] using first51
    clear e51 first51 _second51 _collar51
    have e52 := h (52 : Fin 228)
    change LocalEdge true false 14 (A 52) (B 52) (A 53) (B 53) at e52
    rw [a52] at e52
    obtain ⟨k52,hk52,first52,_second52⟩ := high_arithmetic 14 13 _ _ _ e52
    have q52 : ((B (52 : Fin 228) : Nat)+k52)/10≤1 := by
      have bb := boundB 52
      omega
    have outer52 : (13+((B (52 : Fin 228) : Nat)+k52)/10)/10=1 := by omega
    have a53nine : (A (53 : Fin 228) : Nat)=9 := by
      simpa only [outer52,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero] using first52
    have e53 := h (53 : Fin 228)
    change LocalEdge false true 10 (A 53) (B 53) (A 54) (B 54) at e53
    have a53ten := moving53_head _ _ _ _ (boundA 53) (boundB 53) e53
    omega
  omega

theorem right228_phase49_prefix814_actual_carry_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14) :
    exitCarry ((R 49).drop 2).reverse (tableFrame 49).highIn=0 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have capA49 : (capA 0 R ret (49 : Fin 228) : Nat)=8 := by
    change (R 49).headD 0=8
    simpa only [coeff_zero] using a49
  have capB49 : (capB 0 R ret (49 : Fin 228) : Nat)=14 := by
    change (R 49).tail.headD 0=14
    simpa only [coeff_one] using b49
  have selected := prefix_orbit_phase49_prefix814_next_second_eight
    (capA 0 R ret) (capB 0 R ret) orbit capA49 capB49
  have b50 : coeff (R 50) 1=8 := by
    change (R 50).tail.headD 0=8 at selected
    simpa only [coeff_one] using selected
  let q := exitCarry ((R 49).drop 2).reverse (tableFrame 49).highIn
  have hq : q≤1 := actual_suffix_bound R h (49 : Fin 228) 2
  have len49 : 2≤(R (49 : Nat)).length := by
    have hh : 3≤(R (49 : Nat)).length := hw (49 : Fin 228)
    omega
  have row49 := split_two (R 49) len49
  rw [a49,b49] at row49
  have edge49 := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 2 4)
    ([4,4]++R 49) ([8,8]++R 50) at edge49
  rw [row49] at edge49
  have long50 : 3<([8,8]++R (50 : Nat)).length := by
    have hh : 3≤(R (50 : Nat)).length := hw (50 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have out50 := actual_low_value (tableFrame 49) [4,4] ((R 49).drop 2)
    ([8,8]++R 50) 8 14 0 2 4 2 rfl rfl long50 edge49
  have second50 := congrArg Prod.snd out50
  change (14+(8+0)/10)%10+(14+q)%10=coeff (R 50) 1 at second50
  rw [b50] at second50
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at second50
  change q=0
  omega

end N76RightPhaseFortyNinePair814Carry

#print axioms N76RightPhaseFortyNinePair814Carry.prefix_orbit_phase49_prefix814_next_second_eight
#print axioms N76RightPhaseFortyNinePair814Carry.right228_phase49_prefix814_actual_carry_zero
