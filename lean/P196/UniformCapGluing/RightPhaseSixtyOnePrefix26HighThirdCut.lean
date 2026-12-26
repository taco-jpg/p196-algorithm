import P196.UniformCapGluing.RightPhaseSixtyPrefix20ThirdCut
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original phase66 pairs [2,9] and [2,10] violate the moving68 or stationary71
collar. Actual original61 prefixes [2,6,13] and [2,6,18] force those pairs.
The original moving60 prefix [2,0,6] therefore excludes fourth values7 and16.
Every physical projection retains the original inlet and same-row suffix exit.
Independent width lower bounds do not prescribe a finite cap width.
Routine copied supports and the reused moving68 guard receive zero repeated credit.
-/
namespace N76RightPhaseSixtyOnePrefix26HighThirdCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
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

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem phase68_head_nine_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a68 : (A (68 : Fin 228) : Nat)=9) : False := by
  have e68 := h (68 : Fin 228)
  change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
  rcases e68 with ⟨e,k,he,hk,_hm,hs⟩
  have b68bound : (B (68 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 68).isLt
  have inner : (e+k)/10≤1 := by omega
  have q68 : ((B 68 : Nat)+(e+k)/10)/10=0 ∨
      ((B 68 : Nat)+(e+k)/10)/10=1 := by omega
  rcases q68 with q|q <;> simp [localStep,a68,q] at hs

private theorem phase71_small_head_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a71 : (A (71 : Fin 228) : Nat)≤8) : False := by
  have e71 := h (71 : Fin 228)
  change LocalEdge false false 10 (A 71) (B 71) (A 72) (B 72) at e71
  obtain ⟨k71,hk71,_first71,_second71,collar71⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e71
  have b71bound : (B (71 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 71).isLt
  have middle71 : ((B 71 : Nat)+k71)/10≤1 := by omega
  have outer71 : ((A 71 : Nat)+((B 71 : Nat)+k71)/10)/10=0 := by omega
  simp only [outer71,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at collar71
  omega

private theorem phase66_second_nine_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a66 : (A (66 : Fin 228) : Nat)=2)
    (b66 : (B (66 : Fin 228) : Nat)=9) : False := by
  have e66 := h (66 : Fin 228)
  change LocalEdge true false 2 (A 66) (B 66) (A 67) (B 67) at e66
  obtain ⟨k66,hk66,first66,second66⟩ := high_arithmetic 2 _ _ _ _ e66
  have casesK : k66=0 ∨ k66=1 := by omega
  have a67 : (A (67 : Fin 228) : Nat)=4 := by
    rcases casesK with k|k <;>
      simpa only [a66,b66,k,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using first66
  have b67 : (B (67 : Fin 228) : Nat)=11 ∨ (B 67 : Nat)=12 := by
    rcases casesK with k|k <;>
      simp only [a66,b66,k,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at second66 <;>
      omega
  clear e66 first66 second66
  have e67 := h (67 : Fin 228)
  change LocalEdge false false 4 (A 67) (B 67) (A 68) (B 68) at e67
  obtain ⟨k67,hk67,first67,_second67,_collar67⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e67
  have q67 : ((B 67 : Nat)+k67)/10=1 := by omega
  have a68 : (A (68 : Fin 228) : Nat)=9 := by
    simpa only [a67,q67,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first67
  exact phase68_head_nine_impossible A B h a68

private theorem phase66_second_ten_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a66 : (A (66 : Fin 228) : Nat)=2)
    (b66 : (B (66 : Fin 228) : Nat)=10) : False := by
  have e66 := h (66 : Fin 228)
  change LocalEdge true false 2 (A 66) (B 66) (A 67) (B 67) at e66
  obtain ⟨k66,hk66,first66,second66⟩ := high_arithmetic 2 _ _ _ _ e66
  have q66 : (10+k66)/10=1 := by omega
  have a67 : (A (67 : Fin 228) : Nat)=4 := by
    simpa only [a66,b66,q66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first66
  have b67 : (B (67 : Fin 228) : Nat)=3 := by
    simpa only [a66,b66,q66,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using second66
  clear e66 first66 second66
  have e67 := h (67 : Fin 228)
  change LocalEdge false false 4 (A 67) (B 67) (A 68) (B 68) at e67
  obtain ⟨k67,hk67,first67,second67,_collar67⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e67
  have q67 : (3+k67)/10=0 := by omega
  have a68 : (A (68 : Fin 228) : Nat)=8 := by
    simpa only [a67,b67,q67,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first67
  have b68 : (B (68 : Fin 228) : Nat)=6 ∨ (B 68 : Nat)=7 := by
    have casesK : k67=0 ∨ k67=1 := by omega
    rcases casesK with k|k <;>
      simp only [a67,b67,k,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second67 <;>
      omega
  clear e67 first67 second67 _collar67
  have e68 := h (68 : Fin 228)
  change LocalEdge true true 8 (A 68) (B 68) (A 69) (B 69) at e68
  rcases e68 with ⟨e,k,he,hk,_hm,hs⟩
  have a69 : (A (69 : Fin 228) : Nat)=14 ∨ (A 69 : Nat)=15 := by
    have middle : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
    rcases b68 with b|b <;> rcases middle with q|q <;>
      simp [localStep,a68,b,q] at hs <;> omega
  clear hs
  have e69 := h (69 : Fin 228)
  change LocalEdge false false 16 (A 69) (B 69) (A 70) (B 70) at e69
  obtain ⟨k69,hk69,first69,_second69,_collar69⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e69
  have b69bound : (B (69 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 69).isLt
  have q69 : ((B 69 : Nat)+k69)/10=0 ∨ ((B 69 : Nat)+k69)/10=1 := by omega
  have a70 : 9≤(A (70 : Fin 228) : Nat) ∧ (A 70 : Nat)≤12 := by
    rcases a69 with a|a <;> rcases q69 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first69 <;>
      omega
  clear e69 first69 _second69 _collar69
  have e70 := h (70 : Fin 228)
  change LocalEdge true false 14 (A 70) (B 70) (A 71) (B 71) at e70
  obtain ⟨k70,hk70,first70,_second70⟩ := high_arithmetic 14 _ _ _ _ e70
  have b70bound : (B (70 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 70).isLt
  have q70 : ((B 70 : Nat)+k70)/10=0 ∨ ((B 70 : Nat)+k70)/10=1 := by omega
  have a71 : (A (71 : Fin 228) : Nat)≤8 := by
    have choices : (A (70 : Fin 228) : Nat)=9 ∨ (A 70 : Nat)=10 ∨
        (A 70 : Nat)=11 ∨ (A 70 : Nat)=12 := by omega
    rcases choices with a|a|a|a <;> rcases q70 with q|q <;>
      simp only [a,q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first70 <;>
      omega
  exact phase71_small_head_impossible A B h a71

/-- The original phase66 pairs [2,9] and [2,10] violate the original later collars. -/
theorem prefix_orbit_phase66_prefix29_210_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a66 : (A (66 : Fin 228) : Nat)=2)
    (b66 : (B (66 : Fin 228) : Nat)=9 ∨ (B 66 : Nat)=10) : False := by
  rcases b66 with b|b
  · exact phase66_second_nine_impossible A B h a66 b
  · exact phase66_second_ten_impossible A B h a66 b

private theorem third62_options
    (c61 c62 k61 : Nat) (hk61 : k61≤1)
    (choices : c61=13 ∨ c61=18)
    (step : c61%10+(c61+k61)%10=c62) :
    c62=6 ∨ c62=7 ∨ c62=16 ∨ c62=17 := by
  have casesK : k61=0 ∨ k61=1 := by omega
  rcases choices with rfl|rfl <;> rcases casesK with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at step <;> omega

private theorem third63_bounds
    (c62 c63 k62 : Nat) (hk62 : k62≤1)
    (choices : c62=6 ∨ c62=7 ∨ c62=16 ∨ c62=17)
    (step : highPairValue 13 c62 0 k62=c63) :
    10≤c63 ∧ c63≤12 := by
  have casesK : k62=0 ∨ k62=1 := by omega
  rcases choices with rfl|rfl|rfl|rfl <;> rcases casesK with rfl|rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at step <;>
    omega

private theorem third64_bound
    (c63 c64 k63 : Nat) (hk63 : k63≤1)
    (bounds : 10≤c63 ∧ c63≤12)
    (step : c63%10+(c63+k63)%10=c64) :
    c64≤5 := by
  have choices : c63=10 ∨ c63=11 ∨ c63=12 := by omega
  have casesK : k63=0 ∨ k63=1 := by omega
  rcases choices with rfl|rfl|rfl <;> rcases casesK with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at step <;> omega

private theorem third65_bounds
    (c64 c65 k64 : Nat) (hk64 : k64≤1)
    (bound : c64≤5)
    (step : highPairValue 18 c64 0 k64=c65) :
    9≤c65 ∧ c65≤14 := by
  have q64 : (c64+k64)/10=0 := by omega
  have value : (c64+1)%10+8=c65 := by
    simpa only [highPairValue,q64,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using step
  have mod64 : (c64+1)%10=c64+1 := Nat.mod_eq_of_lt (by omega)
  rw [mod64] at value
  omega

/-- Actual original61 third values13 and18 force the forbidden original66 pairs. -/
theorem right228_phase61_prefix26_third_thirteen_eighteen_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a61 : coeff (R 61) 0=2) (b61 : coeff (R 61) 1=6)
    (c61 : coeff (R 61) 2=13 ∨ coeff (R 61) 2=18) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change C 61=13 ∨ C 61=18 at c61
  have k61b : K 61≤1 := actual_suffix_bound R h (61 : Fin 228) 3
  have k62b : K 62≤1 := actual_suffix_bound R h (62 : Fin 228) 3
  have k63b : K 63≤1 := actual_suffix_bound R h (63 : Fin 228) 3
  have k64b : K 64≤1 := actual_suffix_bound R h (64 : Fin 228) 3
  have k65b : K 65≤1 := actual_suffix_bound R h (65 : Fin 228) 3
  have q61 : (C 61+K 61)/10=1 := by omega
  have target62 : 4<([8,8]++R (62 : Nat)).length :=
    padded_three_bound 8 (R 62) (hw (62 : Fin 228))
  have target63 : 4<([16,16]++R (63 : Nat)).length :=
    padded_three_bound 16 (R 63) (hw (63 : Fin 228))
  have target64 : 4<([14,14]++R (64 : Nat)).length :=
    padded_three_bound 14 (R 64) (hw (64 : Fin 228))
  have target65 : 4<([10,10]++R (65 : Nat)).length :=
    padded_three_bound 10 (R 65) (hw (65 : Fin 228))
  have target66 : 4<([2,2]++R (66 : Nat)).length :=
    padded_three_bound 2 (R 66) (hw (66 : Fin 228))

  have row61 := split_three (R 61) (hw 61)
  rw [a61,b61] at row61
  change R 61=2::6::C 61::S 61 at row61
  have edge61 := h 61 (by decide)
  change Accept (rightFrame (tableFrame 61) 0 4 8)
    ([4,4]++R 61) ([8,8]++R 62) at edge61
  rw [row61] at edge61
  have pair62 := actual_low_value (tableFrame 61) [4,4] (C 61::S 61)
    ([8,8]++R 62) 2 6 0 4 8 2 rfl rfl (by omega) edge61
  rw [reverse_exit] at pair62
  change lowJointValue 2 6 0 ((C 61+K 61)/10)=
    (coeff (R 62) 0,coeff (R 62) 1) at pair62
  have a62 : coeff (R 62) 0=4 := by
    simpa only [q61,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair62).symm
  have b62 : coeff (R 62) 1=13 := by
    simpa only [q61,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd pair62).symm
  have third62 := congrArg Prod.snd (actual_low_value (tableFrame 61)
    [4,4,2] (S 61) ([8,8]++R 62) 6 (C 61) 0 4 8 3 rfl rfl
    target62 edge61)
  change C 61%10+(C 61+K 61)%10=C 62 at third62
  have choices62 : C 62=6 ∨ C 62=7 ∨ C 62=16 ∨ C 62=17 :=
    third62_options (C 61) (C 62) (K 61) k61b c61 third62
  clear edge61 pair62 third62 row61

  have middle62 : (C 62+K 62)/10≤1 := by omega
  have outer62 : (13+(C 62+K 62)/10)/10=1 := by omega
  have row62 := split_three (R 62) (hw 62)
  rw [a62,b62] at row62
  change R 62=4::13::C 62::S 62 at row62
  have edge62 := h 62 (by decide)
  change Accept (rightFrame (tableFrame 62) 0 8 16)
    ([8,8]++R 62) ([16,16]++R 63) at edge62
  rw [row62] at edge62
  have first63 := actual_high_value (tableFrame 62) [8] (13::C 62::S 62)
    ([16,16]++R 63) 8 4 0 8 16 2 rfl rfl (by omega) edge62
  rw [reverse_exit,reverse_exit] at first63
  change highPairValue 8 4 0 ((13+(C 62+K 62)/10)/10)=
    coeff (R 63) 0 at first63
  have a63 : coeff (R 63) 0=12 := by
    simpa only [outer62,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first63.symm
  have second63 := actual_high_value (tableFrame 62) [8,8] (C 62::S 62)
    ([16,16]++R 63) 4 13 0 8 16 3 rfl rfl (by omega) edge62
  rw [reverse_exit] at second63
  change highPairValue 4 13 0 ((C 62+K 62)/10)=coeff (R 63) 1 at second63
  have b63 : coeff (R 63) 1=8 := by
    simpa only [highPairValue,outer62,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second63.symm
  have third63 := actual_high_value (tableFrame 62) [8,8,4] (S 62)
    ([16,16]++R 63) 13 (C 62) 0 8 16 4 rfl rfl target63 edge62
  change highPairValue 13 (C 62) 0 (K 62)=C 63 at third63
  have bounds63 : 10≤C 63 ∧ C 63≤12 :=
    third63_bounds (C 62) (C 63) (K 62) k62b choices62 third63
  clear edge62 first63 second63 third63 row62

  have q63 : (C 63+K 63)/10=1 := by omega
  have row63 := split_three (R 63) (hw 63)
  rw [a63,b63] at row63
  change R 63=12::8::C 63::S 63 at row63
  have edge63 := h 63 (by decide)
  change Accept (rightFrame (tableFrame 63) 1 7 14)
    ([16,16]++R 63) ([14,14]++R 64) at edge63
  rw [row63] at edge63
  have pair64 := actual_low_value (tableFrame 63) [16,16] (C 63::S 63)
    ([14,14]++R 64) 12 8 1 7 14 2 rfl rfl (by omega) edge63
  rw [reverse_exit] at pair64
  change lowJointValue 12 8 1 ((C 63+K 63)/10)=
    (coeff (R 64) 0,coeff (R 64) 1) at pair64
  have a64 : coeff (R 64) 0=5 := by
    simpa only [q63,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair64).symm
  have b64 : coeff (R 64) 1=18 := by
    simpa only [q63,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd pair64).symm
  have third64 := congrArg Prod.snd (actual_low_value (tableFrame 63)
    [16,16,12] (S 63) ([14,14]++R 64) 8 (C 63) 1 7 14 3 rfl rfl
    target64 edge63)
  change C 63%10+(C 63+K 63)%10=C 64 at third64
  have bound64 : C 64≤5 :=
    third64_bound (C 63) (C 64) (K 63) k63b bounds63 third64
  clear edge63 pair64 third64 row63

  have q64 : (C 64+K 64)/10=0 := by omega
  have row64 := split_three (R 64) (hw 64)
  rw [a64,b64] at row64
  change R 64=5::18::C 64::S 64 at row64
  have edge64 := h 64 (by decide)
  change Accept (rightFrame (tableFrame 64) 1 5 10)
    ([14,14]++R 64) ([10,10]++R 65) at edge64
  rw [row64] at edge64
  have first65 := actual_high_value (tableFrame 64) [14] (18::C 64::S 64)
    ([10,10]++R 65) 14 5 1 5 10 2 rfl rfl (by omega) edge64
  rw [reverse_exit,reverse_exit] at first65
  change highPairValue 14 5 1 ((18+(C 64+K 64)/10)/10)=
    coeff (R 65) 0 at first65
  have a65 : coeff (R 65) 0=10 := by
    simpa only [q64,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first65.symm
  have second65 := actual_high_value (tableFrame 64) [14,14] (C 64::S 64)
    ([10,10]++R 65) 5 18 1 5 10 3 rfl rfl (by omega) edge64
  rw [reverse_exit] at second65
  change highPairValue 5 18 1 ((C 64+K 64)/10)=coeff (R 65) 1 at second65
  have b65 : coeff (R 65) 1=14 := by
    simpa only [q64,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second65.symm
  have third65 := actual_high_value (tableFrame 64) [14,14,5] (S 64)
    ([10,10]++R 65) 18 (C 64) 1 5 10 4 rfl rfl target65 edge64
  change highPairValue 18 (C 64) 0 (K 64)=C 65 at third65
  have bounds65 : 9≤C 65 ∧ C 65≤14 :=
    third65_bounds (C 64) (C 65) (K 64) k64b bound64 third65
  clear edge64 first65 second65 third65 row64

  have q65 : (C 65+K 65)/10=0 ∨ (C 65+K 65)/10=1 := by omega
  have row65 := split_three (R 65) (hw 65)
  rw [a65,b65] at row65
  change R 65=10::14::C 65::S 65 at row65
  have edge65 := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65
  rw [row65] at edge65
  have pair66 := actual_low_value (tableFrame 65) [10,10] (C 65::S 65)
    ([2,2]++R 66) 10 14 1 1 2 2 rfl rfl (by omega) edge65
  rw [reverse_exit] at pair66
  change lowJointValue 10 14 1 ((C 65+K 65)/10)=
    (coeff (R 66) 0,coeff (R 66) 1) at pair66
  have a66 : coeff (R 66) 0=2 := by
    rcases q65 with q|q <;>
      simpa only [q,lowJointValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.fst pair66).symm
  have b66 : coeff (R 66) 1=9 ∨ coeff (R 66) 1=10 := by
    have second := (congrArg Prod.snd pair66).symm
    rcases q65 with q|q <;>
      simp only [q,lowJointValue,N76RightLowPairProjection.lowPairValue,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at second <;> omega
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have firstCap66 : (capA 0 R ret (66 : Fin 228) : Nat)=2 := by
    change (R 66).headD 0=2
    simpa only [coeff_zero] using a66
  have secondCap66 : (capB 0 R ret (66 : Fin 228) : Nat)=9 ∨
      (capB 0 R ret (66 : Fin 228) : Nat)=10 := by
    change (R 66).tail.headD 0=9 ∨ (R 66).tail.headD 0=10
    simpa only [coeff_one] using b66
  exact prefix_orbit_phase66_prefix29_210_impossible
    (capA 0 R ret) (capB 0 R ret) orbit firstCap66 secondCap66

/-- The original moving60 row [2,0,6] excludes fourth values7 and16. -/
theorem right228_phase60_prefix206_fourth_seven_sixteen_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a60 : coeff (R 60) 0=2) (b60 : coeff (R 60) 1=0)
    (c60 : coeff (R 60) 2=6)
    (d60 : coeff (R 60) 3=7 ∨ coeff (R 60) 3=16) : False := by
  let D : Nat := coeff (R 60) 3
  let T : List Nat := (R 60).drop 4
  let E : Nat := exitCarry T.reverse (tableFrame 60).highIn
  let C61 : Nat := coeff (R 61) 2
  change D=7 ∨ D=16 at d60
  have he : E≤1 := actual_suffix_bound R h (60 : Fin 228) 4
  have row60 := split_four (R 60) (hw (60 : Fin 228))
  rw [a60,b60,c60] at row60
  change R 60=2::0::6::D::T at row60
  have hd : D≤18 := (h 60 (by decide)).1 D (by rw [row60]; simp)
  have middle : (D+E)/10≤1 := by omega
  have outer : (6+(D+E)/10)/10=0 := by omega
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have target61 : 4<([4,4]++R (61 : Nat)).length := by
    have width : 4≤(R (61 : Nat)).length := hw (61 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  have first61 := actual_high_value (tableFrame 60) [2,2] (6::D::T)
    ([4,4]++R 61) 2 0 0 2 4 2 rfl rfl (by omega) edge60
  rw [reverse_exit,reverse_exit] at first61
  change highPairValue 2 0 0 ((6+(D+E)/10)/10)=coeff (R 61) 0 at first61
  have a61 : coeff (R 61) 0=2 := by
    simpa only [outer,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first61.symm
  have second61 := actual_high_value (tableFrame 60) [2,2,2] (D::T)
    ([4,4]++R 61) 0 6 0 2 4 3 rfl rfl (by omega) edge60
  rw [reverse_exit] at second61
  change highPairValue 0 6 0 ((D+E)/10)=coeff (R 61) 1 at second61
  have b61 : coeff (R 61) 1=6 := by
    simpa only [highPairValue,outer,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second61.symm
  have third61 := actual_high_value (tableFrame 60) [2,2,2,0] T
    ([4,4]++R 61) 6 D 0 2 4 4 rfl rfl target61 edge60
  change highPairValue 6 D 0 E=C61 at third61
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have thirdCases : C61=13 := by
    rcases d60 with seven|sixteen
    · have q7 : (7+E)/10=0 := by omega
      simpa only [highPairValue,seven,q7,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] using third61.symm
    · have q16 : (16+E)/10=1 := by omega
      simpa only [highPairValue,sixteen,q16,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] using third61.symm
  exact right228_phase61_prefix26_third_thirteen_eighteen_impossible
    R h hw3 a61 b61 (Or.inl thirdCases)

end N76RightPhaseSixtyOnePrefix26HighThirdCut

#print axioms N76RightPhaseSixtyOnePrefix26HighThirdCut.prefix_orbit_phase66_prefix29_210_impossible
#print axioms N76RightPhaseSixtyOnePrefix26HighThirdCut.right228_phase61_prefix26_third_thirteen_eighteen_impossible
#print axioms N76RightPhaseSixtyOnePrefix26HighThirdCut.right228_phase60_prefix206_fourth_seven_sixteen_impossible
