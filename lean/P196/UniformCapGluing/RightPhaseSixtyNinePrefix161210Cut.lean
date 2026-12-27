import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original phase72 pair[2,3] is impossible through the true moving75 guard
and the original76/77 collar. The original actual69 prefix[16,12,10]
maps to that pair with its same-row reverse exits retained.
The original76 value is14 and original77 value is10; no clock is reset.
Twelve exact support declarations receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyNinePrefix161210Cut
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

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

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

private theorem padded_three_bound
    (u : Nat) (V : List Nat) (hw : 3≤V.length) :
    4<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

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

private theorem moving75_second_le10_target_le2
    (b y z : Nat) (bu : b≤10)
    (h : LocalEdge false true 16 16 b y z) : y≤2 := by
  rcases h with ⟨e,k,he,hk,_hm,hs⟩
  have inner : (e+k)/10≤1 := by omega
  have middle : (b+(e+k)/10)/10≤1 := by omega
  have collar : (16+(16+(b+(e+k)/10)/10)/10)%10=7 := by
    by_cases hc : (16+(16+(b+(e+k)/10)/10)/10)%10=7
    · exact hc
    · simp [localStep,hc] at hs
  have first : 7+(16+(b+(e+k)/10)/10)%10=14 := by
    by_cases hf : 7+(16+(b+(e+k)/10)/10)%10=14
    · exact hf
    · simp [localStep,collar,hf] at hs
  have middle_one : (b+(e+k)/10)/10=1 := by omega
  have bcases : b=9 ∨ b=10 := by omega
  rcases bcases with nine|ten
  · have inner_one : (e+k)/10=1 := by omega
    have target : (0,(e+1)%10+(e+k)%10)=(y,z) := by
      apply Option.some.inj
      simpa [localStep,nine,inner_one] using hs
    have first_target := congrArg Prod.fst target
    change 0=y at first_target
    omega
  · have inner_cases : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
    rcases inner_cases with zero|one
    · have target : (1,(e+1)%10+(e+k)%10)=(y,z) := by
        apply Option.some.inj
        simpa [localStep,ten,zero] using hs
      have first_target := congrArg Prod.fst target
      change 1=y at first_target
      omega
    · have target : (2,(e+1)%10+(e+k)%10)=(y,z) := by
        apply Option.some.inj
        simpa [localStep,ten,one] using hs
      have first_target := congrArg Prod.fst target
      change 2=y at first_target
      omega

private theorem phase76_head_le2_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a76 : (A (76 : Fin 228) : Nat)≤2) : False := by
  have e76 := h (76 : Fin 228)
  change LocalEdge true false 14 (A 76) (B 76) (A 77) (B 77) at e76
  obtain ⟨k76,hk76,first76,_second76⟩ := high_arithmetic 14 _ _ _ _ e76
  have b76bound : (B (76 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 76).isLt
  have q76bound : ((B 76 : Nat)+k76)/10≤1 := by omega
  have outer76 : ((A 76 : Nat)+((B 76 : Nat)+k76)/10)/10=0 := by omega
  have digit76 : ((A (76 : Fin 228) : Nat)+1)%10=(A 76 : Nat)+1 :=
    Nat.mod_eq_of_lt (by omega)
  simp only [outer76,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first76
  rw [digit76] at first76
  have a77bound : (A (77 : Fin 228) : Nat)≤7 := by omega
  have e77 := h (77 : Fin 228)
  change LocalEdge false false 10 (A 77) (B 77) (A 78) (B 78) at e77
  obtain ⟨k77,hk77,_first77,_second77,collar77⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e77
  have b77bound : (B (77 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 77).isLt
  have q77bound : ((B 77 : Nat)+k77)/10≤1 := by omega
  have outer77 : ((A 77 : Nat)+((B 77 : Nat)+k77)/10)/10=0 := by omega
  simp only [outer77,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at collar77 <;> omega

/-- The original72 pair[2,3] cannot pass the original75--77 guards. -/
theorem prefix_orbit_phase72_prefix23_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a72 : (A (72 : Fin 228) : Nat)=2)
    (b72 : (B (72 : Fin 228) : Nat)=3) : False := by
  have e72 := h (72 : Fin 228)
  change LocalEdge true false 2 (A 72) (B 72) (A 73) (B 73) at e72
  obtain ⟨k72,hk72,first72,second72⟩ := high_arithmetic 2 _ _ _ _ e72
  have q72zero : (3+k72)/10=0 := by omega
  have a73 : (A (73 : Fin 228) : Nat)=4 := by
    simpa only [a72,b72,q72zero,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first72
  have b73 : (B (73 : Fin 228) : Nat)=5 := by
    simpa only [a72,b72,q72zero,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using second72
  have e73 := h (73 : Fin 228)
  change LocalEdge false false 4 (A 73) (B 73) (A 74) (B 74) at e73
  obtain ⟨k73,hk73,first73,second73,_collar73⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e73
  have q73zero : (5+k73)/10=0 := by omega
  have rem73 : (5+k73)%10=5+k73 := Nat.mod_eq_of_lt (by omega)
  have a74 : (A (74 : Fin 228) : Nat)=8 := by
    simpa only [a73,b73,q73zero,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first73
  have b74 : (B (74 : Fin 228) : Nat)=10+k73 := by
    simp only [a73,b73,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,rem73]
      at second73
    omega
  have e74 := h (74 : Fin 228)
  change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
  obtain ⟨k74,hk74,first74,second74⟩ := high_arithmetic 8 _ _ _ _ e74
  have q74one : ((B 74 : Nat)+k74)/10=1 := by omega
  have rem74 : (B (74 : Fin 228) : Nat)%10=k73 := by omega
  have a75 : (A (75 : Fin 228) : Nat)=16 := by
    simpa only [a74,q74one,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first74
  have b75bound : (B (75 : Fin 228) : Nat)≤10 := by
    simp only [a74,q74one,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero,rem74] at second74
    omega
  have e75 := h (75 : Fin 228)
  change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
  rw [a75] at e75
  have a76 : (A (76 : Fin 228) : Nat)≤2 :=
    moving75_second_le10_target_le2 _ _ _ b75bound e75
  exact phase76_head_le2_impossible A B h a76

/-- Actual69 third10 retains its own69--71 suffix exits and forces the
excluded original72 pair. No fixed width or independent free port is used. -/
theorem right228_phase69_prefix161210_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a69 : coeff (R 69) 0=16) (b69 : coeff (R 69) 1=12)
    (c69 : coeff (R 69) 2=10) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have k69b : K 69≤1 := actual_suffix_bound R h (69 : Fin 228) 3
  have k70b : K 70≤1 := actual_suffix_bound R h (70 : Fin 228) 3
  have k71b : K 71≤1 := actual_suffix_bound R h (71 : Fin 228) 3
  have row69 := split_three (R 69) (hw (69 : Fin 228))
  rw [a69,b69,c69] at row69
  change R 69=16::12::10::S 69 at row69
  have edge69 := h 69 (by decide)
  change Accept (rightFrame (tableFrame 69) 1 7 14)
    ([16,16]++R 69) ([14,14]++R 70) at edge69
  rw [row69] at edge69
  have q69one : (10+K 69)/10=1 := by omega
  have rem69 : (10+K 69)%10=K 69 := by omega
  have target70 : 4<([14,14]++R (70 : Nat)).length :=
    padded_three_bound 14 (R 70) (hw (70 : Fin 228))
  have pair70 := actual_low_value (tableFrame 69) [16,16]
    (10::S 69) ([14,14]++R 70) 16 12 1 7 14 2 rfl rfl
    (by omega) edge69
  rw [reverse_exit] at pair70
  change lowJointValue 16 12 1 ((10+K 69)/10)=
    (coeff (R 70) 0,coeff (R 70) 1) at pair70
  have a70 : coeff (R 70) 0=14 := by
    simpa only [lowJointValue,q69one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair70).symm
  have b70 : coeff (R 70) 1=6 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q69one,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd pair70).symm
  have last70 := actual_low_value (tableFrame 69) [16,16,16]
    (S 69) ([14,14]++R 70) 12 10 1 7 14 3 rfl rfl
    target70 edge69
  change lowJointValue 12 10 1 (K 69)=(coeff (R 70) 1,C 70) at last70
  have c70 : C 70=1+K 69 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,rem69] using (congrArg Prod.snd last70).symm
  clear row69 edge69 pair70 last70

  have row70 := split_three (R 70) (hw (70 : Fin 228))
  rw [a70,b70] at row70
  change R 70=14::6::C 70::S 70 at row70
  have edge70 := h 70 (by decide)
  change Accept (rightFrame (tableFrame 70) 1 5 10)
    ([14,14]++R 70) ([10,10]++R 71) at edge70
  rw [row70] at edge70
  let Q70 := (C 70+K 70)/10
  have q70zero : Q70=0 := by
    dsimp only [Q70]
    omega
  have rem70 : C 70%10=C 70 := Nat.mod_eq_of_lt (by omega)
  have out71 := high_three (tableFrame 70) 14 14 6 (C 70) 1 5 10
    (S 70) (R 71) rfl rfl (hw (71 : Fin 228)) edge70
  change highPairValue 14 14 1 ((6+Q70)/10)=coeff (R 71) 0 ∧
    highPairValue 14 6 1 Q70=coeff (R 71) 1 ∧
    highPairValue 6 (C 70) 1 (K 70)=C 71 at out71
  have a71 : coeff (R 71) 0=10 := by
    simpa only [highPairValue,q70zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out71.1.symm
  have b71 : coeff (R 71) 1=11 := by
    simpa only [highPairValue,q70zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out71.2.1.symm
  have third71 := out71.2.2
  change C 70%10+(6+Q70)%10=C 71 at third71
  simp only [q70zero,rem70,Nat.reduceAdd,Nat.reduceMod] at third71
  have c71 : C 71=7+K 69 := by omega
  clear row70 edge70 out71

  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71,b71] at row71
  change R 71=10::11::C 71::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have q71zero : (C 71+K 71)/10=0 := by omega
  have target72 : 4<([2,2]++R (72 : Nat)).length :=
    padded_three_bound 2 (R 72) (hw (72 : Fin 228))
  have pair72 := actual_low_value (tableFrame 71) [10,10]
    (C 71::S 71) ([2,2]++R 72) 10 11 1 1 2 2 rfl rfl
    (by omega) edge71
  rw [reverse_exit] at pair72
  change lowJointValue 10 11 1 ((C 71+K 71)/10)=
    (coeff (R 72) 0,coeff (R 72) 1) at pair72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [lowJointValue,q71zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair72).symm
  have b72 : coeff (R 72) 1=3 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q71zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd pair72).symm

  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have ca72 : (capA 0 R ret (72 : Fin 228) : Nat)=2 := by
    change (R 72).headD 0=2
    simpa only [coeff_zero] using a72
  have cb72 : (capB 0 R ret (72 : Fin 228) : Nat)=3 := by
    change (R 72).tail.headD 0=3
    simpa only [coeff_one] using b72
  exact prefix_orbit_phase72_prefix23_impossible
    (capA 0 R ret) (capB 0 R ret) orbit ca72 cb72


end N76RightPhaseSixtyNinePrefix161210Cut

#print axioms N76RightPhaseSixtyNinePrefix161210Cut.prefix_orbit_phase72_prefix23_impossible
#print axioms N76RightPhaseSixtyNinePrefix161210Cut.right228_phase69_prefix161210_impossible
