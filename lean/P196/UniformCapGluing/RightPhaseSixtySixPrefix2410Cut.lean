import P196.UniformCapGluing.RightPhaseSixtyPrefix20ThirdCut
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual66 [2,4,10] reaches actual69 [11,4+K67].
The true high70 and stationary low71 collars exclude the resulting head70=3.
Original moving68 uses target-left offset one and its actual high inlet.
No fixed width or independent exterior carry is assumed.
The existing phase71 small-head argument and routine supports receive zero
repeated mathematical credit.
-/
namespace N76RightPhaseSixtySixPrefix2410Cut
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

theorem prefix_orbit_phase70_head_three_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a70 : (A (70 : Fin 228) : Nat)=3) : False := by
  have e70 := h (70 : Fin 228)
  change LocalEdge true false 14 (A 70) (B 70) (A 71) (B 71) at e70
  obtain ⟨k70,hk70,first70,_second70⟩ :=
    high_arithmetic 14 _ _ _ _ e70
  have b70bound : (B (70 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 70).isLt
  have middle70 : ((B 70 : Nat)+k70)/10≤1 := by omega
  have outer70 : ((A 70 : Nat)+((B 70 : Nat)+k70)/10)/10=0 := by
    rw [a70]
    omega
  rw [outer70] at first70
  have a71 : (A (71 : Fin 228) : Nat)=8 := by
    simpa only [a70,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first70
  exact phase71_small_head_impossible A B h (by omega)

theorem right228_phase66_prefix2410_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=4)
    (c66 : coeff (R 66) 2=10) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame t).highIn
  have k66b : K 66≤1 := actual_suffix_bound R h (66 : Fin 228) 3
  have k67b : K 67≤1 := actual_suffix_bound R h (67 : Fin 228) 3
  have k68b : K 68≤1 := actual_suffix_bound R h (68 : Fin 228) 3

  have row66 := split_three (R 66) (hw (66 : Fin 228))
  rw [a66,b66,c66] at row66
  change R 66=2::4::10::S 66 at row66
  have edge66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66
  rw [row66] at edge66
  have out67 := high_three (tableFrame 66) 2 2 4 10 0 2 4
    (S 66) (R 67) rfl rfl (hw (67 : Fin 228)) edge66
  change highPairValue 2 2 0 ((4+(10+K 66)/10)/10)=coeff (R 67) 0 ∧
    highPairValue 2 4 0 ((10+K 66)/10)=coeff (R 67) 1 ∧
    highPairValue 4 10 0 (K 66)=C 67 at out67
  have q66 : (10+K 66)/10=1 := by omega
  have a67 : coeff (R 67) 0=4 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.1.symm
  have b67 : coeff (R 67) 1=6 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out67.2.1.symm
  have c67 : coeff (R 67) 2=5 := by
    simpa only [highPairValue,q66,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using out67.2.2.symm
  clear edge66 row66 out67

  have row67 := split_three (R 67) (hw (67 : Fin 228))
  rw [a67,b67,c67] at row67
  change R 67=4::6::5::S 67 at row67
  have edge67 := h 67 (by decide)
  change Accept (rightFrame (tableFrame 67) 0 4 8)
    ([4,4]++R 67) ([8,8]++R 68) at edge67
  rw [row67] at edge67
  have out68 := low_three (tableFrame 67) 4 4 6 5 0 4 8
    (S 67) (R 68) rfl rfl (hw (68 : Fin 228)) edge67
  change lowJointValue 4 6 0 ((5+K 67)/10)=
      (coeff (R 68) 0,coeff (R 68) 1) ∧
    lowJointValue 6 5 0 (K 67)=(coeff (R 68) 1,C 68) at out68
  have q67 : (5+K 67)/10=0 := by omega
  have a68 : coeff (R 68) 0=8 := by
    simpa only [lowJointValue,q67,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out68.1).symm
  have b68 : coeff (R 68) 1=12 := by
    simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q67,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.snd out68.1).symm
  have third68 := congrArg Prod.snd out68.2
  change 5+(5+K 67)%10=C 68 at third68
  have rem67 : (5+K 67)%10=5+K 67 := Nat.mod_eq_of_lt (by omega)
  rw [rem67] at third68
  have c68eq : C 68=10+K 67 := by omega
  clear edge67 row67 out68 third68

  have row68 := split_three (R 68) (hw (68 : Fin 228))
  rw [a68,b68] at row68
  change R 68=8::12::C 68::S 68 at row68
  have edge68 := h 68 (by decide)
  change Accept (rightFrame (tableFrame 68) 0 8 16)
    ([8,8]++R 68) ([16,16]++R 69) at edge68
  rw [row68] at edge68
  have target69 : 4<([16,16]++R (69 : Nat)).length :=
    padded_three_bound 16 (R 69) (hw (69 : Fin 228))
  have first69 := actual_high_value (tableFrame 68) [8,8] (C 68::S 68)
    ([16,16]++R 69) 8 12 0 8 16 2 rfl rfl (by omega) edge68
  rw [reverse_exit] at first69
  change highPairValue 8 12 0 ((C 68+K 68)/10)=coeff (R 69) 0 at first69
  have q68 : (C 68+K 68)/10=1 := by omega
  have a69 : coeff (R 69) 0=11 := by
    simpa only [highPairValue,q68,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first69.symm
  have second69 := actual_high_value (tableFrame 68) [8,8,8] (S 68)
    ([16,16]++R 69) 12 (C 68) 0 8 16 3 rfl rfl (by omega) edge68
  change highPairValue 12 (C 68) 0 (K 68)=coeff (R 69) 1 at second69
  unfold highPairValue at second69
  simp only [Nat.reduceAdd,Nat.reduceDiv,q68,Nat.reduceMod] at second69
  have rem68 : (C 68+1)%10=1+K 67 := by omega
  rw [rem68] at second69
  have b69eq : coeff (R 69) 1=4+K 67 := by omega
  have b69bound : coeff (R 69) 1≤5 := by omega
  clear edge68 row68 first69 second69

  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have ca69 : (capA 0 R ret (69 : Fin 228) : Nat)=11 := by
    change (R 69).headD 0=11
    simpa only [coeff_zero] using a69
  have cb69 : (capB 0 R ret (69 : Fin 228) : Nat)≤5 := by
    change (R 69).tail.headD 0≤5
    simpa only [coeff_one] using b69bound
  have e69 := orbit (69 : Fin 228)
  change LocalEdge false false 16
    (capA 0 R ret 69) (capB 0 R ret 69)
    (capA 0 R ret 70) (capB 0 R ret 70) at e69
  obtain ⟨k69,hk69,first70,_second70,_collar69⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e69
  have q69 : ((capB 0 R ret 69 : Nat)+k69)/10=0 := by omega
  rw [q69] at first70
  have ca70 : (capA 0 R ret (70 : Fin 228) : Nat)=3 := by
    simpa only [ca69,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first70
  exact prefix_orbit_phase70_head_three_impossible
    (capA 0 R ret) (capB 0 R ret) orbit ca70

end N76RightPhaseSixtySixPrefix2410Cut

#print axioms N76RightPhaseSixtySixPrefix2410Cut.prefix_orbit_phase70_head_three_impossible
#print axioms N76RightPhaseSixtySixPrefix2410Cut.right228_phase66_prefix2410_impossible
