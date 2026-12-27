import P196.UniformCapGluing.RightPhaseSeventySixHeadEightToTwelveCut
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual69[16,16,c] excludes c in {0,1,4,5,9,10,14,15}.
The original69--71 equations reach original72 head1 or pair[2,1].
The first route fails the original75 moving collar; the second uses
previously reviewed local support. Original carries and widths>=3 remain explicit.
Twelve exact routine support copies receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyNinePrefix1616ThirdEightValuesCut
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

private theorem phase72_head1_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a72 : (A (72 : Fin 228) : Nat)=1) : False := by
  have e72 := h (72 : Fin 228)
  change LocalEdge true false 2 (A 72) (B 72) (A 73) (B 73) at e72
  obtain ⟨k72,hk72,first72,_second72⟩ := high_arithmetic 2 _ _ _ _ e72
  have b72b : (B (72 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 72).isLt
  have q72b : ((B 72 : Nat)+k72)/10≤1 := by omega
  have outer72 : (1+((B 72 : Nat)+k72)/10)/10=0 := by omega
  have a73 : (A (73 : Fin 228) : Nat)=3 := by
    simpa only [a72,outer72,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using first72
  clear e72 first72 _second72
  have e73 := h (73 : Fin 228)
  change LocalEdge false false 4 (A 73) (B 73) (A 74) (B 74) at e73
  obtain ⟨k73,hk73,first73,_second73,_collar73⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e73
  have b73b : (B (73 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 73).isLt
  have q73b : ((B 73 : Nat)+k73)/10≤1 := by omega
  have a74 : (A (74 : Fin 228) : Nat)=6 ∨ (A 74 : Nat)=7 := by
    have qcases : ((B 73 : Nat)+k73)/10=0 ∨
        ((B 73 : Nat)+k73)/10=1 := by omega
    rcases qcases with hq|hq <;> rw [hq,a73] at first73 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first73 <;> omega
  clear e73 first73 _second73 _collar73
  have e74 := h (74 : Fin 228)
  change LocalEdge true false 8 (A 74) (B 74) (A 75) (B 75) at e74
  obtain ⟨k74,hk74,first74,_second74⟩ := high_arithmetic 8 _ _ _ _ e74
  have b74b : (B (74 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 74).isLt
  have q74b : ((B 74 : Nat)+k74)/10≤1 := by omega
  have outer74 : ((A 74 : Nat)+((B 74 : Nat)+k74)/10)/10=0 := by omega
  have a75 : (A (75 : Fin 228) : Nat)=14 ∨ (A 75 : Nat)=15 := by
    rw [outer74] at first74
    rcases a74 with ha|ha <;> rw [ha] at first74 <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first74 <;> omega
  clear e74 first74 _second74
  have e75 := h (75 : Fin 228)
  change LocalEdge false true 16 (A 75) (B 75) (A 76) (B 76) at e75
  rcases e75 with ⟨e,k,he,hk,_hm,hs⟩
  have b75b : (B (75 : Fin 228) : Nat)≤18 := Nat.le_of_lt_succ (B 75).isLt
  have inner75 : (e+k)/10≤1 := by omega
  have middle75 : ((B 75 : Nat)+(e+k)/10)/10≤1 := by omega
  have outer75 : ((A 75 : Nat)+((B 75 : Nat)+(e+k)/10)/10)/10=1 := by omega
  have first75 :
      ((A 75 : Nat)+1)%10+
        ((A 75 : Nat)+((B 75 : Nat)+(e+k)/10)/10)%10=14 := by
    by_cases hf : ((A 75 : Nat)+1)%10+
        ((A 75 : Nat)+((B 75 : Nat)+(e+k)/10)/10)%10=14
    · exact hf
    · simp [localStep,outer75,hf] at hs
  rcases a75 with ha|ha <;> rw [ha] at first75 <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first75 <;> omega

private theorem actual_phase72_head1_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a72 : coeff (R 72) 0=1) : False := by
  have hr := returning_right R h
  have hp := returning_right_prefix_orbit (0 : Fin 2) R hr hw
  exact phase72_head1_impossible (capA 0 R hr) (capB 0 R hr) hp
    (by simpa only [capA,coeff_zero] using a72)

private theorem early_third_bound
    (c69 k69 k70 c70 c71 : Nat)
    (hk69 : k69≤1) (hk70 : k70≤1)
    (hc : c69=0 ∨ c69=1 ∨ c69=4 ∨ c69=5 ∨
      c69=9 ∨ c69=10 ∨ c69=14 ∨ c69=15)
    (e70 : c70=(c69+1)%10+(c69+k69)%10)
    (e71 : c71=(c70+1)%10+
      (13+(c69+k69)/10+(c70+k70)/10)%10) : c71≤8 := by
  have k69cases : k69=0 ∨ k69=1 := by omega
  have k70cases : k70=0 ∨ k70=1 := by omega
  rcases hc with hc|hc|hc|hc|hc|hc|hc|hc <;>
    rcases k69cases with hk69'|hk69' <;>
    rcases k70cases with hk70'|hk70' <;>
    rw [e70,hc,hk69',hk70'] at e71 <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e71 <;> omega

theorem right228_phase69_prefix1616_third_eight_values_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a69 : coeff (R 69) 0=16) (b69 : coeff (R 69) 1=16)
    (c69 : coeff (R 69) 2=0 ∨ coeff (R 69) 2=1 ∨
      coeff (R 69) 2=4 ∨ coeff (R 69) 2=5 ∨
      coeff (R 69) 2=9 ∨ coeff (R 69) 2=10 ∨
      coeff (R 69) 2=14 ∨ coeff (R 69) 2=15) : False := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let Q := (C 69+K 69)/10
  change C 69=0 ∨ C 69=1 ∨ C 69=4 ∨ C 69=5 ∨
    C 69=9 ∨ C 69=10 ∨ C 69=14 ∨ C 69=15 at c69
  have k69b : K 69≤1 := actual_suffix_bound R h (69 : Fin 228) 3
  have k70b : K 70≤1 := actual_suffix_bound R h (70 : Fin 228) 3
  have k71b : K 71≤1 := actual_suffix_bound R h (71 : Fin 228) 3
  have c69b : C 69≤15 := by omega
  have qb : Q≤1 := by dsimp only [Q]; omega
  have qcases : Q=0 ∨ Q=1 := by omega
  have row69 := split_three (R 69) (hw (69 : Fin 228))
  rw [a69,b69] at row69
  change R 69=16::16::C 69::S 69 at row69
  have edge69 := h 69 (by decide)
  change Accept (rightFrame (tableFrame 69) 1 7 14)
    ([16,16]++R 69) ([14,14]++R 70) at edge69
  rw [row69] at edge69
  have out70 := low_three (tableFrame 69) 16 16 16 (C 69) 1 7 14
    (S 69) (R 70) rfl rfl (hw (70 : Fin 228)) edge69
  change lowJointValue 16 16 1 Q=
      (coeff (R 70) 0,coeff (R 70) 1) ∧
    lowJointValue 16 (C 69) 1 (K 69)=(coeff (R 70) 1,C 70) at out70
  have a70 : coeff (R 70) 0=14 := by
    have f := (congrArg Prod.fst out70.1).symm
    rcases qcases with hq|hq <;>
      simpa only [lowJointValue,hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using f
  have b70 : coeff (R 70) 1=13+Q := by
    have f := (congrArg Prod.snd out70.1).symm
    rcases qcases with hq|hq <;>
      simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,hq,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using f
  have third70 := congrArg Prod.snd out70.2
  change (C 69+1)%10+(C 69+K 69)%10=C 70 at third70
  have c70b : C 70≤18 := by
    have leftb := Nat.mod_lt (C 69+1) (by decide : 0<10)
    have rightb := Nat.mod_lt (C 69+K 69) (by decide : 0<10)
    omega
  clear row69 edge69 out70
  have q70b : (C 70+K 70)/10≤1 := by omega
  have inner70 : (13+Q+(C 70+K 70)/10)/10=1 := by omega
  have row70 := split_three (R 70) (hw (70 : Fin 228))
  rw [a70,b70] at row70
  change R 70=14::(13+Q)::C 70::S 70 at row70
  have edge70 := h 70 (by decide)
  change Accept (rightFrame (tableFrame 70) 1 5 10)
    ([14,14]++R 70) ([10,10]++R 71) at edge70
  rw [row70] at edge70
  have out71 := high_three (tableFrame 70) 14 14 (13+Q) (C 70) 1 5 10
    (S 70) (R 71) rfl rfl (hw (71 : Fin 228)) edge70
  change highPairValue 14 14 1 ((13+Q+(C 70+K 70)/10)/10)=coeff (R 71) 0 ∧
    highPairValue 14 (13+Q) 1 ((C 70+K 70)/10)=coeff (R 71) 1 ∧
    highPairValue (13+Q) (C 70) 1 (K 70)=C 71 at out71
  have a71 : coeff (R 71) 0=10 := by
    simpa only [highPairValue,inner70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out71.1.symm
  have b71 : coeff (R 71) 1=9+Q := by
    have f := out71.2.1.symm
    simp only [highPairValue,inner70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at f
    rcases qcases with hq|hq <;> rw [hq] at f ⊢ <;>
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at f ⊢ <;> exact f
  have third71 := out71.2.2
  have b70forward : (13+Q+1)/10=1 := by omega
  change (C 70+(13+Q+1)/10)%10+
    (13+Q+(C 70+K 70)/10)%10=C 71 at third71
  rw [b70forward] at third71
  have c71b : C 71≤8 :=
    early_third_bound (C 69) (K 69) (K 70) (C 70) (C 71)
      k69b k70b c69 third70.symm third71.symm
  clear row70 edge70 out71 third70 third71
  have q71 : (C 71+K 71)/10=0 := by omega
  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71,b71] at row71
  change R 71=10::(9+Q)::C 71::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have out72 := low_three (tableFrame 71) 10 10 (9+Q) (C 71) 1 1 2
    (S 71) (R 72) rfl rfl (hw (71 : Fin 228)) edge71
  change lowJointValue 10 (9+Q) 1 ((C 71+K 71)/10)=
      (coeff (R 72) 0,coeff (R 72) 1) ∧
    lowJointValue (9+Q) (C 71) 1 (K 71)=(coeff (R 72) 1,C 72) at out72
  have f := (congrArg Prod.fst out72.1).symm
  have g := (congrArg Prod.snd out72.1).symm
  rcases qcases with hq|hq
  · have a72 : coeff (R 72) 0=1 := by
      simpa only [lowJointValue,q71,hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using f
    exact actual_phase72_head1_impossible R h hw a72
  · have a72 : coeff (R 72) 0=2 := by
      simpa only [lowJointValue,q71,hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using f
    have b72 : coeff (R 72) 1=1 := by
      simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q71,hq,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using g
    exact N76RightPhaseSeventySixHeadEightToTwelveCut.right228_phase72_prefix21_impossible
      R h hw a72 b72

end N76RightPhaseSixtyNinePrefix1616ThirdEightValuesCut
#print axioms N76RightPhaseSixtyNinePrefix1616ThirdEightValuesCut.right228_phase69_prefix1616_third_eight_values_impossible
