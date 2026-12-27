import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Original actual71[10,11,12] with its actual drop3 carry one forces
the later actual73 and75 drop3 carries zero. Independent widths>=3 suffice.
The original76--83 tail uses its own clocks and the moving83 collar.
The rejected proposed76/77-only contradiction is not used.
All copied routine support receives zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventyOnePrefix101112One71
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
open N76RightLowPairProjection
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

private theorem phase78_head_one_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a78 : (A (78 : Fin 228) : Nat)=1) : False := by
  have e78 := h (78 : Fin 228)
  change LocalEdge true false 2 (A 78) (B 78) (A 79) (B 79) at e78
  obtain ⟨k78,hk78,first78,_second78⟩ := high_arithmetic 2 _ _ _ _ e78
  have b78b : (B (78 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 78).isLt
  have q78b : ((B 78 : Nat)+k78)/10≤1 := by omega
  have outer78 : (1+((B 78 : Nat)+k78)/10)/10=0 := by omega
  have a79 : (A (79 : Fin 228) : Nat)=3 := by
    simpa only [a78,outer78,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first78
  clear e78 first78 _second78

  have e79 := h (79 : Fin 228)
  change LocalEdge false false 4 (A 79) (B 79) (A 80) (B 80) at e79
  obtain ⟨k79,hk79,first79,_second79,_collar79⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e79
  have b79b : (B (79 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 79).isLt
  have q79b : ((B 79 : Nat)+k79)/10≤1 := by omega
  have rem79 : (3+((B 79 : Nat)+k79)/10)%10=
      3+((B 79 : Nat)+k79)/10 := Nat.mod_eq_of_lt (by omega)
  have a80bounds : 6≤(A (80 : Fin 228) : Nat) ∧ (A 80 : Nat)≤7 := by
    simp only [a79,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,rem79] at first79
    omega
  clear e79 first79 _second79 _collar79

  have e80 := h (80 : Fin 228)
  change LocalEdge true false 8 (A 80) (B 80) (A 81) (B 81) at e80
  obtain ⟨k80,hk80,first80,_second80⟩ := high_arithmetic 8 _ _ _ _ e80
  have b80b : (B (80 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 80).isLt
  have q80b : ((B 80 : Nat)+k80)/10≤1 := by omega
  have outer80 : ((A 80 : Nat)+((B 80 : Nat)+k80)/10)/10=0 := by omega
  have rem80 : (A (80 : Fin 228) : Nat)%10=(A 80 : Nat) :=
    Nat.mod_eq_of_lt (by omega)
  have a81bounds : 14≤(A (81 : Fin 228) : Nat) ∧ (A 81 : Nat)≤15 := by
    simp only [outer80,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero,rem80] at first80
    omega
  clear e80 first80 _second80

  have e81 := h (81 : Fin 228)
  change LocalEdge false false 16 (A 81) (B 81) (A 82) (B 82) at e81
  obtain ⟨k81,hk81,first81,_second81,_collar81⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e81
  have b81b : (B (81 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 81).isLt
  have q81b : ((B 81 : Nat)+k81)/10≤1 := by omega
  have rem81left : ((A 81 : Nat)+1)%10+10=(A 81 : Nat)+1 := by omega
  have rem81right : ((A 81 : Nat)+((B 81 : Nat)+k81)/10)%10+10=
      (A 81 : Nat)+((B 81 : Nat)+k81)/10 := by omega
  have a82bounds : 9≤(A (82 : Fin 228) : Nat) ∧ (A 82 : Nat)≤12 := by
    simp only [Nat.reduceDiv] at first81
    omega
  clear e81 first81 _second81 _collar81

  have e82 := h (82 : Fin 228)
  change LocalEdge true false 14 (A 82) (B 82) (A 83) (B 83) at e82
  obtain ⟨k82,hk82,first82,_second82⟩ := high_arithmetic 14 _ _ _ _ e82
  have b82b : (B (82 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 82).isLt
  have q82b : ((B 82 : Nat)+k82)/10≤1 := by omega
  have a83upper : (A (83 : Fin 228) : Nat)≤8 := by
    have casesA : (A (82 : Fin 228) : Nat)=9 ∨ (A 82 : Nat)=10 ∨
        (A 82 : Nat)=11 ∨ (A 82 : Nat)=12 := by omega
    have casesQ : ((B 82 : Nat)+k82)/10=0 ∨
        ((B 82 : Nat)+k82)/10=1 := by omega
    rcases casesA with ha|ha|ha|ha <;> rcases casesQ with hq|hq <;>
      simp only [ha,hq,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first82 <;>
      omega
  clear e82 first82 _second82

  have e83 := h (83 : Fin 228)
  change LocalEdge false true 10 (A 83) (B 83) (A 84) (B 84) at e83
  rcases e83 with ⟨e,k,he,hk,_hm,step83⟩
  have b83b : (B (83 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B 83).isLt
  have suffix83 : (e+k)/10≤1 := by omega
  have inner83 : ((B 83 : Nat)+(e+k)/10)/10≤1 := by omega
  have outer83 : ((A 83 : Nat)+((B 83 : Nat)+(e+k)/10)/10)/10=0 := by omega
  simp [localStep,outer83] at step83

private theorem phase76_head5_second10_12_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a76 : (A (76 : Fin 228) : Nat)=5)
    (b76lower : 10≤(B (76 : Fin 228) : Nat))
    (b76upper : (B (76 : Fin 228) : Nat)≤12) : False := by
  have e76 := h (76 : Fin 228)
  change LocalEdge true false 14 (A 76) (B 76) (A 77) (B 77) at e76
  obtain ⟨k76,hk76,first76,second76⟩ := high_arithmetic 14 _ _ _ _ e76
  have q76one : ((B 76 : Nat)+k76)/10=1 := by omega
  have a77 : (A (77 : Fin 228) : Nat)=10 := by
    simpa only [a76,q76one,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first76
  have rem76 : (B (76 : Fin 228) : Nat)%10+10=(B 76 : Nat) := by omega
  have b77bounds : 6≤(B (77 : Fin 228) : Nat) ∧ (B 77 : Nat)≤8 := by
    simp only [a76,q76one,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] at second76
    omega
  have e77 := h (77 : Fin 228)
  change LocalEdge false false 10 (A 77) (B 77) (A 78) (B 78) at e77
  obtain ⟨k77,hk77,first77,_second77,_collar77⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e77
  have q77zero : ((B 77 : Nat)+k77)/10=0 := by omega
  have a78 : (A (78 : Fin 228) : Nat)=1 := by
    simpa only [a77,q77zero,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      using first77
  exact phase78_head_one_impossible A B h a78

theorem right228_phase71_prefix101112_one71_later_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=11)
    (c71 : coeff (R 71) 2=12)
    (one71 : exitCarry ((R 71).drop 3).reverse (tableFrame 71).highIn=1) :
    exitCarry ((R 73).drop 3).reverse (tableFrame 73).highIn=0 ∧
    exitCarry ((R 75).drop 3).reverse (tableFrame 75).highIn=0 ∧
    coeff (R 74) 2=0 ∧ coeff (R 75) 2=4 ∧
    coeff (R 76) 0=5 ∧ coeff (R 76) 1=9 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change K 71=1 at one71
  change K 73=0 ∧ K 75=0 ∧ C 74=0 ∧ C 75=4 ∧
    coeff (R 76) 0=5 ∧ coeff (R 76) 1=9
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have k74b : K 74≤1 := actual_suffix_bound R h (74 : Fin 228) 3
  have k75b : K 75≤1 := actual_suffix_bound R h (75 : Fin 228) 3

  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71,b71,c71] at row71
  change R 71=10::11::12::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have target72 : 4<([2,2]++R (72 : Nat)).length :=
    padded_three_bound 2 (R 72) (hw (72 : Fin 228))
  have pair72 := actual_low_value (tableFrame 71) [10,10]
    (12::S 71) ([2,2]++R 72) 10 11 1 1 2 2 rfl rfl
    (by omega) edge71
  rw [reverse_exit] at pair72
  change lowJointValue 10 11 1 ((12+K 71)/10)=
    (coeff (R 72) 0,coeff (R 72) 1) at pair72
  have a72 : coeff (R 72) 0=2 := by
    simpa only [lowJointValue,one71,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair72).symm
  have b72 : coeff (R 72) 1=4 := by
    simpa only [lowJointValue,lowPairValue,one71,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd pair72).symm
  have last72 := actual_low_value (tableFrame 71) [10,10,10]
    (S 71) ([2,2]++R 72) 11 12 1 1 2 3 rfl rfl target72 edge71
  change lowJointValue 11 12 1 (K 71)=(coeff (R 72) 1,C 72) at last72
  have c72 : C 72=6 := by
    simpa only [lowJointValue,lowPairValue,one71,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd last72).symm
  clear row71 edge71 pair72 last72

  have row72 := split_three (R 72) (hw (72 : Fin 228))
  rw [a72,b72] at row72
  change R 72=2::4::C 72::S 72 at row72
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have q72zero : (C 72+K 72)/10=0 := by omega
  have out73 := high_three (tableFrame 72) 2 2 4 (C 72) 0 2 4
    (S 72) (R 73) rfl rfl (hw (73 : Fin 228)) edge72
  change highPairValue 2 2 0 ((4+(C 72+K 72)/10)/10)=coeff (R 73) 0 ∧
    highPairValue 2 4 0 ((C 72+K 72)/10)=coeff (R 73) 1 ∧
    highPairValue 4 (C 72) 0 (K 72)=C 73 at out73
  have a73 : coeff (R 73) 0=4 := by
    simpa only [highPairValue,q72zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.1.symm
  have b73 : coeff (R 73) 1=6 := by
    simpa only [highPairValue,q72zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.2.1.symm
  have c73 : C 73=10 := by
    have third73 := out73.2.2.symm
    simp only [highPairValue,q72zero] at third73
    simpa only [c72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using third73
  clear row72 edge72 out73

  have row73 := split_three (R 73) (hw (73 : Fin 228))
  rw [a73,b73] at row73
  change R 73=4::6::C 73::S 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have q73one : (C 73+K 73)/10=1 := by omega
  have target74 : 4<([8,8]++R (74 : Nat)).length :=
    padded_three_bound 8 (R 74) (hw (74 : Fin 228))
  have pair74 := actual_low_value (tableFrame 73) [4,4]
    (C 73::S 73) ([8,8]++R 74) 4 6 0 4 8 2 rfl rfl
    (by omega) edge73
  rw [reverse_exit] at pair74
  change lowJointValue 4 6 0 ((C 73+K 73)/10)=
    (coeff (R 74) 0,coeff (R 74) 1) at pair74
  have a74 : coeff (R 74) 0=8 := by
    simpa only [lowJointValue,q73one,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair74).symm
  have b74 : coeff (R 74) 1=13 := by
    simpa only [lowJointValue,lowPairValue,q73one,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using (congrArg Prod.snd pair74).symm
  have last74 := actual_low_value (tableFrame 73) [4,4,4]
    (S 73) ([8,8]++R 74) 6 (C 73) 0 4 8 3 rfl rfl
    target74 edge73
  change lowJointValue 6 (C 73) 0 (K 73)=(coeff (R 74) 1,C 74) at last74
  have rem73 : (10+K 73)%10=K 73 := by omega
  have c74 : C 74=K 73 := by
    simpa only [lowJointValue,lowPairValue,c73,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add,rem73]
      using (congrArg Prod.snd last74).symm
  clear row73 edge73 pair74 last74

  have row74 := split_three (R 74) (hw (74 : Fin 228))
  rw [a74,b74] at row74
  change R 74=8::13::C 74::S 74 at row74
  have edge74 := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74
  rw [row74] at edge74
  have q74zero : (C 74+K 74)/10=0 := by omega
  have out75 := high_three (tableFrame 74) 8 8 13 (C 74) 0 8 16
    (S 74) (R 75) rfl rfl (hw (75 : Fin 228)) edge74
  change highPairValue 8 8 0 ((13+(C 74+K 74)/10)/10)=coeff (R 75) 0 ∧
    highPairValue 8 13 0 ((C 74+K 74)/10)=coeff (R 75) 1 ∧
    highPairValue 13 (C 74) 0 (K 74)=C 75 at out75
  have a75 : coeff (R 75) 0=16 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.1.symm
  have b75 : coeff (R 75) 1=12 := by
    simpa only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out75.2.1.symm
  have rem74 : (C 74+1)%10=C 74+1 := Nat.mod_eq_of_lt (by omega)
  have c75 : C 75=4+K 73 := by
    have third := out75.2.2.symm
    simp only [highPairValue,q74zero,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,rem74] at third
    omega
  clear row74 edge74 out75

  have row75 := split_three (R 75) (hw (75 : Fin 228))
  rw [a75,b75] at row75
  change R 75=16::12::C 75::S 75 at row75
  have edge75 := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75
  rw [row75] at edge75
  have target76 : 4<([14,14]++R (76 : Nat)).length :=
    padded_three_bound 14 (R 76) (hw (76 : Fin 228))
  have pair76 := actual_low_value (tableFrame 75) [16,16,16]
    (S 75) ([14,14]++R 76) 12 (C 75) 1 7 14 2 rfl rfl
    (by omega) edge75
  change lowJointValue 12 (C 75) 1 (K 75)=
    (coeff (R 76) 0,coeff (R 76) 1) at pair76
  have q75zero : (C 75+K 75)/10=0 := by omega
  have a76 : coeff (R 76) 0=5 := by
    simpa only [lowJointValue,q75zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst pair76).symm
  have rem75left : (C 75+1)%10=C 75+1 := Nat.mod_eq_of_lt (by omega)
  have rem75right : (C 75+K 75)%10=C 75+K 75 := Nat.mod_eq_of_lt (by omega)
  have b76eq : coeff (R 76) 1=9+2*K 73+K 75 := by
    have second := (congrArg Prod.snd pair76).symm
    change coeff (R 76) 1=(C 75+1)%10+(C 75+K 75)%10 at second
    rw [rem75left,rem75right] at second
    omega
  clear row75 edge75 pair76
  have b76lower : 9≤coeff (R 76) 1 := by omega
  have b76upper : coeff (R 76) 1≤12 := by omega
  have b76nine : coeff (R 76) 1=9 := by
    apply Classical.byContradiction
    intro hne
    have strict : 10≤coeff (R 76) 1 := by omega
    have ret := returning_right R h
    have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
    have ca76 : (capA 0 R ret (76 : Fin 228) : Nat)=5 := by
      change (R 76).headD 0=5
      simpa only [coeff_zero] using a76
    have cb76lower : 10≤(capB 0 R ret (76 : Fin 228) : Nat) := by
      change 10≤(R 76).tail.headD 0
      simpa only [coeff_one] using strict
    have cb76upper : (capB 0 R ret (76 : Fin 228) : Nat)≤12 := by
      change (R 76).tail.headD 0≤12
      simpa only [coeff_one] using b76upper
    exact phase76_head5_second10_12_impossible
      (capA 0 R ret) (capB 0 R ret) orbit ca76 cb76lower cb76upper
  have zero73 : K 73=0 := by omega
  have zero75 : K 75=0 := by omega
  refine ⟨zero73,zero75,?_,?_,a76,b76nine⟩
  · simpa only [zero73] using c74
  · simpa only [zero73,Nat.add_zero] using c75

end N76RightPhaseSeventyOnePrefix101112One71

#print axioms N76RightPhaseSeventyOnePrefix101112One71.right228_phase71_prefix101112_one71_later_carries
