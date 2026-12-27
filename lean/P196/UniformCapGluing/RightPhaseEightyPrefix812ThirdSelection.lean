import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
An actual original80 prefix[8,12] forces third80=18.
The actual moving83 first component couples Q81 and Q83, both1;
the third-column equations then force third81=12 and third80=18.
All rows and high inlets keep the original clock. Independent width3
is explicit, and empty drop3 tails are allowed.
Seven copied routine supports receive zero repeated mathematical credit.
-/
namespace N76RightPhaseEightyPrefix812ThirdSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection N76RightLowPairProjection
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

private theorem third_eighteen_scalar
    (c80 c81 c82 c83 k80 k81 k82 k83 q80 q81 q82 q83 : Nat)
    (hc80 : c80≤18)
    (hk80 : k80≤1) (hk81 : k81≤1) (hk82 : k82≤1) (hk83 : k83≤1)
    (hq80 : q80≤1) (_hq81 : q81≤1) (_hq82 : q82≤1) (_hq83 : q83≤1)
    (q80eq : q80=(c80+k80)/10) (q81eq : q81=(c81+k81)/10)
    (q82eq : q82=(c82+k82)/10) (q83eq : q83=(c83+k83)/10)
    (third81 : (c80+1)%10+(2+q80)=c81)
    (third82 : (c81+1)%10+(c81+k81)%10=c82)
    (third83 : c82%10+(3+q81+q82)=c83)
    (one81 : q81=1) (one83 : q83=1) :
    c80=18 ∧ c81=12 := by
  have rem80bound : (c80+1)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have c81upper : c81≤12 := by omega
  have c81lower : 12≤c81 := by
    by_cases hlarge : 12≤c81
    · exact hlarge
    · have cs : c81=9 ∨ c81=10 ∨ c81=11 := by omega
      have ks : k81=0 ∨ k81=1 := by omega
      rcases cs with hc|hc|hc <;> rcases ks with hk|hk
      all_goals
        rw [hc,hk] at third82
        simp only [Nat.reduceAdd,Nat.reduceMod] at third82
        rw [←third82] at third83 q82eq
        have zero82 : q82=0 := by omega
        rw [one81,zero82] at third83
        simp only [Nat.reduceMod,Nat.reduceAdd] at third83
        omega
  have c81exact : c81=12 := by omega
  have one80 : q80=1 := by omega
  have c80exact : c80=18 := by omega
  exact ⟨c80exact,c81exact⟩

theorem right228_phase80_prefix812_third_eighteen
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a80 : coeff (R 80) 0=8) (b80 : coeff (R 80) 1=12) :
    let Q := fun t : Nat =>
      exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
    coeff (R 80) 2=18 ∧ coeff (R 81) 2=12 ∧ Q 81=1 ∧ Q 83=1 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  let Q := fun t : Nat =>
    exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
  have qrel (t : Fin 228) : Q t=(C t+K t)/10 := by
    change exitCarry ((R t).drop 2).reverse (tableFrame (t.val%76)).highIn=
      (coeff (R t) 2+
        exitCarry ((R t).drop 3).reverse (tableFrame (t.val%76)).highIn)/10
    rw [split_three (R t) (hw t)]
    exact reverse_exit _ _ _
  have q80eq : Q 80=(C 80+K 80)/10 := qrel (80 : Fin 228)
  have q81eq : Q 81=(C 81+K 81)/10 := qrel (81 : Fin 228)
  have q82eq : Q 82=(C 82+K 82)/10 := qrel (82 : Fin 228)
  have q83eq : Q 83=(C 83+K 83)/10 := qrel (83 : Fin 228)
  have q80b : Q 80≤1 := actual_suffix_bound R h (80 : Fin 228) 2
  have q81b : Q 81≤1 := actual_suffix_bound R h (81 : Fin 228) 2
  have q82b : Q 82≤1 := actual_suffix_bound R h (82 : Fin 228) 2
  have q83b : Q 83≤1 := actual_suffix_bound R h (83 : Fin 228) 2
  have k80b : K 80≤1 := actual_suffix_bound R h (80 : Fin 228) 3
  have k81b : K 81≤1 := actual_suffix_bound R h (81 : Fin 228) 3
  have k82b : K 82≤1 := actual_suffix_bound R h (82 : Fin 228) 3
  have k83b : K 83≤1 := actual_suffix_bound R h (83 : Fin 228) 3
  have mem80 : C 80∈R 80 := by
    have row := split_three (R 80) (hw (80 : Fin 228))
    change R 80=coeff (R 80) 0::coeff (R 80) 1::C 80::S 80 at row
    rw [row]
    simp
  have c80bound : C 80≤18 :=
    (h 80 (by decide)).1 (C 80) (by simp [mem80])

  have row80 := split_three (R 80) (hw (80 : Fin 228))
  rw [a80,b80] at row80
  change R 80=8::12::C 80::S 80 at row80
  have edge80 := h 80 (by decide)
  change Accept (rightFrame (tableFrame 4) 0 8 16)
    ([8,8]++R 80) ([16,16]++R 81) at edge80
  rw [row80] at edge80
  have out81 := high_three (tableFrame 4) 8 8 12 (C 80) 0 8 16
    (S 80) (R 81) rfl rfl (hw (81 : Fin 228)) edge80
  change highPairValue 8 8 0 ((12+(C 80+K 80)/10)/10)=coeff (R 81) 0 ∧
    highPairValue 8 12 0 ((C 80+K 80)/10)=coeff (R 81) 1 ∧
    highPairValue 12 (C 80) 0 (K 80)=C 81 at out81
  rw [←q80eq] at out81
  have inner80 : (12+Q 80)/10=1 := by omega
  have a81 : coeff (R 81) 0=16 := by
    simpa only [highPairValue,inner80,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.1.symm
  have b81 : coeff (R 81) 1=11 := by
    simpa only [highPairValue,inner80,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out81.2.1.symm
  have third81 := out81.2.2
  change (C 80+1)%10+(12+(C 80+K 80)/10)%10=C 81 at third81
  rw [←q80eq] at third81
  have rem80 : (12+Q 80)%10=2+Q 80 := by omega
  rw [rem80] at third81
  clear row80 edge80 out81

  have row81 := split_three (R 81) (hw (81 : Fin 228))
  rw [a81,b81] at row81
  change R 81=16::11::C 81::S 81 at row81
  have edge81 := h 81 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 7 14)
    ([16,16]++R 81) ([14,14]++R 82) at edge81
  rw [row81] at edge81
  have out82 := low_three (tableFrame 5) 16 16 11 (C 81) 1 7 14
    (S 81) (R 82) rfl rfl (hw (82 : Fin 228)) edge81
  change lowJointValue 16 11 1 ((C 81+K 81)/10)=
      (coeff (R 82) 0,coeff (R 82) 1) ∧
    lowJointValue 11 (C 81) 1 (K 81)=(coeff (R 82) 1,C 82) at out82
  rw [←q81eq] at out82
  have inner81 : (11+Q 81)/10=1 := by omega
  have rem81 : (11+Q 81)%10=1+Q 81 := by omega
  have a82 : coeff (R 82) 0=14 := by
    simpa only [lowJointValue,inner81,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out82.1).symm
  have b82 : coeff (R 82) 1=3+Q 81 := by
    have second82 := congrArg Prod.snd out82.1
    simp only [lowJointValue,lowPairValue,rem81,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] at second82
    omega
  have third82 := congrArg Prod.snd out82.2
  change (C 81+1)%10+(C 81+K 81)%10=C 82 at third82
  clear row81 edge81 out82

  have row82 := split_three (R 82) (hw (82 : Fin 228))
  rw [a82,b82] at row82
  change R 82=14::(3+Q 81)::C 82::S 82 at row82
  have edge82 := h 82 (by decide)
  change Accept (rightFrame (tableFrame 6) 1 5 10)
    ([14,14]++R 82) ([10,10]++R 83) at edge82
  rw [row82] at edge82
  have out83 := high_three (tableFrame 6) 14 14 (3+Q 81) (C 82) 1 5 10
    (S 82) (R 83) rfl rfl (hw (83 : Fin 228)) edge82
  change highPairValue 14 14 1 ((3+Q 81+(C 82+K 82)/10)/10)=
      coeff (R 83) 0 ∧
    highPairValue 14 (3+Q 81) 1 ((C 82+K 82)/10)=coeff (R 83) 1 ∧
    highPairValue (3+Q 81) (C 82) 1 (K 82)=C 83 at out83
  rw [←q82eq] at out83
  have inner82 : (3+Q 81+Q 82)/10=0 := by omega
  have first82 : (3+Q 81+1)/10=0 := by omega
  have rem82a : (3+Q 81+1)%10=4+Q 81 := by omega
  have rem82b : (3+Q 81+Q 82)%10=3+Q 81+Q 82 :=
    Nat.mod_eq_of_lt (by omega)
  have a83 : coeff (R 83) 0=10 := by
    simpa only [highPairValue,inner82,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out83.1.symm
  have b83 : coeff (R 83) 1=8+Q 81 := by
    have second83 := out83.2.1
    simp only [highPairValue,inner82,rem82a,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] at second83
    omega
  have third83 := out83.2.2
  change (C 82+(3+Q 81+1)/10)%10+
    (3+Q 81+(C 82+K 82)/10)%10=C 83 at third83
  rw [←q82eq,first82,rem82b] at third83
  simp only [Nat.add_zero] at third83
  clear row82 edge82 out83

  have row83 := split_three (R 83) (hw (83 : Fin 228))
  rw [a83,b83] at row83
  change R 83=10::(8+Q 81)::C 83::S 83 at row83
  have edge83 := h 83 (by decide)
  change Accept (rightFrame (tableFrame 7) 1 1 2)
    ([10,10]++R 83) ([2,2]++R 84) at edge83
  rw [row83] at edge83
  have target84 : 2<([2,2]++R (84 : Nat)).length := by
    have width : 3≤(R (84 : Nat)).length := hw (84 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair84 := actual_low_value (tableFrame 7) [10,10]
    (C 83::S 83) ([2,2]++R 84) 10 (8+Q 81) 1 1 2 1
    rfl rfl target84 edge83
  rw [reverse_exit] at pair84
  change lowJointValue 10 (8+Q 81) 1 ((C 83+K 83)/10)=
    (2,coeff (R 84) 0) at pair84
  rw [←q83eq] at pair84
  have first84 := congrArg Prod.fst pair84
  have ones : Q 81=1 ∧ Q 83=1 := by
    have qs81 : Q 81=0 ∨ Q 81=1 := by omega
    have qs83 : Q 83=0 ∨ Q 83=1 := by omega
    rcases qs81 with hq81|hq81 <;> rcases qs83 with hq83|hq83 <;>
      simp only [lowJointValue,hq81,hq83,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] at first84 <;> omega
  have selected := third_eighteen_scalar
    (C 80) (C 81) (C 82) (C 83) (K 80) (K 81) (K 82) (K 83)
    (Q 80) (Q 81) (Q 82) (Q 83) c80bound
    k80b k81b k82b k83b q80b q81b q82b q83b
    q80eq q81eq q82eq q83eq third81 third82 third83 ones.1 ones.2
  exact ⟨selected.1,selected.2,ones.1,ones.2⟩

#print axioms right228_phase80_prefix812_third_eighteen
end N76RightPhaseEightyPrefix812ThirdSelection
