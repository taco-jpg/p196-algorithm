import P196.UniformCapGluing.RightPhaseSixtyNineHeadSelection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original actual71 pair[10,13] permits only third0,4,5 with the stated
actual suffix carry. This extends the retained original71--74 argument.
Consequently actual69 pair[12,3] has third plus its actual suffix carry<=9.
Eight complete supports and the retained late projection span receive no
repeated mathematical credit. No fixed width, cap witness or196 entry.
-/
namespace N76RightPhaseSixtyNinePrefix123CarryBound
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

/-- Original actual71 pair[10,13] has three possible third/carry cases. -/
theorem right228_phase71_prefix1013_third_selection
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=13) :
    let k71 := exitCarry ((R 71).drop 3).reverse (tableFrame 71).highIn
    coeff (R 71) 2=0 ∨ (coeff (R 71) 2=4 ∧ k71=1) ∨
      (coeff (R 71) 2=5 ∧ k71=0) := by
  let B := fun t : Nat => coeff (R t) 1
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame t).highIn
  have k71b : K 71≤1 := actual_suffix_bound R h (71 : Fin 228) 3
  have k72b : K 72≤1 := actual_suffix_bound R h (72 : Fin 228) 3
  have k73b : K 73≤1 := actual_suffix_bound R h (73 : Fin 228) 3
  have row71 := split_three (R 71) (hw (71 : Fin 228))
  rw [a71,b71] at row71
  change R 71=10::13::C 71::S 71 at row71
  have edge71 := h 71 (by decide)
  change Accept (rightFrame (tableFrame 71) 1 1 2)
    ([10,10]++R 71) ([2,2]++R 72) at edge71
  rw [row71] at edge71
  have c71b : C 71≤18 := edge71.1 (C 71) (by simp)
  have out72 := low_three (tableFrame 71) 10 10 13 (C 71) 1 1 2
    (S 71) (R 72) rfl rfl (hw (72 : Fin 228)) edge71
  let Q71 := (C 71+K 71)/10
  change lowJointValue 10 13 1 Q71=(coeff (R 72) 0,coeff (R 72) 1) ∧
    lowJointValue 13 (C 71) 1 (K 71)=(coeff (R 72) 1,C 72) at out72
  have q71b : Q71≤1 := by
    dsimp only [Q71]
    omega
  have outer71 : (13+Q71)/10=1 := by omega
  have a72 : coeff (R 72) 0=2 := by
    simpa only [lowJointValue,outer71,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (congrArg Prod.fst out72.1).symm
  have second72 := congrArg Prod.snd out72.1
  change 4+(13+Q71)%10=B 72 at second72
  have rem71 : (13+Q71)%10=3+Q71 := by omega
  rw [rem71] at second72
  have b72eq : B 72=7+Q71 := by omega
  have third72 := congrArg Prod.snd out72.2
  change (C 71+1)%10+(C 71+K 71)%10=C 72 at third72
  have c72relation : C 72=(C 71+1)%10+(C 71+K 71)%10 := third72.symm
  clear row71 edge71 out72 second72 third72

  have row72 := split_three (R 72) (hw (72 : Fin 228))
  rw [a72] at row72
  change R 72=2::B 72::C 72::S 72 at row72
  have edge72 := h 72 (by decide)
  change Accept (rightFrame (tableFrame 72) 0 2 4)
    ([2,2]++R 72) ([4,4]++R 73) at edge72
  rw [row72] at edge72
  have c72b : C 72≤18 := edge72.1 (C 72) (by simp)
  let Q72 := (C 72+K 72)/10
  have q72b : Q72≤1 := by
    dsimp only [Q72]
    omega
  have out73 := high_three (tableFrame 72) 2 2 (B 72) (C 72) 0 2 4
    (S 72) (R 73) rfl rfl (hw (73 : Fin 228)) edge72
  change highPairValue 2 2 0 ((B 72+Q72)/10)=coeff (R 73) 0 ∧
    highPairValue 2 (B 72) 0 Q72=coeff (R 73) 1 ∧
    highPairValue (B 72) (C 72) 0 (K 72)=C 73 at out73
  have outer72 : (B 72+Q72)/10=0 := by omega
  have a73 : coeff (R 73) 0=4 := by
    simpa only [highPairValue,outer72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using out73.1.symm
  have second73 := out73.2.1
  unfold highPairValue at second73
  simp only [outer72,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at second73
  have remB72 : (B 72)%10=B 72 := Nat.mod_eq_of_lt (by omega)
  rw [remB72] at second73
  change B 72+2=B 73 at second73
  have b73eq : B 73=9+Q71 := by omega
  have third73 := out73.2.2
  change (C 72+(B 72)/10)%10+(B 72+Q72)%10=C 73 at third73
  have divB72 : (B 72)/10=0 := by omega
  have remB72Q : (B 72+Q72)%10=B 72+Q72 := Nat.mod_eq_of_lt (by omega)
  rw [divB72,remB72Q] at third73
  simp only [Nat.add_zero] at third73
  have c73eq : C 73=(C 72)%10+7+Q71+Q72 := by omega
  clear row72 edge72 out73 second73 third73

  have row73 := split_three (R 73) (hw (73 : Fin 228))
  rw [a73] at row73
  change R 73=4::B 73::C 73::S 73 at row73
  have edge73 := h 73 (by decide)
  change Accept (rightFrame (tableFrame 73) 0 4 8)
    ([4,4]++R 73) ([8,8]++R 74) at edge73
  rw [row73] at edge73
  have c73b : C 73≤18 := edge73.1 (C 73) (by simp)
  let Q73 := (C 73+K 73)/10
  have q73b : Q73≤1 := by
    dsimp only [Q73]
    omega
  have out74 := low_three (tableFrame 73) 4 4 (B 73) (C 73) 0 4 8
    (S 73) (R 74) rfl rfl (hw (74 : Fin 228)) edge73
  change lowJointValue 4 (B 73) 0 Q73=(coeff (R 74) 0,coeff (R 74) 1) ∧
    lowJointValue (B 73) (C 73) 0 (K 73)=(coeff (R 74) 1,C 74) at out74
  have first74 := congrArg Prod.fst out74.1
  change 4+(4+(B 73+Q73)/10)%10=coeff (R 74) 0 at first74
  have middle73 : (B 73+Q73)/10≤1 := by omega
  have remMiddle : (4+(B 73+Q73)/10)%10=4+(B 73+Q73)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [remMiddle] at first74
  have a74eq : coeff (R 74) 0=8+(B 73+Q73)/10 := by omega
  have a74selection := (N76RightPhaseSixtyNineHeadSelection.right228_phase69_70_71_head_selection
    R h hw).2.2.2
  have zeroQ71 : Q71=0 := by omega
  have zeroQ73 : Q73=0 := by omega
  have c73small : C 73≤9 := by
    have exactQuotient : (C 73+K 73)/10=0 := zeroQ73
    omega
  have exactQ71 : (C 71+K 71)/10=0 := zeroQ71
  have exactQ72 : Q72=(C 72+K 72)/10 := rfl
  change C 71=0 ∨ (C 71=4 ∧ K 71=1) ∨ (C 71=5 ∧ K 71=0)
  have c71small : C 71≤9 := by omega
  have casesC71 : C 71=0 ∨ C 71=1 ∨ C 71=2 ∨ C 71=3 ∨ C 71=4 ∨
      C 71=5 ∨ C 71=6 ∨ C 71=7 ∨ C 71=8 ∨ C 71=9 := by omega
  have casesK71 : K 71=0 ∨ K 71=1 := by omega
  have casesK72 : K 72=0 ∨ K 72=1 := by omega
  dsimp only [Q71,Q72] at c73eq
  rcases casesC71 with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc <;>
    rcases casesK71 with hk|hk <;>
      rcases casesK72 with hk72|hk72 <;>
        first
        | exact Or.inl hc
        | exact Or.inr (Or.inl ⟨hc,hk⟩)
        | exact Or.inr (Or.inr ⟨hc,hk⟩)
        | simp_all only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            Nat.add_zero,Nat.zero_add] <;> omega

/-- Original actual69 pair[12,3] forces its third plus actual suffix carry below10. -/
theorem right228_phase69_prefix123_third_carry_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a69 : coeff (R 69) 0=12) (b69 : coeff (R 69) 1=3) :
    coeff (R 69) 2+
      exitCarry ((R 69).drop 3).reverse (tableFrame 69).highIn≤9 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame t).highIn
  change C 69+K 69≤9
  by_cases good : C 69+K 69≤9
  · exact good
  · exfalso
    have k69b : K 69≤1 := actual_suffix_bound R h (69 : Fin 228) 3
    have k70b : K 70≤1 := actual_suffix_bound R h (70 : Fin 228) 3
    have row69 := split_three (R 69) (hw (69 : Fin 228))
    rw [a69,b69] at row69
    change R 69=12::3::C 69::S 69 at row69
    have edge69 := h 69 (by decide)
    change Accept (rightFrame (tableFrame 69) 1 7 14)
      ([16,16]++R 69) ([14,14]++R 70) at edge69
    rw [row69] at edge69
    have c69b : C 69≤18 := edge69.1 (C 69) (by simp)
    have out70 := low_three (tableFrame 69) 16 12 3 (C 69) 1 7 14
      (S 69) (R 70) rfl rfl (hw (70 : Fin 228)) edge69
    change lowJointValue 12 3 1 ((C 69+K 69)/10)=
        (coeff (R 70) 0,coeff (R 70) 1) ∧
      lowJointValue 3 (C 69) 1 (K 69)=(coeff (R 70) 1,C 70) at out70
    have q69 : (C 69+K 69)/10=1 := by omega
    have a70 : coeff (R 70) 0=5 := by
      simpa only [lowJointValue,q69,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.fst out70.1).symm
    have b70 : coeff (R 70) 1=8 := by
      simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,q69,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using (congrArg Prod.snd out70.1).symm
    clear row69 edge69 out70

    have row70 := split_three (R 70) (hw (70 : Fin 228))
    rw [a70,b70] at row70
    change R 70=5::8::C 70::S 70 at row70
    have edge70 := h 70 (by decide)
    change Accept (rightFrame (tableFrame 70) 1 5 10)
      ([14,14]++R 70) ([10,10]++R 71) at edge70
    rw [row70] at edge70
    have c70b : C 70≤18 := edge70.1 (C 70) (by simp)
    have out71 := high_three (tableFrame 70) 14 5 8 (C 70) 1 5 10
      (S 70) (R 71) rfl rfl (hw (71 : Fin 228)) edge70
    change highPairValue 14 5 1 ((8+(C 70+K 70)/10)/10)=coeff (R 71) 0 ∧
      highPairValue 5 8 1 ((C 70+K 70)/10)=coeff (R 71) 1 ∧
      highPairValue 8 (C 70) 0 (K 70)=C 71 at out71
    have q70bound : (C 70+K 70)/10≤1 := by omega
    have outer70 : (8+(C 70+K 70)/10)/10=0 := by omega
    have a71 : coeff (R 71) 0=10 := by
      simpa only [highPairValue,outer70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using out71.1.symm
    have b71 : coeff (R 71) 1=13 := by
      simpa only [highPairValue,outer70,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using out71.2.1.symm
    have third71 := out71.2.2
    change (C 70)%10+(8+(C 70+K 70)/10)%10=C 71 at third71
    have rem70 : (8+(C 70+K 70)/10)%10=8+(C 70+K 70)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [rem70] at third71
    have lower71 : 8≤C 71 := by omega
    have selected := right228_phase71_prefix1013_third_selection R h hw a71 b71
    change C 71=0 ∨ (C 71=4 ∧ K 71=1) ∨ (C 71=5 ∧ K 71=0) at selected
    omega

end N76RightPhaseSixtyNinePrefix123CarryBound

#print axioms N76RightPhaseSixtyNinePrefix123CarryBound.right228_phase71_prefix1013_third_selection
#print axioms N76RightPhaseSixtyNinePrefix123CarryBound.right228_phase69_prefix123_third_carry_bound

