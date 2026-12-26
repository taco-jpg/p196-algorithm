import P196.UniformCapGluing.RightPhaseFortyNinePrefix8149FourthOptions
import P196.UniformCapGluing.RightPhaseFiftySevenPrefix1616ThirdCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original phase49[8,14,9] branch retains its actual phase55--57
third-column carries. The phase57 obstruction restricts the actual
phase55 coefficient and correlates fourth53 with its own suffix exit.
The seven complete support copies and the reused high54 projection
span receive zero repeated mathematical credit. No full-cap exclusion,
fixed width or independent carry port is claimed.
-/
namespace N76RightPhaseFortyNineFourthLateCarryOptions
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

private theorem third55_options
    (c k r x y : Nat) (hc : c≤18) (hk : k≤1) (hr : r≤1)
    (hq : (c+k)/10=1)
    (hx : c%10+(c+k)%10=x)
    (hy : (x+1)%10+(17+(x+r)/10)%10=y)
    (hbad : ¬ (y=0 ∨ y=1 ∨ y=4 ∨ y=5 ∨
      y=9 ∨ y=10 ∨ y=14 ∨ y=15)) :
    (c=9 ∧ k=1) ∨ (c=10 ∧ k=0) ∨ (c=11 ∧ k=1) ∨
      c=12 ∨ c=14 ∨ c=16 ∨ (c=17 ∧ k=0) ∨ (c=18 ∧ k=1) := by
  have cc : c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨
      c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 := by omega
  have kc : k=0 ∨ k=1 := by omega
  have rc : r=0 ∨ r=1 := by omega
  rcases cc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases kc with rfl|rfl <;> rcases rc with rfl|rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hx
  all_goals subst x
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
  all_goals subst y
  all_goals omega

private theorem fourth53_carry_options
    (d e k x y : Nat) (he : e≤1) (hk : k≤1)
    (hyLower : 9≤y) (hy13 : y≠13) (hy15 : y≠15)
    (hx : (d+1)%10+(d+e)%10=x)
    (hy : x%10+(6+(x+k)/10)%10=y) :
    (d=13 → e=1) ∧ (d=14 → e=0 ∧ k=1) ∧ (d=15 → e=1) := by
  have ec : e=0 ∨ e=1 := by omega
  have kc : k=0 ∨ k=1 := by omega
  constructor
  · intro hd
    rw [hd] at hx
    rcases ec with rfl|rfl <;> rcases kc with rfl|rfl
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hx
    all_goals subst x
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    all_goals omega
  · constructor
    · intro hd
      rw [hd] at hx
      rcases ec with rfl|rfl <;> rcases kc with rfl|rfl
      all_goals
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hx
      all_goals subst x
      all_goals
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
      all_goals constructor <;> omega
    · intro hd
      rw [hd] at hx
      rcases ec with rfl|rfl <;> rcases kc with rfl|rfl
      all_goals
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hx
      all_goals subst x
      all_goals
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
      all_goals omega

private theorem actual54_pair26_next_pair
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6) :
    coeff (R 55) 0=4 ∧ coeff (R 55) 1=8 := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have hk54 : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  have row54 := split_three (R 54) (hw (54 : Fin 228))
  rw [a54,b54] at row54
  change R 54=2::6::C 54::S 54 at row54
  have c54bound : C 54≤18 :=
    (h 54 (by decide)).1 (C 54) (by rw [row54]; simp)
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have out55 := high_three (tableFrame 54) 2 2 6 (C 54) 0 2 4
    (S 54) (R 55) rfl rfl (hw (55 : Fin 228)) edge54
  change
    highPairValue 2 2 0 ((6+(C 54+K 54)/10)/10)=coeff (R 55) 0 ∧
    highPairValue 2 6 0 ((C 54+K 54)/10)=coeff (R 55) 1 ∧
    highPairValue 6 (C 54) 0 (K 54)=C 55 at out55
  have q54bound : (C 54+K 54)/10≤1 := by omega
  have outer54 : (6+(C 54+K 54)/10)/10=0 := by omega
  have a55 : coeff (R 55) 0=4 := by
    simpa only [outer54,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.1.symm
  have b55 : coeff (R 55) 1=8 := by
    simpa only [highPairValue,outer54,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out55.2.1.symm
  exact ⟨a55,b55⟩

private theorem actual55_pair48_third_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a55 : coeff (R 55) 0=4) (b55 : coeff (R 55) 1=8)
    (q55 : (coeff (R 55) 2+
      exitCarry ((R 55).drop 3).reverse (tableFrame 55).highIn)/10=1) :
    let C := fun t : Nat => coeff (R t) 2
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    (C 55=9 ∧ K 55=1) ∨ (C 55=10 ∧ K 55=0) ∨
      (C 55=11 ∧ K 55=1) ∨ C 55=12 ∨ C 55=14 ∨ C 55=16 ∨
      (C 55=17 ∧ K 55=0) ∨ (C 55=18 ∧ K 55=1) := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  change (C 55+K 55)/10=1 at q55
  change (C 55=9 ∧ K 55=1) ∨ (C 55=10 ∧ K 55=0) ∨
    (C 55=11 ∧ K 55=1) ∨ C 55=12 ∨ C 55=14 ∨ C 55=16 ∨
    (C 55=17 ∧ K 55=0) ∨ (C 55=18 ∧ K 55=1)
  have hk55 : K 55≤1 := actual_suffix_bound R h (55 : Fin 228) 3
  have hk56 : K 56≤1 := actual_suffix_bound R h (56 : Fin 228) 3
  have row55 := split_three (R 55) (hw (55 : Fin 228))
  rw [a55,b55] at row55
  change R 55=4::8::C 55::S 55 at row55
  have c55bound : C 55≤18 :=
    (h 55 (by decide)).1 (C 55) (by rw [row55]; simp)
  have edge55 := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55
  rw [row55] at edge55
  have out56 := low_three (tableFrame 55) 4 4 8 (C 55) 0 4 8
    (S 55) (R 56) rfl rfl (hw (56 : Fin 228)) edge55
  change lowJointValue 4 8 0 ((C 55+K 55)/10)=
      (coeff (R 56) 0,coeff (R 56) 1) ∧
    lowJointValue 8 (C 55) 0 (K 55)=
      (coeff (R 56) 1,C 56) at out56
  have pair56 : (8,17)=(coeff (R 56) 0,coeff (R 56) 1) := by
    simpa only [q55,lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]
      using out56.1
  have a56 : coeff (R 56) 0=8 := (congrArg Prod.fst pair56).symm
  have b56 : coeff (R 56) 1=17 := (congrArg Prod.snd pair56).symm
  have third56 := congrArg Prod.snd out56.2
  change (C 55+(8+0)/10)%10+(C 55+K 55)%10=C 56 at third56
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at third56
  clear edge55 out56 pair56 row55

  have row56 := split_three (R 56) (hw (56 : Fin 228))
  rw [a56,b56] at row56
  change R 56=8::17::C 56::S 56 at row56
  have c56bound : C 56≤18 :=
    (h 56 (by decide)).1 (C 56) (by rw [row56]; simp)
  have edge56 := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at edge56
  rw [row56] at edge56
  have out57 := high_three (tableFrame 56) 8 8 17 (C 56) 0 8 16
    (S 56) (R 57) rfl rfl (hw (57 : Fin 228)) edge56
  change
    highPairValue 8 8 0 ((17+(C 56+K 56)/10)/10)=coeff (R 57) 0 ∧
    highPairValue 8 17 0 ((C 56+K 56)/10)=coeff (R 57) 1 ∧
    highPairValue 17 (C 56) 0 (K 56)=C 57 at out57
  have q56bound : (C 56+K 56)/10≤1 := by omega
  have outer56 : (17+(C 56+K 56)/10)/10=1 := by omega
  have a57 : coeff (R 57) 0=16 := by
    simpa only [outer56,highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out57.1.symm
  have b57 : coeff (R 57) 1=16 := by
    simpa only [highPairValue,outer56,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] using out57.2.1.symm
  have third57 := out57.2.2
  change (C 56+1)%10+(17+(C 56+K 56)/10)%10=C 57 at third57
  clear edge56 out57 row56
  have forbidden : ¬ (C 57=0 ∨ C 57=1 ∨ C 57=4 ∨ C 57=5 ∨
      C 57=9 ∨ C 57=10 ∨ C 57=14 ∨ C 57=15) := by
    intro bad
    exact N76RightPhaseFiftySevenPrefix1616ThirdCut.right228_phase57_prefix1616_third_eight_values_impossible R h hw a57 b57 bad
  exact third55_options (C 55) (K 55) (K 56) (C 56) (C 57)
    c55bound hk55 hk56 q55 third56 third57 forbidden

/-- The original49 branch retains only these actual late third/fourth carry cases. -/
theorem right228_phase49_prefix8149_late_fourth_carry_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) :
    let C := fun t : Nat => coeff (R t) 2
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    ((C 55=9 ∧ K 55=1) ∨ (C 55=10 ∧ K 55=0) ∨
      (C 55=11 ∧ K 55=1) ∨ C 55=12 ∨ C 55=14 ∨ C 55=16 ∨
      (C 55=17 ∧ K 55=0) ∨ (C 55=18 ∧ K 55=1)) ∧
    (D 53=13 → E 53=1) ∧
    (D 53=14 → E 53=0 ∧ K 54=1) ∧
    (D 53=15 → E 53=1) := by
  let C := fun t : Nat => coeff (R t) 2
  let D := fun t : Nat => coeff (R t) 3
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
  change
    ((C 55=9 ∧ K 55=1) ∨ (C 55=10 ∧ K 55=0) ∨
      (C 55=11 ∧ K 55=1) ∨ C 55=12 ∨ C 55=14 ∨ C 55=16 ∨
      (C 55=17 ∧ K 55=0) ∨ (C 55=18 ∧ K 55=1)) ∧
    (D 53=13 → E 53=1) ∧
    (D 53=14 → E 53=0 ∧ K 54=1) ∧
    (D 53=15 → E 53=1)
  rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
    ⟨_,_,_,_,_,⟨a54,b54⟩,_,_⟩
  rcases N76RightPhaseFortyNinePrefix8149FourthOptions.right228_phase49_prefix8149_fourth_options R h hw a49 b49 c49 with
    ⟨_,_,_,_,⟨q55,c55lower⟩,_,⟨c54eq,third55⟩,_⟩
  change (C 55+K 55)/10=1 at q55
  change 9≤C 55 at c55lower
  change (D 53+1)%10+(D 53+E 53)%10=C 54 at c54eq
  change C 54%10+(6+(C 54+K 54)/10)%10=C 55 at third55
  obtain ⟨a55,b55⟩ := actual54_pair26_next_pair R h hw a54 b54
  have options := actual55_pair48_third_options R h hw a55 b55 q55
  change
    (C 55=9 ∧ K 55=1) ∨ (C 55=10 ∧ K 55=0) ∨
      (C 55=11 ∧ K 55=1) ∨ C 55=12 ∨ C 55=14 ∨ C 55=16 ∨
      (C 55=17 ∧ K 55=0) ∨ (C 55=18 ∧ K 55=1) at options
  have not13 : C 55≠13 := by omega
  have not15 : C 55≠15 := by omega
  have he53 : E 53≤1 := actual_suffix_bound R h (53 : Fin 228) 4
  have hk54 : K 54≤1 := actual_suffix_bound R h (54 : Fin 228) 3
  exact ⟨options,fourth53_carry_options (D 53) (E 53) (K 54) (C 54) (C 55)
    he53 hk54 c55lower not13 not15 c54eq third55⟩

end N76RightPhaseFortyNineFourthLateCarryOptions

#print axioms N76RightPhaseFortyNineFourthLateCarryOptions.right228_phase49_prefix8149_late_fourth_carry_options
