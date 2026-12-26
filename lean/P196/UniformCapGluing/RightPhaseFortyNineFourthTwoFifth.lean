import P196.UniformCapGluing.RightPhaseFortyNinePrefix8149FourthOptions

/-!
Source-only continuation of the actual phase49[8,14,9] branch.
If its phase50 fourth coefficient is 2, the genuine phase49 fourth
coefficient is 0 and the phase49 fifth coefficient belongs to
{9,13,14,18}. All reverse exits remain attached to their physical
suffixes. Width at least five is derived at phases49,50,51.
This necessary restriction does not exclude the complete branch.
-/
namespace N76RightPhaseFortyNineFourthTwoFifth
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem low49_fourth_two
    (d e : Nat) (he : e≤1) (small : d+e≤9)
    (row : (d+1)%10+(d+e)%10=2) : d=0 ∧ e=1 := by
  by_cases nine : d=9
  · have zero : e=0 := by omega
    simp only [nine,zero,Nat.reduceAdd,Nat.reduceMod] at row <;> omega
  · have left : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
    have right : (d+e)%10=d+e := Nat.mod_eq_of_lt (by omega)
    rw [left,right] at row
    constructor <;> omega

private theorem fifth_options
    (a b c ga gb gc : Nat)
    (ha : a≤18) (hga : ga≤1) (hgb : gb≤1) (hgc : gc≤1)
    (oneA : (a+ga)/10=1) (oneC : (c+gc)/10=1)
    (rowB : b=a%10+(a+ga)%10)
    (rowC : c=b%10+2+(b+gb)/10) :
    a=9 ∨ a=13 ∨ a=14 ∨ a=18 := by
  have lower : 9≤a := by omega
  by_cases permitted : a=9 ∨ a=13 ∨ a=14 ∨ a=18
  · exact permitted
  · have choices : a=10 ∨ a=11 ∨ a=12 ∨ a=15 ∨ a=16 ∨ a=17 := by omega
    have gac : ga=0 ∨ ga=1 := by omega
    have gbc : gb=0 ∨ gb=1 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases gac with rfl|rfl <;> rcases gbc with rfl|rfl
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceMod] at rowB
      subst b
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at rowC
      subst c
      omega

/-- A phase50 fourth coefficient of two forces a narrow actual fifth column. -/
theorem right228_phase49_prefix8149_fourth_two_fifth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d50two : coeff (R 50) 3=2) :
    let F := fun t : Nat => coeff (R t) 4
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame t).highIn
    (coeff (R 49) 3=0 ∧ E 49=1 ∧ E 51=1) ∧
    (F 49=9 ∨ F 49=13 ∨ F 49=14 ∨ F 49=18) ∧
    (5≤(R 49).length ∧ 5≤(R 50).length ∧ 5≤(R 51).length) ∧
    (F 50=F 49%10+(F 49+G 49)%10 ∧
      F 51=F 50%10+2+E 50) ∧
    (E 49=(F 49+G 49)/10 ∧
      E 50=(F 50+G 50)/10 ∧ E 51=(F 51+G 51)/10) := by
  let D := fun t : Nat => coeff (R t) 3
  let F := fun t : Nat => coeff (R t) 4
  let S := fun t : Nat => (R t).drop 4
  let T := fun t : Nat => (R t).drop 5
  let E := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  let G := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  have finer := N76RightPhaseFortyNinePrefix8149FourthOptions.
    right228_phase49_prefix8149_fourth_options R h hw a49 b49 c49
  have one51 : E 51=1 := finer.2.1 d50two
  clear finer
  rcases N76RightPhaseFortyNinePrefix8149One51One53.
      right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
    ⟨⟨zero49,_zero50,_one51,_one53⟩,
      ⟨a50,b50,c50⟩,⟨a51,b51,c51⟩,_row52,_row53,_row54,
      ⟨_positive,_upper,d51eq⟩,⟨long49,long50,long51⟩⟩
  have eleven51 : coeff (R 51) 3=11 := by
    simpa only [d50two,Nat.reduceAdd] using d51eq
  have he49 : E 49≤1 := actual_suffix_bound R h (49 : Fin 228) 4
  have he50 : E 50≤1 := actual_suffix_bound R h (50 : Fin 228) 4
  have row49four := split_four (R 49) long49
  rw [a49,b49,c49] at row49four
  change R 49=8::14::9::D 49::S 49 at row49four
  have row50four := split_four (R 50) long50
  rw [a50,b50,c50,d50two] at row50four
  change R 50=17::8::9::2::S 50 at row50four
  have row51four := split_four (R 51) long51
  rw [a51,b51,c51,eleven51] at row51four
  change R 51=16::16::17::11::S 51 at row51four

  have zero49four : (D 49+E 49)/10=0 := by
    rw [row49four] at zero49
    change exitCarry (D 49::S 49).reverse 0=0 at zero49
    rw [reverse_exit] at zero49
    exact zero49
  have d49small : D 49+E 49≤9 := by omega
  have edge49 := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49
  rw [row49four] at edge49
  have target50four : 5<([8,8]++R (50 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth50 := actual_low_value (tableFrame 49) [4,4,8,14] (S 49)
    ([8,8]++R 50) 9 (D 49) 0 4 8 4 rfl rfl target50four edge49
  have d50row := congrArg Prod.snd fourth50
  change (D 49+1)%10+(D 49+E 49)%10=coeff (R 50) 3 at d50row
  rw [d50two] at d50row
  obtain ⟨zeroD49,one49⟩ :=
    low49_fourth_two (D 49) (E 49) he49 d49small d50row
  rw [zeroD49] at row49four
  clear edge49 fourth50 d50row zero49four d49small

  have long49five : 5≤(R (49 : Nat)).length := by
    cases tail : S 49 with
    | nil =>
      have bad := one49
      change exitCarry (S 49).reverse 0=1 at bad
      rw [tail] at bad
      change 0=1 at bad
      omega
    | cons a U =>
      rw [row49four,tail]
      simp only [List.length_cons]
      omega
  have long51five : 5≤(R (51 : Nat)).length := by
    cases tail : S 51 with
    | nil =>
      have bad := one51
      change exitCarry (S 51).reverse 0=1 at bad
      rw [tail] at bad
      change 0=1 at bad
      omega
    | cons a U =>
      rw [row51four,tail]
      simp only [List.length_cons]
      omega
  have long50five : 5≤(R (50 : Nat)).length := by
    cases tail : S 50 with
    | nil =>
      have edge50 := h 50 (by decide)
      change Accept (rightFrame (tableFrame 50) 0 8 16)
        ([8,8]++R 50) ([16,16]++R 51) at edge50
      have whole := edge50.2.2.1
      rw [row50four,tail] at whole
      change [16,16,16,16,17,11,3]=([16,16]++R 51)++[2] at whole
      have lengths := congrArg List.length whole
      simp only [List.length_append,List.length_cons,List.length_nil] at lengths
      omega
    | cons a U =>
      rw [row50four,tail]
      simp only [List.length_cons]
      omega
  clear row49four row50four row51four

  have row49five := split_five (R 49) long49five
  rw [a49,b49,c49] at row49five
  change R 49=8::14::9::D 49::F 49::T 49 at row49five
  rw [zeroD49] at row49five
  have row50five := split_five (R 50) long50five
  rw [a50,b50,c50,d50two] at row50five
  change R 50=17::8::9::2::F 50::T 50 at row50five
  have row51five := split_five (R 51) long51five
  rw [a51,b51,c51,eleven51] at row51five
  change R 51=16::16::17::11::F 51::T 51 at row51five
  have tail49 : S 49=F 49::T 49 := by
    change (R 49).drop 4=F 49::T 49
    rw [row49five] <;> rfl
  have tail50 : S 50=F 50::T 50 := by
    change (R 50).drop 4=F 50::T 50
    rw [row50five] <;> rfl
  have tail51 : S 51=F 51::T 51 := by
    change (R 51).drop 4=F 51::T 51
    rw [row51five] <;> rfl
  have e49eq : E 49=(F 49+G 49)/10 := by
    change exitCarry (S 49).reverse 0=
      (F 49+exitCarry (T 49).reverse 0)/10
    rw [tail49,reverse_exit]
  have e50eq : E 50=(F 50+G 50)/10 := by
    change exitCarry (S 50).reverse 1=
      (F 50+exitCarry (T 50).reverse 1)/10
    rw [tail50,reverse_exit]
  have e51eq : E 51=(F 51+G 51)/10 := by
    change exitCarry (S 51).reverse 0=
      (F 51+exitCarry (T 51).reverse 0)/10
    rw [tail51,reverse_exit]
  have hg49 : G 49≤1 := actual_suffix_bound R h (49 : Fin 228) 5
  have hg50 : G 50≤1 := actual_suffix_bound R h (50 : Fin 228) 5
  have hg51 : G 51≤1 := actual_suffix_bound R h (51 : Fin 228) 5
  have f49bound : F 49≤18 :=
    (h 49 (by decide)).1 (F 49) (by rw [row49five]; simp)

  have edge49five := h 49 (by decide)
  change Accept (rightFrame (tableFrame 49) 0 4 8)
    ([4,4]++R 49) ([8,8]++R 50) at edge49five
  rw [row49five] at edge49five
  have target50five : 6<([8,8]++R (50 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fifth50 := actual_low_value (tableFrame 49) [4,4,8,14,9] (T 49)
    ([8,8]++R 50) 0 (F 49) 0 4 8 5 rfl rfl target50five edge49five
  have f50row := congrArg Prod.snd fifth50
  change (F 49+(0+1)/10)%10+(F 49+G 49)%10=F 50 at f50row
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at f50row
  clear edge49five fifth50

  have edge50five := h 50 (by decide)
  change Accept (rightFrame (tableFrame 50) 0 8 16)
    ([8,8]++R 50) ([16,16]++R 51) at edge50five
  rw [row50five] at edge50five
  have target51five : 6<([16,16]++R (51 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fifth51 := actual_high_value (tableFrame 50) [8,8,17,8,9] (T 50)
    ([16,16]++R 51) 2 (F 50) 0 8 16 6 rfl rfl target51five edge50five
  change (F 50+(2+0)/10)%10+(2+(F 50+G 50)/10)%10=F 51 at fifth51
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at fifth51
  rw [← e50eq] at fifth51
  have small50 : (2+E 50)%10=2+E 50 := Nat.mod_eq_of_lt (by omega)
  rw [small50] at fifth51
  have f51row : F 51=F 50%10+2+E 50 := by omega
  have options := fifth_options (F 49) (F 50) (F 51) (G 49) (G 50) (G 51)
    f49bound hg49 hg50 hg51 (e49eq.symm.trans one49)
    (e51eq.symm.trans one51) f50row.symm (by rw [← e50eq]; exact f51row)
  exact ⟨⟨zeroD49,one49,one51⟩,options,
    ⟨long49five,long50five,long51five⟩,⟨f50row.symm,f51row⟩,
    ⟨e49eq,e50eq,e51eq⟩⟩

end N76RightPhaseFortyNineFourthTwoFifth

#print axioms N76RightPhaseFortyNineFourthTwoFifth.right228_phase49_prefix8149_fourth_two_fifth_options
