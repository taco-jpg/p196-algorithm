import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual original77 fifth-nine strip with both actual drop5 exits1
forces a correlated sixth selection, including sixth78 between9 and17.
The original76 prefix145911 with fifth76 equal7 or16 additionally bounds
sixth77 by17. Together the displayed actual-row hypotheses bound sixth78
by15, retaining the correlated equality case at sixth77=17. Width6 is derived from the original77 reverse exit1 at highIn0.
These original76/77 physical projections are independent of the pending
C3 correction and any later phase84 classification. Exact routine copies
and existing width transport receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventySevenFifthNineSixthSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
open N76RightLowJointProjection N76RightLowPairProjection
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

private theorem split_six (V : List Nat) (hv : 6≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::V.drop 6 := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem padded_six_bound
    (u : Nat) (V : List Nat) (hw : 6≤V.length) :
    7<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem sixth_exit (V : List Nat) (hv : 6≤V.length) (hi : Nat) :
    exitCarry (V.drop 5).reverse hi=
      (coeff V 5+exitCarry (V.drop 6).reverse hi)/10 := by
  have tail : V.drop 5=coeff V 5::V.drop 6 := by
    rw [split_six V hv]
    rfl
  rw [tail,reverse_exit]

private theorem double_one_low_sixth
    (a b i j : Nat) (ha : a≤18) (hi : i≤1) (hj : j≤1)
    (qa : (a+i)/10=1) (qb : (b+j)/10=1)
    (step : a%10+(a+i)%10=b) :
    (a=9 ∧ i=1 ∧ j=1 ∧ b=9) ∨
    (a=14 ∧ i=1 ∧ j=1 ∧ b=9) ∨
    (15≤a ∧ a≤18 ∧ b+20=2*a+i ∧ 10≤b ∧ b≤17) := by
  have alo : 9≤a := by omega
  have blo : 9≤b := by omega
  by_cases a9 : a=9
  · have i1 : i=1 := by omega
    have b9 : b=9 := by
      rw [a9,i1] at step
      simpa only [Nat.reduceAdd,Nat.reduceMod] using step.symm
    have j1 : j=1 := by omega
    exact Or.inl ⟨a9,i1,j1,b9⟩
  · have a10 : 10≤a := by omega
    have q : a/10=1 := by omega
    have ra := Nat.mod_add_div a 10
    have rai := Nat.mod_add_div (a+i) 10
    rw [q] at ra
    rw [qa] at rai
    have relation : b+20=2*a+i := by omega
    have a14 : 14≤a := by omega
    by_cases aeq14 : a=14
    · have i1 : i=1 := by omega
      have b9 : b=9 := by omega
      have j1 : j=1 := by omega
      exact Or.inr (Or.inl ⟨aeq14,i1,j1,b9⟩)
    · exact Or.inr (Or.inr ⟨by omega,ha,relation,by omega,by omega⟩)

private theorem high76_seven_sixteen_sixth_bound
    (f x i y : Nat) (hx : x≤18) (hi : i≤1)
    (hf : f=7 ∨ f=16)
    (sixth : highPairValue f x 1 i=y) :
    y≤17 ∧ (y=17 → f=7 ∧ x=9 ∧ i=1) := by
  have qb : (x+i)/10≤1 := by omega
  have qs : (x+i)/10=0 ∨ (x+i)/10=1 := by omega
  have r0 : x%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt x (by decide))
  have r1 : (x+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt (x+1) (by decide))
  have qx : x/10≤1 := by omega
  have balance := Nat.mod_add_div x 10
  rcases hf with hf|hf <;> rcases qs with hq|hq <;>
    rw [hf] at sixth <;>
    simp only [highPairValue] at sixth <;>
    rw [hq] at sixth <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      at sixth <;> constructor
  all_goals first | omega | (intro hy; omega)

theorem right228_phase77_prefix10101519_double_one_sixth_selection
    (R : Nat → List Nat) (h : Right228 R 0)
    (a77 : coeff (R 77) 0=10) (b77 : coeff (R 77) 1=10)
    (c77 : coeff (R 77) 2=15) (d77 : coeff (R 77) 3=1)
    (f77 : coeff (R 77) 4=9)
    (g77 : exitCarry ((R 77).drop 5).reverse (tableFrame 1).highIn=1)
    (g78 : exitCarry ((R 78).drop 5).reverse (tableFrame 2).highIn=1) :
  let X := fun t : Nat => coeff (R t) 5
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  (∀ p : Fin 228,6≤(R p).length) ∧ 9≤X 78 ∧ X 78≤17 ∧
    ((X 77=9 ∧ I 77=1 ∧ I 78=1 ∧ X 78=9) ∨
      (X 77=14 ∧ I 77=1 ∧ I 78=1 ∧ X 78=9) ∨
      (15≤X 77 ∧ X 77≤18 ∧ X 78+20=2*X 77+I 77 ∧
        10≤X 78 ∧ X 78≤17)) := by
  let X := fun t : Nat => coeff (R t) 5
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  change (∀ p : Fin 228,6≤(R p).length) ∧ 9≤X 78 ∧ X 78≤17 ∧
    ((X 77=9 ∧ I 77=1 ∧ I 78=1 ∧ X 78=9) ∨
      (X 77=14 ∧ I 77=1 ∧ I 78=1 ∧ X 78=9) ∨
      (15≤X 77 ∧ X 77≤18 ∧ X 78+20=2*X 77+I 77 ∧
        10≤X 78 ∧ X 78≤17))
  have width77 : 6≤(R 77).length := by
    apply Classical.byContradiction
    intro hn
    have tail : (R 77).drop 5=[] := List.drop_eq_nil_iff.mpr (by omega)
    rw [tail] at g77
    change (0 : Nat)=1 at g77
    omega
  have hw6 : ∀ p : Fin 228,6≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase R 0 h
      (77 : Fin 228) 6 width77
  have i77b : I 77≤1 := actual_suffix_bound R h (77 : Fin 228) 6
  have i78b : I 78≤1 := actual_suffix_bound R h (78 : Fin 228) 6
  have x77b : X 77≤18 := by
    have member : coeff (R 77) 5 ∈ R 77 := by
      rw [split_six (R 77) width77]
      simp [coeff]
    exact (h 77 (by decide)).1 _ (by simp [X, member])
  have q77 : (X 77+I 77)/10=1 := by
    have he := sixth_exit (R 77) width77 (tableFrame 1).highIn
    change exitCarry ((R 77).drop 5).reverse (tableFrame 1).highIn=
      (X 77+I 77)/10 at he
    exact he.symm.trans g77
  have q78 : (X 78+I 78)/10=1 := by
    have he := sixth_exit (R 78) (hw6 (78 : Fin 228)) (tableFrame 2).highIn
    change exitCarry ((R 78).drop 5).reverse (tableFrame 2).highIn=
      (X 78+I 78)/10 at he
    exact he.symm.trans g78

  have row77 := split_six (R 77) width77
  rw [a77,b77,c77,d77,f77] at row77
  have edge77 := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77
  rw [row77] at edge77
  have out78 := actual_low_value (tableFrame 1) [10,10,10,10,15,1]
    ((R 77).drop 6) ([2,2]++R 78) 9 (X 77) 1 1 2 6 rfl rfl
    (padded_six_bound 2 (R 78) (hw6 (78 : Fin 228))) edge77
  change lowJointValue 9 (X 77) 0 (I 77)=
    (coeff (R 78) 4,X 78) at out78
  have step := congrArg Prod.snd out78
  change X 77%10+(X 77+I 77)%10=X 78 at step
  have selected := double_one_low_sixth (X 77) (X 78) (I 77) (I 78)
    x77b i77b i78b q77 q78 step
  have bounds : 9≤X 78 ∧ X 78≤17 := by
    rcases selected with hs|hs|hs
    · omega
    · omega
    · omega
  exact ⟨hw6,bounds.1,bounds.2,selected⟩

theorem right228_phase76_prefix145911_fifth7or16_sixth77_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw6 : ∀ p : Fin 228,6≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9) (d76 : coeff (R 76) 3=11)
    (f76 : coeff (R 76) 4=7 ∨ coeff (R 76) 4=16) :
  coeff (R 77) 5≤17 ∧
    (coeff (R 77) 5=17 → coeff (R 76) 4=7 ∧ coeff (R 76) 5=9 ∧
      exitCarry ((R 76).drop 6).reverse (tableFrame 0).highIn=1) := by
  let X := fun t : Nat => coeff (R t) 5
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  have i76b : I 76≤1 := actual_suffix_bound R h (76 : Fin 228) 6
  have x76b : X 76≤18 := by
    have member : coeff (R 76) 5 ∈ R 76 := by
      rw [split_six (R 76) (hw6 (76 : Fin 228))]
      simp [coeff]
    exact (h 76 (by decide)).1 _ (by simp [X, member])
  have row76 := split_six (R 76) (hw6 (76 : Fin 228))
  rw [a76,b76,c76,d76] at row76
  have edge76 := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76
  rw [row76] at edge76
  have sixth := actual_high_value (tableFrame 0) [14,14,14,5,9,11]
    ((R 76).drop 6) ([10,10]++R 77) (coeff (R 76) 4) (X 76)
    1 5 10 7 rfl rfl
    (padded_six_bound 10 (R 77) (hw6 (77 : Fin 228))) edge76
  change highPairValue (coeff (R 76) 4) (X 76) 1 (I 76)=
    coeff (R 77) 5 at sixth
  exact high76_seven_sixteen_sixth_bound
    (coeff (R 76) 4) (X 76) (I 76) (coeff (R 77) 5)
    x76b i76b f76 sixth

theorem right228_phase76_77_fifth_nine_sixth78_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=5)
    (c76 : coeff (R 76) 2=9) (d76 : coeff (R 76) 3=11)
    (f76 : coeff (R 76) 4=7 ∨ coeff (R 76) 4=16)
    (a77 : coeff (R 77) 0=10) (b77 : coeff (R 77) 1=10)
    (c77 : coeff (R 77) 2=15) (d77 : coeff (R 77) 3=1)
    (f77 : coeff (R 77) 4=9)
    (g77 : exitCarry ((R 77).drop 5).reverse (tableFrame 1).highIn=1)
    (g78 : exitCarry ((R 78).drop 5).reverse (tableFrame 2).highIn=1) :
  let X := fun t : Nat => coeff (R t) 5
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  (∀ p : Fin 228,6≤(R p).length) ∧ X 77≤17 ∧ 9≤X 78 ∧ X 78≤15 ∧
    (14≤X 78 → coeff (R 76) 4=7 ∧ X 76=9 ∧ I 76=1 ∧
      X 77=17 ∧ X 78=14+I 77) := by
  let X := fun t : Nat => coeff (R t) 5
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  change (∀ p : Fin 228,6≤(R p).length) ∧ X 77≤17 ∧ 9≤X 78 ∧ X 78≤15 ∧
    (14≤X 78 → coeff (R 76) 4=7 ∧ X 76=9 ∧ I 76=1 ∧
      X 77=17 ∧ X 78=14+I 77)
  obtain ⟨hw6,lower,_upper,selected⟩ :=
    right228_phase77_prefix10101519_double_one_sixth_selection
      R h a77 b77 c77 d77 f77 g77 g78
  change 9≤X 78 at lower
  change
    (X 77=9 ∧ I 77=1 ∧ I 78=1 ∧ X 78=9) ∨
    (X 77=14 ∧ I 77=1 ∧ I 78=1 ∧ X 78=9) ∨
    (15≤X 77 ∧ X 77≤18 ∧ X 78+20=2*X 77+I 77 ∧
      10≤X 78 ∧ X 78≤17) at selected
  have previous := right228_phase76_prefix145911_fifth7or16_sixth77_bound
    R h hw6 a76 b76 c76 d76 f76
  have bound77 : X 77≤17 := previous.1
  have i77b : I 77≤1 := actual_suffix_bound R h (77 : Fin 228) 6
  have upper78 : X 78≤15 := by
    rcases selected with hs|hs|hs
    · omega
    · omega
    · omega
  refine ⟨hw6,bound77,lower,upper78,?_⟩
  intro hlarge
  have equal77 : X 77=17 := by
    rcases selected with hs|hs|hs
    · omega
    · omega
    · omega
  obtain ⟨f76seven,x76nine,i76one⟩ := previous.2 equal77
  refine ⟨f76seven,x76nine,i76one,equal77,?_⟩
  rcases selected with hs|hs|hs
  · omega
  · omega
  · omega

#print axioms right228_phase77_prefix10101519_double_one_sixth_selection
#print axioms right228_phase76_prefix145911_fifth7or16_sixth77_bound
#print axioms right228_phase76_77_fifth_nine_sixth78_bound
end N76RightPhaseSeventySevenFifthNineSixthSelection
