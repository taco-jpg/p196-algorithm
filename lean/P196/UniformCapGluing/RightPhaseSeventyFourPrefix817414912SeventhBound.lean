import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original74 six-cell prefix and actual75/76 reverse exits force
a correlated seventh/eighth strip. Width8 is derived from two successive
nonempty suffixes at original75 high inlet0; no width increase is inferred
from original76 high inlet1. Existing width transport and the copied
double-one scalar classification receive zero repeated credit.
-/
namespace N76RightPhaseSeventyFourPrefix817414912SeventhBound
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

private theorem split_seven (V : List Nat) (hv : 7≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::
      coeff V 5::coeff V 6::V.drop 7 := by
  match V with
  | a::b::c::d::e::f::g::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv
  | [_,_,_,_,_,_] => simp at hv

private theorem split_eight (V : List Nat) (hv : 8≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::
      coeff V 5::coeff V 6::coeff V 7::V.drop 8 := by
  match V with
  | a::b::c::d::e::f::g::j::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv
  | [_,_,_,_,_,_] => simp at hv
  | [_,_,_,_,_,_,_] => simp at hv

private theorem suffix_one_width (V : List Nat) (n : Nat)
    (one : exitCarry (V.drop n).reverse 0=1) : n+1≤V.length := by
  apply Classical.byContradiction
  intro hn
  have empty : V.drop n=[] := List.drop_eq_nil_of_le (by omega)
  rw [empty] at one
  change (0 : Nat)=1 at one
  exact (by decide : (0 : Nat)≠1) one

private theorem seventh_exit (V : List Nat) (hv : 7≤V.length) (i : Nat) :
    exitCarry (V.drop 6).reverse i=
      (coeff V 6+exitCarry (V.drop 7).reverse i)/10 := by
  rw [split_seven V hv]
  exact reverse_exit _ _ _

private theorem eighth_exit (V : List Nat) (hv : 8≤V.length) (i : Nat) :
    exitCarry (V.drop 7).reverse i=
      (coeff V 7+exitCarry (V.drop 8).reverse i)/10 := by
  rw [split_eight V hv]
  exact reverse_exit _ _ _

private theorem padded_index_bound
    (u n : Nat) (V : List Nat) (hv : n≤V.length) :
    n+1<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem phase74_take_eight (T : List Nat) (L : Nat)
    (bound : exitCarry T.reverse 1≤1) :
    (window (8::8::8::17::4::14::9::12::T) 0 1 [L] [8] []).take 8 =
      [16,16,16,16,12,9,5,3] := by
  have cases : exitCarry T.reverse 1=0 ∨ exitCarry T.reverse 1=1 := by omega
  rcases cases with hi|hi
  all_goals
    simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,reverse_exit,
      List.take_succ_cons,List.take_zero,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hi]

private theorem high74_seventh_bound_cases
    (a j y : Nat) (ha : a≤18) (hj : j≤1)
    (step : highPairValue 12 a 1 j=y) :
    y≤12 ∧ (y=9 → (a=6 ∧ (a+j)/10=0) ∨ (a=15 ∧ (a+j)/10=1)) := by
  have qb : (a+j)/10≤1 := by omega
  have qs : (a+j)/10=0 ∨ (a+j)/10=1 := by omega
  have rem : (a+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt (a+1) (by decide))
  have balance := Nat.mod_add_div (a+1) 10
  rcases qs with hq|hq
  · simp only [highPairValue,hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at step
    constructor
    · omega
    · intro hy
      have a6 : a=6 := by omega
      exact Or.inl ⟨a6,hq⟩
  · simp only [highPairValue,hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at step
    constructor
    · omega
    · intro hy
      have a15 : a=15 := by omega
      exact Or.inr ⟨a15,hq⟩

private theorem small_double_one_nine
    (a i : Nat) (ha : a≤12) (hi : i≤1)
    (qa : (a+i)/10=1) (step : a%10+(a+i)%10=9) :
    a=9 ∧ i=1 := by
  have alo : 9≤a := by omega
  by_cases a9 : a=9
  · exact ⟨a9,by omega⟩
  · have a10 : 10≤a := by omega
    have q : a/10=1 := by omega
    have ra := Nat.mod_add_div a 10
    have rai := Nat.mod_add_div (a+i) 10
    rw [q] at ra
    rw [qa] at rai
    omega

private theorem high74_eighth_bound
    (a q j z : Nat) (cases : a=6 ∨ a=15) (hq : q≤18) (hj : j≤1)
    (step : highPairValue a q 1 j=z) : z≤16 := by
  have qb : (q+j)/10≤1 := by omega
  have qs : (q+j)/10=0 ∨ (q+j)/10=1 := by omega
  have r0 : q%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt q (by decide))
  have r1 : (q+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt (q+1) (by decide))
  rcases cases with ha|ha <;> rcases qs with hdiv|hdiv <;>
    simp only [highPairValue,ha,hdiv,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] at step <;> omega

private theorem bounded_double_one_output
    (a b i j : Nat) (ha : a≤16) (hi : i≤1) (hj : j≤1)
    (qa : (a+i)/10=1) (qb : (b+j)/10=1)
    (step : a%10+(a+i)%10=b) :
    9≤b ∧ b≤13 ∧
      ((a=9 ∧ i=1 ∧ b=9) ∨ (a=14 ∧ i=1 ∧ b=9) ∨
        (15≤a ∧ a≤16 ∧ b+20=2*a+i ∧ 10≤b ∧ b≤13)) := by
  have old := double_one_low_sixth a b i j
    (Nat.le_trans ha (by decide : 16≤18)) hi hj qa qb step
  rcases old with first|second|third
  · obtain ⟨a9,i1,_j1,b9⟩ := first
    exact ⟨by omega,by omega,Or.inl ⟨a9,i1,b9⟩⟩
  · obtain ⟨a14,i1,_j1,b9⟩ := second
    exact ⟨by omega,by omega,Or.inr (Or.inl ⟨a14,i1,b9⟩)⟩
  · obtain ⟨alo,_ahi,rel,blo,_bhi⟩ := third
    have bhi : b≤13 := by omega
    exact ⟨by omega,bhi,Or.inr (Or.inr ⟨alo,ha,rel,blo,bhi⟩)⟩

private theorem phase74_prefix_six_of_window
    (T Z : List Nat) (L : Nat) (hz : 6≤Z.length)
    (bound : exitCarry T.reverse 1≤1)
    (whole : window (8::8::8::17::4::14::9::12::T) 0 1 [L] [8] [] =
      ([16,16]++Z)++[2]) :
    coeff Z 0=16 ∧ coeff Z 1=16 ∧ coeff Z 2=12 ∧
      coeff Z 3=9 ∧ coeff Z 4=5 ∧ coeff Z 5=3 := by
  have take := congrArg (fun W : List Nat => W.take 8) whole
  change (window (8::8::8::17::4::14::9::12::T) 0 1 [L] [8] []).take 8 =
    (([16,16]++Z)++[2]).take 8 at take
  rw [phase74_take_eight T L bound,split_six Z hz] at take
  simpa only [List.cons_append,List.nil_append,List.take_succ_cons,
    List.take_zero,List.cons.injEq,and_true,true_and] using take.symm

theorem right228_phase74_prefix817414912_extreme_seventh_bound
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw6 : ∀ p : Fin 228,6≤(R p).length)
    (a74 : coeff (R 74) 0=8) (b74 : coeff (R 74) 1=17)
    (c74 : coeff (R 74) 2=4) (d74 : coeff (R 74) 3=14)
    (f74 : coeff (R 74) 4=9) (x74 : coeff (R 74) 5=12)
    (oneI75 : exitCarry ((R 75).drop 6).reverse (tableFrame 75).highIn=1)
    (x76 : coeff (R 76) 5=9)
    (oneI76 : exitCarry ((R 76).drop 6).reverse (tableFrame 0).highIn=1) :
  let Y := fun t : Nat => coeff (R t) 6
  let Z := fun t : Nat => coeff (R t) 7
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  let J := fun t : Nat =>
    exitCarry ((R t).drop 7).reverse (tableFrame (t%76)).highIn
  let K := fun t : Nat =>
    exitCarry ((R t).drop 8).reverse (tableFrame (t%76)).highIn
  (∀ p : Fin 228,8≤(R p).length) ∧
    Y 75=9 ∧ J 75=1 ∧
    ((Y 74=6 ∧ I 74=0) ∨ (Y 74=15 ∧ I 74=1)) ∧
    Z 75≤16 ∧ 9≤Y 76 ∧ Y 76≤13 ∧
    ((Z 75=9 ∧ K 75=1 ∧ Y 76=9) ∨
     (Z 75=14 ∧ K 75=1 ∧ Y 76=9) ∨
     (15≤Z 75 ∧ Z 75≤16 ∧ Y 76+20=2*Z 75+K 75 ∧
       10≤Y 76 ∧ Y 76≤13)) := by
  let Y := fun t : Nat => coeff (R t) 6
  let Z := fun t : Nat => coeff (R t) 7
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  let J := fun t : Nat =>
    exitCarry ((R t).drop 7).reverse (tableFrame (t%76)).highIn
  let K := fun t : Nat =>
    exitCarry ((R t).drop 8).reverse (tableFrame (t%76)).highIn
  change (∀ p : Fin 228,8≤(R p).length) ∧
    Y 75=9 ∧ J 75=1 ∧
    ((Y 74=6 ∧ I 74=0) ∨ (Y 74=15 ∧ I 74=1)) ∧
    Z 75≤16 ∧ 9≤Y 76 ∧ Y 76≤13 ∧
    ((Z 75=9 ∧ K 75=1 ∧ Y 76=9) ∨
     (Z 75=14 ∧ K 75=1 ∧ Y 76=9) ∨
     (15≤Z 75 ∧ Z 75≤16 ∧ Y 76+20=2*Z 75+K 75 ∧
       10≤Y 76 ∧ Y 76≤13))
  change I 75=1 at oneI75
  change I 76=1 at oneI76
  have width75 : 7≤(R 75).length :=
    suffix_one_width (R 75) 6 oneI75
  have hw7 : ∀ p : Fin 228,7≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase R 0 h
      (75 : Fin 228) 7 width75

  have row74six := split_six (R 74) (hw6 (74 : Fin 228))
  rw [a74,b74,c74,d74,f74,x74] at row74six
  have edge74six := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74six
  rw [row74six] at edge74six
  let T : List Nat := (R 74).drop 6
  let L : Nat := if exitCarry (8::8::8::17::4::14::9::12::T) 0=0 then 0 else 1
  have whole74 :
      window (8::8::8::17::4::14::9::12::T) 0 1 [L] [8] [] =
        ([16,16]++R 75)++[2] := by
    have whole := edge74six.2.2.1
    change window (8::8::8::17::4::14::9::12::T) 0 1
      (if exitCarry (8::8::8::17::4::14::9::12::T) 0=0 then [0] else [1])
      (if exitCarry (8::8::8::17::4::14::9::12::T).reverse 1=0 then [8] else [8])
      (if exitCarry (8::8::8::17::4::14::9::12::T) 0=0 then [] else []) =
        []++([16,16]++R 75)++[2] at whole
    by_cases hl : exitCarry (8::8::8::17::4::14::9::12::T) 0=0 <;>
      by_cases hi : exitCarry (8::8::8::17::4::14::9::12::T).reverse 1=0
    all_goals simpa only [L,hl,hi,if_pos,if_neg,List.nil_append] using whole
  have i74b : I 74≤1 := actual_suffix_bound R h (74 : Fin 228) 6
  obtain ⟨a75,b75,c75,d75,f75,x75⟩ :=
    phase74_prefix_six_of_window T (R 75) L (hw6 (75 : Fin 228)) i74b whole74
  clear row74six edge74six whole74

  have row74seven := split_seven (R 74) (hw7 (74 : Fin 228))
  rw [a74,b74,c74,d74,f74,x74] at row74seven
  change R 74=8::17::4::14::9::12::Y 74::(R 74).drop 7 at row74seven
  have y74b : Y 74≤18 := by
    have hm : Y 74∈R 74 := by rw [row74seven]; simp
    exact (h 74 (by decide)).1 _ (by simp [hm])
  have edge74seven := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74seven
  rw [row74seven] at edge74seven
  have seventh75 := actual_high_value (tableFrame 74) [8,8,8,17,4,14,9]
    ((R 74).drop 7) ([16,16]++R 75) 12 (Y 74) 0 8 16 8 rfl rfl
    (padded_index_bound 16 7 (R 75) (hw7 (75 : Fin 228))) edge74seven
  change highPairValue 12 (Y 74) 1 (J 74)=Y 75 at seventh75
  have j74b : J 74≤1 := actual_suffix_bound R h (74 : Fin 228) 7
  obtain ⟨y75b,y74cases⟩ :=
    high74_seventh_bound_cases (Y 74) (J 74) (Y 75) y74b j74b seventh75
  clear row74seven edge74seven seventh75

  have row75seven := split_seven (R 75) (hw7 (75 : Fin 228))
  rw [a75,b75,c75,d75,f75,x75] at row75seven
  change R 75=16::16::12::9::5::3::Y 75::(R 75).drop 7 at row75seven
  have edge75seven := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75seven
  rw [row75seven] at edge75seven
  have sixth76 := congrArg Prod.snd
    (actual_low_value (tableFrame 75) [16,16,16,16,12,9,5]
      ((R 75).drop 7) ([14,14]++R 76) 3 (Y 75) 1 7 14 6 rfl rfl
      (padded_index_bound 14 6 (R 76) (hw6 (76 : Fin 228))) edge75seven)
  change Y 75%10+(Y 75+J 75)%10=coeff (R 76) 5 at sixth76
  rw [x76] at sixth76
  have rel75 : I 75=(Y 75+J 75)/10 :=
    seventh_exit (R 75) (hw7 (75 : Fin 228)) (tableFrame 75).highIn
  have q75 : (Y 75+J 75)/10=1 := rel75.symm.trans oneI75
  have j75b : J 75≤1 := actual_suffix_bound R h (75 : Fin 228) 7
  obtain ⟨y75,j75⟩ := small_double_one_nine (Y 75) (J 75) y75b j75b q75 sixth76
  clear row75seven edge75seven sixth76
  have rel74 : I 74=(Y 74+J 74)/10 :=
    seventh_exit (R 74) (hw7 (74 : Fin 228)) (tableFrame 74).highIn
  have selected74 : (Y 74=6 ∧ I 74=0) ∨ (Y 74=15 ∧ I 74=1) := by
    rcases y74cases y75 with first|second
    · exact Or.inl ⟨first.1,rel74.trans first.2⟩
    · exact Or.inr ⟨second.1,rel74.trans second.2⟩
  have y74simple : Y 74=6 ∨ Y 74=15 := by
    rcases selected74 with first|second
    · exact Or.inl first.1
    · exact Or.inr second.1
  have width75eight : 8≤(R 75).length :=
    suffix_one_width (R 75) 7 j75
  have hw8 : ∀ p : Fin 228,8≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase R 0 h
      (75 : Fin 228) 8 width75eight

  have row74eight := split_eight (R 74) (hw8 (74 : Fin 228))
  rw [a74,b74,c74,d74,f74,x74] at row74eight
  change R 74=8::17::4::14::9::12::Y 74::Z 74::(R 74).drop 8 at row74eight
  have z74b : Z 74≤18 := by
    have hm : Z 74∈R 74 := by rw [row74eight]; simp
    exact (h 74 (by decide)).1 _ (by simp [hm])
  have edge74eight := h 74 (by decide)
  change Accept (rightFrame (tableFrame 74) 0 8 16)
    ([8,8]++R 74) ([16,16]++R 75) at edge74eight
  rw [row74eight] at edge74eight
  have eighth75 := actual_high_value (tableFrame 74) [8,8,8,17,4,14,9,12]
    ((R 74).drop 8) ([16,16]++R 75) (Y 74) (Z 74) 0 8 16 9 rfl rfl
    (padded_index_bound 16 8 (R 75) (hw8 (75 : Fin 228))) edge74eight
  change highPairValue (Y 74) (Z 74) 1 (K 74)=Z 75 at eighth75
  have k74b : K 74≤1 := actual_suffix_bound R h (74 : Fin 228) 8
  have z75b : Z 75≤16 :=
    high74_eighth_bound (Y 74) (Z 74) (K 74) (Z 75) y74simple z74b k74b eighth75
  clear row74eight edge74eight eighth75

  have row75eight := split_eight (R 75) (hw8 (75 : Fin 228))
  rw [a75,b75,c75,d75,f75,x75] at row75eight
  change R 75=16::16::12::9::5::3::Y 75::Z 75::(R 75).drop 8 at row75eight
  rw [y75] at row75eight
  have edge75eight := h 75 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 7 14)
    ([16,16]++R 75) ([14,14]++R 76) at edge75eight
  rw [row75eight] at edge75eight
  have seventh76 := congrArg Prod.snd
    (actual_low_value (tableFrame 75) [16,16,16,16,12,9,5,3]
      ((R 75).drop 8) ([14,14]++R 76) 9 (Z 75) 1 7 14 7 rfl rfl
      (padded_index_bound 14 7 (R 76) (hw7 (76 : Fin 228))) edge75eight)
  change Z 75%10+(Z 75+K 75)%10=Y 76 at seventh76
  have rel75eight : J 75=(Z 75+K 75)/10 :=
    eighth_exit (R 75) (hw8 (75 : Fin 228)) (tableFrame 75).highIn
  have q75eight : (Z 75+K 75)/10=1 := rel75eight.symm.trans j75
  have rel76 : I 76=(Y 76+J 76)/10 :=
    seventh_exit (R 76) (hw7 (76 : Fin 228)) (tableFrame 0).highIn
  have q76 : (Y 76+J 76)/10=1 := rel76.symm.trans oneI76
  have k75b : K 75≤1 := actual_suffix_bound R h (75 : Fin 228) 8
  have j76b : J 76≤1 := actual_suffix_bound R h (76 : Fin 228) 7
  obtain ⟨y76lo,y76hi,lastcases⟩ := bounded_double_one_output
    (Z 75) (Y 76) (K 75) (J 76) z75b k75b j76b q75eight q76 seventh76
  exact ⟨hw8,y75,j75,selected74,z75b,y76lo,y76hi,lastcases⟩

end N76RightPhaseSeventyFourPrefix817414912SeventhBound
#print axioms N76RightPhaseSeventyFourPrefix817414912SeventhBound.right228_phase74_prefix817414912_extreme_seventh_bound
