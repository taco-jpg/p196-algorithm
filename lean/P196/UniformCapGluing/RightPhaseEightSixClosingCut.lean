import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection
import P196.UniformCapGluing.RightUniformHeadGuards
import P196.UniformCapGluing.RightWidthFour

/-!
UNCOMPILED source-only symbolic closing cut for the phase6 third6 branch.
Only accepted physical projections, HeadGuards and WidthFour are imported.
No rank table, ForwardZero, finite envelope, Check019, SixSuffix latch
theorem, or previously uncompiled module is imported.

The private support declarations below are exact, recorded extractions
from the reviewed Partition, SixBranch and Root22Closing proposals.
Their declaration bodies are preserved except the explicit trace-only
wrapper and local helper substitutions recorded in the source derivation.
Every extracted declaration is private in this distinct namespace.
The original sources and all12 joined17 endpoints remain unchanged.

The new calculation retains the same physical suffix on two adjacent
high226 equations, then uses the actual low227 closing edge. Minimum5
is derived from the original minimum4 premise and accepted WidthFour.
No fixed-width, additional cap, 196-entry or realizability premise occurs.
All new endpoints await actual compilation, axiom audit and replay.
-/
namespace N76RightPhaseEightSixClosingCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightLowPairProjection N76RightUniformHeadGuards N76RightWidthFour
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- A bounded carry is split before using it in a nested quotient. -/
private theorem carry_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  cases c with
  | zero => exact Or.inl rfl
  | succ c =>
      have hz : c=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hc)
      subst c
      exact Or.inr rfl

/- EXACT REUSED SUPPORT: six_common_physical_adapters -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/-- Keep the actual carry values instead of projecting to four choices. -/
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

private theorem actual_fourth_bounds
    (R : Nat → List Nat) (h : Right228 R 0)
    (t u v a q : Nat) (T : List Nat) (ht : t<228)
    (hw : R t=u::v::a::q::T) :
    q≤18 ∧ exitCarry T.reverse (tableFrame (t%76)).highIn≤1 := by
  have edge := h t ht
  have hq : q≤18 := edge.1 q (by simp [hw])
  have hb : bounded T.reverse := by
    intro x hx
    exact edge.1 x (by simp [hw,List.mem_reverse.mp hx])
  exact ⟨hq,exit_bound T.reverse (tableFrame (t%76)).highIn
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb⟩

/- EXACT REUSED SUPPORT: partition_symbolic_opening -/
private theorem coeff_lt (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) (j : Nat) : coeff (R t) j<19 := by
  have hb : bounded (R t) := by
    intro x hx
    exact (h t t.isLt).1 x (by simp [hx])
  unfold coeff
  cases he : (R t).drop j with
  | nil => simp
  | cons a T =>
    have hm : a∈(R t).drop j := by simp [he]
    have ha := hb a (List.mem_of_mem_drop hm)
    simp only [List.headD_cons]
    omega

private theorem high2_from_two (y : Nat) (h : HighPairAllowed 2 2 y) : y=4 := by
  simpa [HighPairAllowed,highPairOutputs,highPairValue] using h

private theorem low4_from_four (y : Nat) (h : LowJointAllowed 4 4 8 y) :
    y=8 ∨ y=9 := by
  simp only [LowJointAllowed,lowJointOutputs,List.mem_cons,List.not_mem_nil,or_false,
    lowJointValue,lowPairValue,Prod.mk.injEq] at h
  rcases h with h|h|h|h <;> omega

private theorem high8_early (x y : Nat) (hx : x=8 ∨ x=9)
    (h : HighPairAllowed 8 x y) : y=16 ∨ y=17 ∨ y=18 := by
  simp only [HighPairAllowed,highPairOutputs,List.mem_cons,List.not_mem_nil,or_false,
    highPairValue] at h
  rcases hx with hx|hx <;> rcases h with h|h|h|h <;> omega

private theorem high14_upper (x y : Nat) (hx : x≤18)
    (h : HighPairAllowed 14 x y) : y≤14 := by
  have b0 : x/10≤1 := by omega
  have b1 : (x+1)/10≤1 := by omega
  rcases carry_cases (x/10) b0 with c0|c0 <;>
    rcases carry_cases ((x+1)/10) b1 with c1|c1
  all_goals
    simp only [HighPairAllowed,highPairOutputs,List.mem_cons,List.not_mem_nil,or_false,
      highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,c0,c1,Nat.reduceMod] at h
    rcases h with h|h|h|h <;> omega

private theorem low10_bound (x y : Nat) (hx : x≤14)
    (h : LowJointAllowed 10 x 2 y) : y≤10 := by
  simp only [LowJointAllowed,lowJointOutputs,List.mem_cons,List.not_mem_nil,or_false,
    lowJointValue,lowPairValue,Prod.mk.injEq] at h
  rcases h with h|h|h|h <;> omega

private theorem low4_head17 (x : Nat) (hx : x≤18)
    (h : LowJointAllowed 4 x 8 17) : x=8 := by
  simp only [LowJointAllowed,lowJointOutputs,List.mem_cons,List.not_mem_nil,or_false,
    lowJointValue,lowPairValue,Prod.mk.injEq] at h
  rcases h with h|h|h|h <;> omega

private theorem high2_to_eight (x : Nat) (hx : x≤10)
    (h : HighPairAllowed 2 x 8) : x=6 := by
  have b0 : x/10≤1 := by omega
  have b1 : (x+1)/10≤1 := by omega
  rcases carry_cases (x/10) b0 with c0|c0 <;>
    rcases carry_cases ((x+1)/10) b1 with c1|c1
  all_goals
    simp only [HighPairAllowed,highPairOutputs,List.mem_cons,List.not_mem_nil,or_false,
      highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,c0,c1,Nat.reduceMod] at h
    rcases h with h|h|h|h <;> omega

private theorem low10_to_six (x : Nat) (hx : x≤18)
    (h : LowJointAllowed 10 x 2 6) : x=12 := by
  simp only [LowJointAllowed,lowJointOutputs,List.mem_cons,List.not_mem_nil,or_false,
    lowJointValue,lowPairValue,Prod.mk.injEq] at h
  rcases h with h|h|h|h <;> omega

private theorem high14_to_twelve (x : Nat) (hx : x≤18)
    (h : HighPairAllowed 14 x 12) : x=7 ∨ x=16 := by
  have b0 : x/10≤1 := by omega
  have b1 : (x+1)/10≤1 := by omega
  rcases carry_cases (x/10) b0 with c0|c0 <;>
    rcases carry_cases ((x+1)/10) b1 with c1|c1
  all_goals
    simp only [HighPairAllowed,highPairOutputs,List.mem_cons,List.not_mem_nil,or_false,
      highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,c0,c1,Nat.reduceMod] at h
    rcases h with h|h|h|h <;> omega

private theorem low16_late (x y : Nat) (hx : x≤18)
    (hy : y=7 ∨ y=16) (h : LowJointAllowed 16 x 14 y) :
    (x=13 ∧ y=7) ∨ (x=17 ∧ y=16) := by
  simp only [LowJointAllowed,lowJointOutputs,List.mem_cons,List.not_mem_nil,or_false,
    lowJointValue,lowPairValue,Prod.mk.injEq] at h
  rcases hy with hy|hy <;> rcases h with h|h|h|h <;> omega

private def secondTrace (i : Nat) : Nat := [2,4,9,17,16,12,6,8].getD i 0

private theorem second_trace_arithmetic (B : Nat → Nat)
    (bounds : ∀ i, i<8 → B i≤18) (b0 : B 0=2)
    (e0 : HighPairAllowed 2 (B 0) (B 1))
    (e1 : LowJointAllowed 4 (B 1) 8 (B 2))
    (e2 : HighPairAllowed 8 (B 2) (B 3))
    (e3 : LowJointAllowed 16 (B 3) 14 (B 4))
    (e4 : HighPairAllowed 14 (B 4) (B 5))
    (e5 : LowJointAllowed 10 (B 5) 2 (B 6))
    (e6 : HighPairAllowed 2 (B 6) (B 7))
    (e7 : LowJointAllowed 4 (B 7) 8 17) :
    ∀ i, i<8 → B i=secondTrace i := by
  rw [b0] at e0
  have b1 := high2_from_two (B 1) e0
  rw [b1] at e1
  have b2cases := low4_from_four (B 2) e1
  have b3early := high8_early (B 2) (B 3) b2cases e2
  have b5upper := high14_upper (B 4) (B 5) (bounds 4 (by decide)) e4
  have b6upper := low10_bound (B 5) (B 6) b5upper e5
  have b7 := low4_head17 (B 7) (bounds 7 (by decide)) e7
  rw [b7] at e6
  have b6 := high2_to_eight (B 6) b6upper e6
  rw [b6] at e5
  have b5 := low10_to_six (B 5) (bounds 5 (by decide)) e5
  rw [b5] at e4
  have b4cases := high14_to_twelve (B 4) (bounds 4 (by decide)) e4
  have b3late := low16_late (B 3) (B 4) (bounds 3 (by decide)) b4cases e3
  have middle : B 3=17 ∧ B 4=16 := by
    rcases b3late with hh|hh <;> omega
  have b2 : B 2=9 := by
    rcases b2cases with hh|hh
    · rw [hh,middle.1] at e2
      simp [HighPairAllowed,highPairOutputs,highPairValue] at e2
    · exact hh
  intro i hi
  have ci : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases ci with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact middle.1
  · exact middle.2
  · exact b5
  · exact b6
  · exact b7

/-- Root22 and head17 at the actual phase8 force the complete opening
first-two-cell trace. The first column is reused from HeadGuards; the
second column is derived from existing physical pair projections. -/
private theorem right228_root22_head17_opening
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228, 4≤(R t).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) :
    ∀ i, i<8 → coeff (R i) 0=sixValue 0 i ∧
      coeff (R i) 1=secondTrace i := by
  have opening := right228_root_two_opening_guards R h (2::W) hroot
  have first : ∀ i, i<8 → coeff (R i) 0=sixValue 0 i := by
    intro i hi
    simpa only [coeff,List.drop_zero] using opening.1 i hi
  have hw2 : ∀ t : Fin 228, 2≤(R t).length := by
    intro t
    have hh := hw t
    omega
  have bounds : ∀ i, i<8 → coeff (R i) 1≤18 := by
    intro i hi
    have hh := coeff_lt R h ⟨i,by omega⟩ 1
    change coeff (R i) 1<19 at hh
    exact Nat.le_of_lt_succ hh
  have b0 : coeff (R 0) 1=2 := by simp [coeff,hroot]
  have first0 := first 0 (by decide)
  change coeff (R 0) 0=2 at first0
  have first1 := first 1 (by decide)
  change coeff (R 1) 0=4 at first1
  have first2 := first 2 (by decide)
  change coeff (R 2) 0=8 at first2
  have first3 := first 3 (by decide)
  change coeff (R 3) 0=16 at first3
  have first4 := first 4 (by decide)
  change coeff (R 4) 0=14 at first4
  have first5 := first 5 (by decide)
  change coeff (R 5) 0=10 at first5
  have first6 := first 6 (by decide)
  change coeff (R 6) 0=2 at first6
  have first7 := first 7 (by decide)
  change coeff (R 7) 0=4 at first7
  have e0 := right228_high_pair_projection R 0 h (0 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 0) 0) (coeff (R 0) 1)
    (coeff (R 1) 1) at e0
  rw [first0] at e0
  have e1 := right228_low_joint_padded R 0 h (1 : Fin 228) 0
    (by rfl) hw2
  change LowJointAllowed (coeff (R 1) 0) (coeff (R 1) 1)
    (coeff (R 2) 0) (coeff (R 2) 1) at e1
  rw [first1,first2] at e1
  have e2 := right228_high_pair_projection R 0 h (2 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 2) 0) (coeff (R 2) 1)
    (coeff (R 3) 1) at e2
  rw [first2] at e2
  have e3 := right228_low_joint_padded R 0 h (3 : Fin 228) 0
    (by rfl) hw2
  change LowJointAllowed (coeff (R 3) 0) (coeff (R 3) 1)
    (coeff (R 4) 0) (coeff (R 4) 1) at e3
  rw [first3,first4] at e3
  have e4 := right228_high_pair_projection R 0 h (4 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 4) 0) (coeff (R 4) 1)
    (coeff (R 5) 1) at e4
  rw [first4] at e4
  have e5 := right228_low_joint_padded R 0 h (5 : Fin 228) 0
    (by rfl) hw2
  change LowJointAllowed (coeff (R 5) 0) (coeff (R 5) 1)
    (coeff (R 6) 0) (coeff (R 6) 1) at e5
  rw [first5,first6] at e5
  have e6 := right228_high_pair_projection R 0 h (6 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 6) 0) (coeff (R 6) 1)
    (coeff (R 7) 1) at e6
  rw [first6] at e6
  have e7 := right228_low_joint_padded R 0 h (7 : Fin 228) 0
    (by rfl) hw2
  change LowJointAllowed (coeff (R 7) 0) (coeff (R 7) 1)
    8 (coeff (R 8) 0) at e7
  rw [first7,head8] at e7
  have second := second_trace_arithmetic (fun i => coeff (R i) 1)
    bounds b0 e0 e1 e2 e3 e4 e5 e6 e7
  intro i hi
  exact ⟨first i hi,second i hi⟩

/- EXACT REUSED SUPPORT: six_symbolic_third_trace -/
private theorem high2_upper (q k y : Nat) (hq : q≤18) (hk : k≤1)
    (h : highPairValue 2 q 0 k=y) : y≤12 := by
  change q%10+(2+(q+k)/10)%10=y at h
  have hc : (q+k)/10≤1 := by omega
  have hm : (2+(q+k)/10)%10=2+(q+k)/10 := by omega
  rw [hm] at h
  omega

private theorem high8_guard_zero (q k : Nat) (hq : q≤18) (hk : k≤1)
    (h : highPairValue 8 9 0 ((q+k)/10)=17) : (q+k)/10=0 := by
  have hc : (q+k)/10≤1 := by omega
  change 9+(8+(9+(q+k)/10)/10)%10=17 at h
  omega

private theorem high9_zero_formula (q y k : Nat)
    (hc : (q+k)/10=0)
    (h : highPairValue 9 q 0 k=y) : y=q+9 := by
  change q%10+(9+(q+k)/10)%10=y at h
  rw [hc] at h
  omega

private theorem low12_six_six (q k : Nat) (hq : q≤18) (hk : k≤1)
    (h : lowJointValue 12 q 1 k=(6,6)) : q=12 ∧ k=1 := by
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change 3+(12+(q+k)/10)%10=6 at hu
  change (q+1)%10+(q+k)%10=6 at hv
  have hc : (q+k)/10≤1 := by omega
  have hm : (12+(q+k)/10)%10=2+(q+k)/10 := by omega
  rw [hm] at hu
  omega

private theorem high16_twelve (q k : Nat) (hq : q≤18) (hk : k≤1)
    (h : highPairValue 16 q 1 k=12) : q=5 ∨ q=14 := by
  change (q+1)%10+(16+(q+k)/10)%10=12 at h
  have hc : (q+k)/10≤1 := by omega
  have hm : (16+(q+k)/10)%10=6+(q+k)/10 := by omega
  rw [hm] at h
  rcases carry_cases ((q+k)/10) hc with hcarry|hcarry <;>
    rw [hcarry] at h <;> omega

private theorem low17_six_branches (q y k : Nat)
    (hq : q≤18) (hk : k≤1) (hy : y=5 ∨ y=14)
    (h : lowJointValue 17 q 1 k=(16,y)) :
    (q=12 ∧ y=5 ∧ k=0) ∨ (q=16 ∧ y=14 ∧ k=1) := by
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change 8+(17+(q+k)/10)%10=16 at hu
  change (q+1)%10+(q+k)%10=y at hv
  have hc : (q+k)/10≤1 := by omega
  have hm : (17+(q+k)/10)%10=7+(q+k)/10 := by omega
  rw [hm] at hu
  rcases hy with hy|hy
  · left
    omega
  · right
    omega

private theorem low4_choose_three (q y k : Nat)
    (hq : q≤12) (hk : k≤1) (hy : y=3 ∨ y=7)
    (h : lowJointValue 4 q 0 k=(9,y)) : q=11 ∧ y=3 ∧ k=1 := by
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change 4+(4+(q+k)/10)%10=9 at hu
  change q%10+(q+k)%10=y at hv
  have hc : (q+k)/10≤1 := by omega
  have hm : (4+(q+k)/10)%10=4+(q+k)/10 := by omega
  rw [hm] at hu
  rcases hy with hy|hy <;> omega

private theorem high2_eleven (q k : Nat) (hq : q≤18) (hk : k≤1)
    (h : highPairValue 2 q 0 k=11) : q=9 ∨ q=18 := by
  change q%10+(2+(q+k)/10)%10=11 at h
  have hc : (q+k)/10≤1 := by omega
  have hm : (2+(q+k)/10)%10=2+(q+k)/10 := by omega
  rw [hm] at h
  rcases carry_cases ((q+k)/10) hc with hcarry|hcarry <;>
    rw [hcarry] at h <;> omega

/-- Necessary third-column history, with each phase kept distinct. -/
private def SixThirdTrace (Q : Nat → Nat) : Prop :=
  (Q 0=9 ∨ Q 0=18) ∧ Q 1=11 ∧ Q 2=3 ∧
  Q 3=12 ∧ Q 4=5 ∧ Q 5=12

private theorem third_column_six
    (Q C : Nat → Nat)
    (b0 : Q 0≤18) (b2 : Q 2≤18) (b3 : Q 3≤18)
    (b4 : Q 4≤18) (b5 : Q 5≤18)
    (c0 : C 0≤1) (c1 : C 1≤1) (c2 : C 2≤1)
    (c3 : C 3≤1) (c4 : C 4≤1) (c5 : C 5≤1)
    (e0 : highPairValue 2 (Q 0) 0 (C 0)=Q 1)
    (e1 : lowJointValue 4 (Q 1) 0 (C 1)=(9,Q 2))
    (e2guard : highPairValue 8 9 0 ((Q 2+C 2)/10)=17)
    (e2 : highPairValue 9 (Q 2) 0 (C 2)=Q 3)
    (e3 : lowJointValue 17 (Q 3) 1 (C 3)=(16,Q 4))
    (e4 : highPairValue 16 (Q 4) 1 (C 4)=Q 5)
    (e5 : lowJointValue 12 (Q 5) 1 (C 5)=(6,6)) :
    SixThirdTrace Q := by
  have upper := high2_upper (Q 0) (C 0) (Q 1) b0 c0 e0
  have last := low12_six_six (Q 5) (C 5) b5 c5 e5
  rw [last.1] at e4
  have fourth := high16_twelve (Q 4) (C 4) b4 c4 e4
  have middle := low17_six_branches (Q 3) (Q 4) (C 3) b3 c3 fourth e3
  have carry2 := high8_guard_zero (Q 2) (C 2) b2 c2 e2guard
  have formula := high9_zero_formula (Q 2) (Q 3) (C 2) carry2 e2
  have secondCases : Q 2=3 ∨ Q 2=7 := by
    rcases middle with hh|hh <;> omega
  have first := low4_choose_three (Q 1) (Q 2) (C 1) upper c1 secondCases e1
  have selected : Q 3=12 ∧ Q 4=5 := by
    rcases middle with hh|hh <;> omega
  rw [first.1] at e0
  have root := high2_eleven (Q 0) (C 0) b0 c0 e0
  exact ⟨root,first.1,first.2.1,selected.1,selected.2,last.1⟩

/-- The scalar ports here are the exits of the displayed actual suffixes.
The statement does not assume a fixed width or independent local ports. -/
private theorem right228_opening_phase6_six_trace
    (R : Nat → List Nat) (h : Right228 R 0)
    (Q A : Nat → Nat) (T : Nat → List Nat)
    (h0 : R 0=2::2::Q 0::A 0::T 0)
    (h1 : R 1=4::4::Q 1::A 1::T 1)
    (h2 : R 2=8::9::Q 2::A 2::T 2)
    (h3 : R 3=16::17::Q 3::A 3::T 3)
    (h4 : R 4=14::16::Q 4::A 4::T 4)
    (h5 : R 5=10::12::Q 5::A 5::T 5)
    (h6 : R 6=2::6::Q 6::A 6::T 6)
    (six : Q 6=6) : SixThirdTrace Q := by
  let K := fun t => exitCarry (T t).reverse (tableFrame (t%76)).highIn
  let C := fun t => (A t+K t)/10
  have b0 := actual_fourth_bounds R h 0 2 2 (Q 0) (A 0) (T 0) (by decide) h0
  have b1 := actual_fourth_bounds R h 1 4 4 (Q 1) (A 1) (T 1) (by decide) h1
  have b2 := actual_fourth_bounds R h 2 8 9 (Q 2) (A 2) (T 2) (by decide) h2
  have b3 := actual_fourth_bounds R h 3 16 17 (Q 3) (A 3) (T 3) (by decide) h3
  have b4 := actual_fourth_bounds R h 4 14 16 (Q 4) (A 4) (T 4) (by decide) h4
  have b5 := actual_fourth_bounds R h 5 10 12 (Q 5) (A 5) (T 5) (by decide) h5
  have qb0 : Q 0≤18 := (h 0 (by decide)).1 (Q 0) (by simp [h0])
  have qb2 : Q 2≤18 := (h 2 (by decide)).1 (Q 2) (by simp [h2])
  have qb3 : Q 3≤18 := (h 3 (by decide)).1 (Q 3) (by simp [h3])
  have qb4 : Q 4≤18 := (h 4 (by decide)).1 (Q 4) (by simp [h4])
  have qb5 : Q 5≤18 := (h 5 (by decide)).1 (Q 5) (by simp [h5])
  have qb6 : Q 6≤18 := (h 6 (by decide)).1 (Q 6) (by simp [h6])
  have c0 : C 0≤1 := by
    have ha := b0.1
    have hk : K 0≤1 := b0.2
    dsimp only [C]
    omega
  have c1 : C 1≤1 := by
    have ha := b1.1
    have hk : K 1≤1 := b1.2
    dsimp only [C]
    omega
  have c2 : C 2≤1 := by
    have ha := b2.1
    have hk : K 2≤1 := b2.2
    dsimp only [C]
    omega
  have c3 : C 3≤1 := by
    have ha := b3.1
    have hk : K 3≤1 := b3.2
    dsimp only [C]
    omega
  have c4 : C 4≤1 := by
    have ha := b4.1
    have hk : K 4≤1 := b4.2
    dsimp only [C]
    omega
  have c5 : C 5≤1 := by
    have ha := b5.1
    have hk : K 5≤1 := b5.2
    dsimp only [C]
    omega
  have edge0 := h 0 (by decide)
  change Accept (rightFrame (tableFrame 0) 0 2 4)
    ([2,2]++R 0) ([4,4]++R 1) at edge0
  rw [h0,h1] at edge0
  have e0 := actual_high_value (tableFrame 0) [2,2,2] (A 0::T 0)
    (4::4::4::4::Q 1::A 1::T 1) 2 (Q 0) 0 2 4 4
    (by rfl) (by rfl) (by simp) edge0
  rw [reverse_exit] at e0
  change highPairValue 2 (Q 0) 0 (C 0)=Q 1 at e0
  have edge1 := h 1 (by decide)
  change Accept (rightFrame (tableFrame 1) 0 4 8)
    ([4,4]++R 1) ([8,8]++R 2) at edge1
  rw [h1,h2] at edge1
  have e1 := actual_low_value (tableFrame 1) [4,4,4] (A 1::T 1)
    (8::8::8::9::Q 2::A 2::T 2) 4 (Q 1) 0 4 8 3
    (by rfl) (by rfl) (by simp) edge1
  rw [reverse_exit] at e1
  change lowJointValue 4 (Q 1) 0 (C 1)=(9,Q 2) at e1
  have edge2 := h 2 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 8 16)
    ([8,8]++R 2) ([16,16]++R 3) at edge2
  rw [h2,h3] at edge2
  have e2 := actual_high_value (tableFrame 2) [8,8,8] (A 2::T 2)
    (16::16::16::17::Q 3::A 3::T 3) 9 (Q 2) 0 8 16 4
    (by rfl) (by rfl) (by simp) edge2
  rw [reverse_exit] at e2
  change highPairValue 9 (Q 2) 0 (C 2)=Q 3 at e2
  have e2guard := actual_high_value (tableFrame 2) [8,8] (Q 2::A 2::T 2)
    (16::16::16::17::Q 3::A 3::T 3) 8 9 0 8 16 3
    (by rfl) (by rfl) (by simp) edge2
  rw [reverse_exit,reverse_exit] at e2guard
  change highPairValue 8 9 0 ((Q 2+C 2)/10)=17 at e2guard
  have edge3 := h 3 (by decide)
  change Accept (rightFrame (tableFrame 3) 1 7 14)
    ([16,16]++R 3) ([14,14]++R 4) at edge3
  rw [h3,h4] at edge3
  have e3 := actual_low_value (tableFrame 3) [16,16,16] (A 3::T 3)
    (14::14::14::16::Q 4::A 4::T 4) 17 (Q 3) 1 7 14 3
    (by rfl) (by rfl) (by simp) edge3
  rw [reverse_exit] at e3
  change lowJointValue 17 (Q 3) 1 (C 3)=(16,Q 4) at e3
  have edge4 := h 4 (by decide)
  change Accept (rightFrame (tableFrame 4) 1 5 10)
    ([14,14]++R 4) ([10,10]++R 5) at edge4
  rw [h4,h5] at edge4
  have e4 := actual_high_value (tableFrame 4) [14,14,14] (A 4::T 4)
    (10::10::10::12::Q 5::A 5::T 5) 16 (Q 4) 1 5 10 4
    (by rfl) (by rfl) (by simp) edge4
  rw [reverse_exit] at e4
  change highPairValue 16 (Q 4) 1 (C 4)=Q 5 at e4
  have edge5 := h 5 (by decide)
  change Accept (rightFrame (tableFrame 5) 1 1 2)
    ([10,10]++R 5) ([2,2]++R 6) at edge5
  rw [h5,h6] at edge5
  have e5 := actual_low_value (tableFrame 5) [10,10,10] (A 5::T 5)
    (2::2::2::6::Q 6::A 6::T 6) 12 (Q 5) 1 1 2 3
    (by rfl) (by rfl) (by simp) edge5
  rw [reverse_exit] at e5
  change lowJointValue 12 (Q 5) 1 (C 5)=(6,Q 6) at e5
  rw [six] at e5
  exact third_column_six Q C qb0 qb2 qb3 qb4 qb5
    c0 c1 c2 c3 c4 c5 e0 e1 e2guard e2 e3 e4 e5

/- EXACT REUSED SUPPORT: six_split_four -/
private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

/- EXACT REUSED SUPPORT: six_trace_only_wrapper -/
private theorem root22_six_third_trace
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,4≤(R t).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17)
    (six : coeff (R 6) 2=6) :
    SixThirdTrace (fun t => coeff (R t) 2) := by
  have opening := right228_root22_head17_opening R h hw W hroot head8
  let Q := fun t => coeff (R t) 2
  let A := fun t => coeff (R t) 3
  let T := fun t => (R t).drop 4
  have first0 := (opening 0 (by decide)).1
  change coeff (R 0) 0=2 at first0
  have second0 := (opening 0 (by decide)).2
  change coeff (R 0) 1=2 at second0
  have w0 := split_four (R 0) (hw (0 : Fin 228))
  change R 0=coeff (R 0) 0::coeff (R 0) 1::Q 0::A 0::T 0 at w0
  rw [first0,second0] at w0
  have first1 := (opening 1 (by decide)).1
  change coeff (R 1) 0=4 at first1
  have second1 := (opening 1 (by decide)).2
  change coeff (R 1) 1=4 at second1
  have w1 := split_four (R 1) (hw (1 : Fin 228))
  change R 1=coeff (R 1) 0::coeff (R 1) 1::Q 1::A 1::T 1 at w1
  rw [first1,second1] at w1
  have first2 := (opening 2 (by decide)).1
  change coeff (R 2) 0=8 at first2
  have second2 := (opening 2 (by decide)).2
  change coeff (R 2) 1=9 at second2
  have w2 := split_four (R 2) (hw (2 : Fin 228))
  change R 2=coeff (R 2) 0::coeff (R 2) 1::Q 2::A 2::T 2 at w2
  rw [first2,second2] at w2
  have first3 := (opening 3 (by decide)).1
  change coeff (R 3) 0=16 at first3
  have second3 := (opening 3 (by decide)).2
  change coeff (R 3) 1=17 at second3
  have w3 := split_four (R 3) (hw (3 : Fin 228))
  change R 3=coeff (R 3) 0::coeff (R 3) 1::Q 3::A 3::T 3 at w3
  rw [first3,second3] at w3
  have first4 := (opening 4 (by decide)).1
  change coeff (R 4) 0=14 at first4
  have second4 := (opening 4 (by decide)).2
  change coeff (R 4) 1=16 at second4
  have w4 := split_four (R 4) (hw (4 : Fin 228))
  change R 4=coeff (R 4) 0::coeff (R 4) 1::Q 4::A 4::T 4 at w4
  rw [first4,second4] at w4
  have first5 := (opening 5 (by decide)).1
  change coeff (R 5) 0=10 at first5
  have second5 := (opening 5 (by decide)).2
  change coeff (R 5) 1=12 at second5
  have w5 := split_four (R 5) (hw (5 : Fin 228))
  change R 5=coeff (R 5) 0::coeff (R 5) 1::Q 5::A 5::T 5 at w5
  rw [first5,second5] at w5
  have first6 := (opening 6 (by decide)).1
  change coeff (R 6) 0=2 at first6
  have second6 := (opening 6 (by decide)).2
  change coeff (R 6) 1=6 at second6
  have w6 := split_four (R 6) (hw (6 : Fin 228))
  change R 6=coeff (R 6) 0::coeff (R 6) 1::Q 6::A 6::T 6 at w6
  rw [first6,second6] at w6
  have sixQ : Q 6=6 := six
  have trace := right228_opening_phase6_six_trace R h Q A T
    w0 w1 w2 w3 w4 w5 w6 sixQ
  exact trace

/- EXACT REUSED SUPPORT: closing_scalar_and_low_adapters -/
private theorem suffix_carry_bound (P T : List Nat) (h : Nat)
    (hh : h≤1) (hb : bounded (P++T)) : exitCarry T.reverse h≤1 := by
  apply exit_bound _ _ hh
  intro x hx
  exact hb x (List.mem_append_right _ (List.mem_reverse.mp hx))

private theorem inverse_two (a h : Nat) (_ha : a≤18) (hh : h≤1)
    (hout : (a+h)/10=1) (he : (a+1)%10+(a+h)%10=2) :
    a=10 ∧ h=1 := by omega

private theorem low_collar (r : Nat) (hr : r≤1)
    (he : (10+1)%10+(10+r)%10=2) : r=1 := by omega

private theorem high_carries (a q y : Nat) (h : HighPairAllowed a q y) :
    ∃ lo hi : Nat, lo≤1 ∧ hi≤1 ∧ highPairValue a q lo hi=y := by
  simp only [HighPairAllowed,highPairOutputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  · exact ⟨0,0,by decide,by decide,h.symm⟩
  · exact ⟨0,1,by decide,by decide,h.symm⟩
  · exact ⟨1,0,by decide,by decide,h.symm⟩
  · exact ⟨1,1,by decide,by decide,h.symm⟩

private theorem high_to_ten_scalar (a q lo hi : Nat)
    (ha : a=5 ∨ a=14) (hq : q≤18) (hl : lo≤1) (hh : hi≤1)
    (he : highPairValue a q lo hi=10) : q=5 ∨ q=14 := by
  rcases ha with rfl|rfl
  · have zl : (5+lo)/10=0 := by omega
    have bh : (q+hi)/10≤1 := by omega
    have dh : (5+(q+hi)/10)%10=5+(q+hi)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [highPairValue,zl,Nat.add_zero,dh] at he
    rcases carry_cases ((q+hi)/10) bh with hcarry|hcarry <;>
      rw [hcarry] at he <;> omega
  · have zl : (14+lo)/10=1 := by omega
    have bh : (q+hi)/10≤1 := by omega
    have dh : (14+(q+hi)/10)%10=4+(q+hi)/10 := by omega
    simp only [highPairValue,zl,dh] at he
    rcases carry_cases ((q+hi)/10) bh with hcarry|hcarry <;>
      rw [hcarry] at he <;> omega

private theorem high_to_ten (a q : Nat) (ha : a=5 ∨ a=14)
    (hq : q≤18) (h : HighPairAllowed a q 10) : q=5 ∨ q=14 := by
  obtain ⟨lo,hi,hl,hh,he⟩ := high_carries a q 10 h
  exact high_to_ten_scalar a q lo hi ha hq hl hh he

private theorem high_upper_scalar (a q lo hi : Nat)
    (ha : a=5 ∨ a=14) (hq : q≤18) (hl : lo≤1) (hh : hi≤1) :
    highPairValue a q lo hi≤15 := by
  rcases ha with rfl|rfl
  · have zl : (5+lo)/10=0 := by omega
    have bh : (q+hi)/10≤1 := by omega
    have dh : (5+(q+hi)/10)%10=5+(q+hi)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have bm : q%10<10 := Nat.mod_lt q (by decide)
    simp only [highPairValue,zl,Nat.add_zero,dh]
    omega
  · have zl : (14+lo)/10=1 := by omega
    have bh : (q+hi)/10≤1 := by omega
    have dh : (14+(q+hi)/10)%10=4+(q+hi)/10 := by omega
    have bm : (q+1)%10<10 := Nat.mod_lt (q+1) (by decide)
    simp only [highPairValue,zl,dh]
    omega

private theorem high_upper (a q y : Nat) (ha : a=5 ∨ a=14)
    (hq : q≤18) (h : HighPairAllowed a q y) : y≤15 := by
  obtain ⟨lo,hi,hl,hh,he⟩ := high_carries a q y h
  rw [←he]
  exact high_upper_scalar a q lo hi ha hq hl hh

private theorem low_upper (d u y : Nat) (hd : d≤15) (hu : u≤1)
    (hout : (d+u)/10=1) (hy : (d+1)%10+(d+u)%10=y) : y≤12 := by
  omega

private theorem closing_split_four (W : List Nat) (hw : 4≤W.length) :
    ∃ T, W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::T := by
  match W with
  | a::b::c::d::T => exact ⟨T,rfl⟩
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem low_closing_prefix22
    (f : CapFrame) (T U : List Nat) (a b c d port : Nat)
    (hhi : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hM : f.targetLeft.length=1) (hU : 3≤U.length)
    (h0 : coeff U 0=2) (h1 : coeff U 1=2)
    (hcap : Accept (rightFrame f 1 port 2)
      ([10,10]++a::b::c::d::T) ([2,2]++U)) :
    a=10 ∧ b=10 ∧ c=10 ∧ ∃ u : Nat,
      u≤1 ∧ (d+u)/10=1 ∧
      (d+1)%10+(d+u)%10=coeff U 2 := by
  let rA := exitCarry (a::b::c::d::T).reverse f.highIn
  let rB := exitCarry (b::c::d::T).reverse f.highIn
  let rC := exitCarry (c::d::T).reverse f.highIn
  let rD := exitCarry (d::T).reverse f.highIn
  let rT := exitCarry T.reverse f.highIn
  have bA : rA≤1 := suffix_carry_bound [10,10] _ _ hhi hcap.1
  have bB : rB≤1 := suffix_carry_bound [10,10,a] _ _ hhi hcap.1
  have bC : rC≤1 := suffix_carry_bound [10,10,a,b] _ _ hhi hcap.1
  have bD : rD≤1 := suffix_carry_bound [10,10,a,b,c] _ _ hhi hcap.1
  have bT : rT≤1 := suffix_carry_bound [10,10,a,b,c,d] _ _ hhi hcap.1
  have eqA : rA=(a+rB)/10 := reverse_exit a _ _
  have eqB : rB=(b+rC)/10 := reverse_exit b _ _
  have eqC : rC=(c+rD)/10 := reverse_exit c _ _
  have eqD : rD=(d+rT)/10 := reverse_exit d _ _
  have ba : a≤18 := hcap.1 a (by simp)
  have bb : b≤18 := hcap.1 b (by simp)
  have bc : c≤18 := hcap.1 c (by simp)
  have zlen : 5≤([2,2]++U).length := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using
      Nat.add_le_add_left hU 2
  have cell0 := accepted_aligned_pair f [10] (b::c::d::T) ([2,2]++U)
    10 a 1 port 2 1 0 hH hM rfl (Nat.lt_of_lt_of_le (by decide) zlen) hcap
  have edge0 := cell0.1
  change (10+1)%10+(10+rA)%10=2 at edge0
  have rAeq : rA=1 := low_collar rA bA edge0
  have ea := cell0.2
  change (a+1)%10+(a+rB)%10=2 at ea
  have va := inverse_two a rB ba bB (eqA.symm.trans rAeq) ea
  have cell1 := accepted_aligned_pair f [10,10] (c::d::T) ([2,2]++U)
    a b 1 port 2 1 1 hH hM rfl (Nat.lt_of_lt_of_le (by decide) zlen) hcap
  have eb := cell1.2
  change (b+(a+1)/10)%10+(b+rC)%10=coeff U 0 at eb
  rw [h0] at eb
  have eb' : (b+1)%10+(b+rC)%10=2 := by simpa only [va.1] using eb
  have vb := inverse_two b rC bb bC (eqB.symm.trans va.2) eb'
  have cell2 := accepted_aligned_pair f [10,10,a] (d::T) ([2,2]++U)
    b c 1 port 2 1 2 hH hM rfl (Nat.lt_of_lt_of_le (by decide) zlen) hcap
  have ec := cell2.2
  change (c+(b+(a+1)/10)/10)%10+(c+rD)%10=coeff U 1 at ec
  rw [h1] at ec
  have ec' : (c+1)%10+(c+rD)%10=2 := by simpa only [va.1,vb.1] using ec
  have vc := inverse_two c rD bc bD (eqC.symm.trans vb.2) ec'
  have cell3 := accepted_aligned_pair f [10,10,a,b] T ([2,2]++U)
    c d 1 port 2 1 3 hH hM rfl (Nat.lt_of_lt_of_le (by decide) zlen) hcap
  have ed := cell3.2
  change (d+(c+(b+(a+1)/10)/10)/10)%10+(d+rT)%10=coeff U 2 at ed
  have ed' : (d+1)%10+(d+rT)%10=coeff U 2 := by
    simpa only [va.1,vb.1,vc.1] using ed
  exact ⟨va.1,vb.1,vc.1,rT,bT,eqD.symm.trans vc.2,ed'⟩

/- EXACT REUSED SUPPORT: closing_root_third_bound -/
private theorem right228_root22_third_le_twelve
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (h0 : coeff (R 0) 0=2) (h1 : coeff (R 0) 1=2) :
    coeff (R 0) 2≤12 := by
  obtain ⟨TB,hB⟩ := closing_split_four (R 227) (hw ⟨227,by decide⟩)
  have close := h 227 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 1 2)
    ([10,10]++R 227) ([2,2]++R 0) at close
  rw [hB] at close
  have forced := low_closing_prefix22 (tableFrame 75) TB (R 0)
    (coeff (R 227) 0) (coeff (R 227) 1)
    (coeff (R 227) 2) (coeff (R 227) 3) 1
    (table_shape 75 (by decide)).highIn (by decide +kernel) (by decide +kernel)
    (Nat.le_trans (by decide) (hw ⟨0,by decide⟩)) h0 h1 close
  obtain ⟨TA,hA⟩ := closing_split_four (R 226) (hw ⟨226,by decide⟩)
  have previous := h 226 (by decide)
  change Accept (rightFrame (tableFrame 74) 1 5 10)
    ([14,14]++R 226) ([10,10]++R 227) at previous
  rw [hA] at previous
  have first := physical_high_pair_projection (tableFrame 74) [14]
    (coeff (R 226) 1::coeff (R 226) 2::coeff (R 226) 3::TA)
    ([10,10]++R 227) 14 (coeff (R 226) 0) 1 5 10 2
    (by decide) (table_shape 74 (by decide)).highIn (by decide +kernel)
    (by decide +kernel) (by
      have hb : 6≤([10,10]++R 227).length := by
        simpa only [List.length_append,List.length_cons,List.length_nil] using
          Nat.add_le_add_left (hw ⟨227,by decide⟩) 2
      exact Nat.lt_of_lt_of_le (by decide) hb) previous
  change HighPairAllowed 14 (coeff (R 226) 0) (coeff (R 227) 0) at first
  rw [forced.1] at first
  have bounds (j : Nat) : coeff (R 226) j≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h ⟨226,by decide⟩ j)
  have a0 := high_to_ten 14 _ (Or.inr rfl) (bounds 0) first
  have pair0 := right228_high_pair_projection R 0 h ⟨226,by decide⟩ 0
    (by decide +kernel) (fun p => Nat.le_trans (by decide) (hw p))
  change HighPairAllowed (coeff (R 226) 0) (coeff (R 226) 1)
    (coeff (R 227) 1) at pair0
  rw [forced.2.1] at pair0
  have a1 := high_to_ten _ _ a0 (bounds 1) pair0
  have pair1 := right228_high_pair_projection R 0 h ⟨226,by decide⟩ 1
    (by decide +kernel) (fun p => Nat.le_trans (by decide) (hw p))
  change HighPairAllowed (coeff (R 226) 1) (coeff (R 226) 2)
    (coeff (R 227) 2) at pair1
  rw [forced.2.2.1] at pair1
  have a2 := high_to_ten _ _ a1 (bounds 2) pair1
  have pair2 := right228_high_pair_projection R 0 h ⟨226,by decide⟩ 2
    (by decide +kernel) (fun p => Nat.le_trans (by decide) (hw p))
  change HighPairAllowed (coeff (R 226) 2) (coeff (R 226) 3)
    (coeff (R 227) 3) at pair2
  have dmax := high_upper _ _ _ a2 (bounds 3) pair2
  obtain ⟨u,hu,hout,hy⟩ := forced.2.2.2
  exact low_upper _ u _ dmax hu hout hy

/- EXACT REUSED SUPPORT: closing_nine_to_eleven -/
private theorem nine_to_eleven (k : Nat) (hk : k≤1)
    (h : highPairValue 2 9 0 k=11) : k=0 := by
  change 9+(2+(9+k)/10)%10=11 at h
  have hq : (9+k)/10≤1 := by omega
  omega

/- EXACT REUSED SUPPORT: closing_trace_and_actual_carry -/
private theorem right228_root22_head17_six_root_third_and_carry
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) (six : coeff (R 6) 2=6) :
    coeff (R 0) 2=9 ∧
      exitCarry ((R 0).drop 3).reverse (tableFrame 0).highIn=0 := by
  have h0 : coeff (R 0) 0=2 := by simp [coeff,hroot]
  have h1 : coeff (R 0) 1=2 := by simp [coeff,hroot]
  have b0 := right228_root22_third_le_twelve R h hw h0 h1
  have selected := root22_six_third_trace R h hw W hroot head8 six
  have trace : (coeff (R 0) 2=9 ∨ coeff (R 0) 2=18) ∧
      coeff (R 1) 2=11 ∧ coeff (R 2) 2=3 ∧
      coeff (R 3) 2=12 ∧ coeff (R 4) 2=5 ∧ coeff (R 5) 2=12 := selected
  have q0 : coeff (R 0) 2=9 := by
    rcases trace.1 with hq|hq
    · exact hq
    · omega
  obtain ⟨T,hT⟩ := closing_split_four (R 0) (hw (0 : Fin 228))
  have root : R 0=2::2::9::coeff (R 0) 3::T := by
    simpa only [h0,h1,q0] using hT
  let U := coeff (R 0) 3::T
  have rootU : R 0=2::2::9::U := root
  have edge := h 0 (by decide)
  change Accept (rightFrame (tableFrame 0) 0 2 4)
    ([2,2]++R 0) ([4,4]++R 1) at edge
  rw [rootU] at edge
  have hb : bounded ([2,2,2,2,9]++U) := edge.1
  have hk : exitCarry U.reverse (tableFrame 0).highIn≤1 :=
    suffix_carry_bound [2,2,2,2,9] U (tableFrame 0).highIn
      (table_shape 0 (by decide)).highIn hb
  have hz : 4<([4,4]++R 1).length := by
    have bl := hw (1 : Fin 228)
    change 4≤(R 1).length at bl
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have he := accepted_shifted_coefficient (tableFrame 0) [2,2,2] U
    ([4,4]++R 1) 2 9 0 2 4 0 4
    (by rfl) (by rfl) (by rfl) hz edge
  rw [reverse_exit] at he
  change highPairValue 2 9 0 (exitCarry U.reverse (tableFrame 0).highIn)=
    coeff (R 1) 2 at he
  rw [trace.2.1] at he
  have zero := nine_to_eleven _ hk he
  have dropU : (R 0).drop 3=U :=
    congrArg (fun L : List Nat => L.drop 3) rootU
  refine ⟨q0,?_⟩
  rw [dropU]
  exact zero

/- NEW SYMBOLIC SHARED-CARRY ARGUMENT -/

/-- Both high equations retain the same carry from r and its real suffix. -/
private theorem high_after_fourteen_lower
    (a q r lo k : Nat) (ha : a=5 ∨ a=14)
    (hq : q≤18) (hr : r≤18) (hl : lo≤1) (hk : k≤1)
    (hfirst : highPairValue a q lo ((r+k)/10)=14) :
    8≤highPairValue q r ((a+lo)/10) k := by
  have hc : (r+k)/10≤1 := by omega
  have hqcarry : (q+(r+k)/10)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hlow : (5+lo)/10=0 := by omega
    have hmod : (5+(q+(r+k)/10)/10)%10=5+(q+(r+k)/10)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [highPairValue,hlow,Nat.add_zero,hmod] at hfirst
    have hqcases : (q=9 ∧ (r+k)/10=0) ∨ q=18 := by
      rcases carry_cases ((q+(r+k)/10)/10) hqcarry with hcarry|hcarry <;>
        rw [hcarry] at hfirst <;> omega
    rcases hqcases with ⟨rfl,hzero⟩|rfl
    · rw [hlow]
      change 8≤r%10+(9+(r+k)/10)%10
      rw [hzero]
      omega
    · have hmod18 : (18+(r+k)/10)%10=8+(r+k)/10 := by omega
      rw [hlow]
      change 8≤(r+1)%10+(18+(r+k)/10)%10
      rw [hmod18]
      omega
  · have hlow : (14+lo)/10=1 := by omega
    have hmod : (14+(q+(r+k)/10)/10)%10=4+(q+(r+k)/10)/10 := by omega
    simp only [highPairValue,hlow,hmod] at hfirst
    have hq18 : q=18 := by
      rcases carry_cases ((q+(r+k)/10)/10) hqcarry with hcarry|hcarry <;>
        rw [hcarry] at hfirst <;> omega
    subst q
    have hmod18 : (18+(r+k)/10)%10=8+(r+k)/10 := by omega
    rw [hlow]
    change 8≤(r+1)%10+(18+(r+k)/10)%10
    rw [hmod18]
    omega

private theorem low_fourth_lower (e k z : Nat)
    (he : 8≤e) (hk : k≤1) (hzero : (e+k)/10=0)
    (hz : (e+1)%10+(e+k)%10=z) : 9≤z := by
  omega

/-- The actual opening trace excludes root fourth9 when its real reverse
suffix carry is0. This arithmetic uses no finite envelope. -/
private theorem early_fourth_upper
    (a0 a1 a2 a3 a4 k0 k1 k2 k3 : Nat)
    (_b0 : a0≤18) (b2 : a2≤18) (b3 : a3≤18)
    (_c0 : k0≤1) (c1 : k1≤1) (c2 : k2≤1) (c3 : k3≤1)
    (rootExit : (a0+k0)/10=0)
    (e0 : highPairValue 9 a0 0 k0=a1)
    (e1 : lowJointValue 11 a1 0 k1=(3,a2))
    (e2 : highPairValue 3 a2 0 k2=a3)
    (e3 : lowJointValue 12 a3 1 k3=(5,a4)) : a0≤8 := by
  have h0 : a0≤9 := by omega
  by_cases hsmall : a0≤8
  · exact hsmall
  · have ha0 : a0=9 := by omega
    subst a0
    have hk0 : k0=0 := by omega
    have ha1 : a1=18 := by
      simpa [highPairValue,hk0] using e0.symm
    have hsecond := congrArg Prod.snd e1
    rw [ha1] at hsecond
    change 9+(18+k1)%10=a2 at hsecond
    have ha2 : 17≤a2 := by omega
    have hcarry2 : (a2+k2)/10=1 := by omega
    change a2%10+(3+(a2+k2)/10)%10=a3 at e2
    rw [hcarry2] at e2
    change a2%10+4=a3 at e2
    have ha3 : 11≤a3 := by omega
    have hfirst := congrArg Prod.fst e3
    change 3+(12+(a3+k3)/10)%10=5 at hfirst
    have hcarry3 : (a3+k3)/10≤1 := by omega
    have hmod3 : (12+(a3+k3)/10)%10=2+(a3+k3)/10 := by omega
    rw [hmod3] at hfirst
    omega

/-- Structural decomposition only; no new latch induction occurs. -/
private theorem split_five (W : List Nat) (hw : 5≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::coeff W 4::W.drop 5 := by
  match W with
  | a::b::q::r::s::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw
  | [_,_,_,_] => simp at hw

/-- Coherence of the real226/227 suffixes forces the fourth root cell
to be at least9 when the root starts2,2,9. Width5 is explicit here.
The two high-frame equations share their actual exterior carry. -/
theorem right228_root229_fourth_ge_nine
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (h0 : coeff (R 0) 0=2) (h1 : coeff (R 0) 1=2)
    (h2 : coeff (R 0) 2=9) : 9≤coeff (R 0) 3 := by
  let A := fun j => coeff (R 226) j
  let B := fun j => coeff (R 227) j
  let T := (R 226).drop 5
  let U := (R 227).drop 5
  have rowA := split_five (R 226) (hw ⟨226,by decide⟩)
  have rowB := split_five (R 227) (hw ⟨227,by decide⟩)
  change R 226=A 0::A 1::A 2::A 3::A 4::T at rowA
  change R 227=B 0::B 1::B 2::B 3::B 4::U at rowB
  have close := h 227 (by decide)
  change Accept (rightFrame (tableFrame 75) 1 1 2)
    ([10,10]++R 227) ([2,2]++R 0) at close
  rw [rowB] at close
  have forced := low_closing_prefix22 (tableFrame 75) (B 4::U) (R 0)
    (B 0) (B 1) (B 2) (B 3) 1
    (table_shape 75 (by decide)).highIn (by decide +kernel) (by decide +kernel)
    (Nat.le_trans (by decide) (hw ⟨0,by decide⟩)) h0 h1 close
  have previous := h 226 (by decide)
  change Accept (rightFrame (tableFrame 74) 1 5 10)
    ([14,14]++R 226) ([10,10]++R 227) at previous
  rw [rowA] at previous
  have zlen : 7≤([10,10]++R 227).length := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using
      Nat.add_le_add_left (hw ⟨227,by decide⟩) 2
  have first := physical_high_pair_projection (tableFrame 74) [14]
    (A 1::A 2::A 3::A 4::T) ([10,10]++R 227)
    14 (A 0) 1 5 10 2 (by decide)
    (table_shape 74 (by decide)).highIn (by decide +kernel)
    (by decide +kernel) (Nat.lt_of_lt_of_le (by decide) zlen) previous
  change HighPairAllowed 14 (A 0) (B 0) at first
  rw [forced.1] at first
  have bounds (j : Nat) : A j≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h ⟨226,by decide⟩ j)
  have a0 := high_to_ten 14 (A 0) (Or.inr rfl) (bounds 0) first
  have pair0 := right228_high_pair_projection R 0 h ⟨226,by decide⟩ 0
    (by decide +kernel) (fun p => Nat.le_trans (by decide) (hw p))
  change HighPairAllowed (A 0) (A 1) (B 1) at pair0
  rw [forced.2.1] at pair0
  have a1 := high_to_ten (A 0) (A 1) a0 (bounds 1) pair0
  have pair1 := right228_high_pair_projection R 0 h ⟨226,by decide⟩ 1
    (by decide +kernel) (fun p => Nat.le_trans (by decide) (hw p))
  change HighPairAllowed (A 1) (A 2) (B 2) at pair1
  rw [forced.2.2.1] at pair1
  have a2 := high_to_ten (A 1) (A 2) a1 (bounds 2) pair1
  let lo := exitCarry [14,14,A 0,A 1] 1
  let k := exitCarry T.reverse (tableFrame 74).highIn
  have hp : bounded [14,14,A 0,A 1] := by
    intro x hx
    exact previous.1 x (List.mem_append_left (A 2::A 3::A 4::T) hx)
  have hlo : lo≤1 := exit_bound _ _ (by decide) hp
  have ht : bounded T.reverse := by
    intro x hx
    exact previous.1 x (by simp [List.mem_reverse.mp hx])
  have hk : k≤1 := exit_bound _ _
    (table_shape 74 (by decide)).highIn ht
  have hc : (A 4+k)/10≤1 := by have hb := bounds 4; omega
  have e3 := actual_high_value (tableFrame 74) [14,14,A 0,A 1]
    (A 4::T) ([10,10]++R 227) (A 2) (A 3) 1 5 10 5
    (by rfl) (by rfl) (Nat.lt_of_lt_of_le (by decide) zlen) previous
  rw [reverse_exit] at e3
  change highPairValue (A 2) (A 3) lo ((A 4+k)/10)=B 3 at e3
  have e4 := actual_high_value (tableFrame 74) [14,14,A 0,A 1,A 2]
    T ([10,10]++R 227) (A 3) (A 4) 1 5 10 6
    (by rfl) (by rfl) (Nat.lt_of_lt_of_le (by decide) zlen) previous
  have hlo' : exitCarry [14,14,A 0,A 1,A 2] 1=(A 2+lo)/10 := by
    change exitCarry ([14,14,A 0,A 1]++[A 2]) 1=(A 2+lo)/10
    rw [exit_append]
    rfl
  rw [hlo'] at e4
  change highPairValue (A 3) (A 4) ((A 2+lo)/10) k=B 4 at e4
  have dmax := high_upper_scalar (A 2) (A 3) lo ((A 4+k)/10)
    a2 (bounds 3) hlo hc
  rw [e3] at dmax
  rw [forced.1,forced.2.1,forced.2.2.1] at close
  let beta := exitCarry U.reverse (tableFrame 75).highIn
  have hu : bounded U.reverse := by
    intro x hx
    exact close.1 x (by simp [List.mem_reverse.mp hx])
  have hbeta : beta≤1 := exit_bound _ _
    (table_shape 75 (by decide)).highIn hu
  have b4 : B 4≤18 := Nat.le_of_lt_succ (coeff_lt R h ⟨227,by decide⟩ 4)
  have b3 : B 3≤18 := Nat.le_of_lt_succ (coeff_lt R h ⟨227,by decide⟩ 3)
  have cb : (B 4+beta)/10≤1 := by omega
  have cd : (B 3+(B 4+beta)/10)/10≤1 := by omega
  have rootlen : 7≤([2,2]++R 0).length := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using
      Nat.add_le_add_left (hw (0 : Fin 228)) 2
  have low3 := accepted_aligned_pair (tableFrame 75) [10,10,10,10]
    (B 4::U) ([2,2]++R 0) 10 (B 3) 1 1 2 1 3
    (by rfl) (by rfl) rfl (Nat.lt_of_lt_of_le (by decide) rootlen) close
  have lfirst := low3.1
  have lsecond := low3.2
  rw [reverse_exit,reverse_exit] at lfirst
  change (10+1)%10+(10+(B 3+(B 4+beta)/10)/10)%10=coeff (R 0) 1 at lfirst
  rw [h1] at lfirst
  have out := low_collar ((B 3+(B 4+beta)/10)/10) cd lfirst
  rw [reverse_exit] at lsecond
  change (B 3+1)%10+(B 3+(B 4+beta)/10)%10=coeff (R 0) 2 at lsecond
  rw [h2] at lsecond
  have d14 : B 3=14 := by omega
  have out0 : (B 4+beta)/10=0 := by omega
  have e3fourteen : highPairValue (A 2) (A 3) lo ((A 4+k)/10)=14 :=
    e3.trans d14
  have lower := high_after_fourteen_lower (A 2) (A 3) (A 4) lo k
    a2 (bounds 3) (bounds 4) hlo hk e3fourteen
  rw [e4] at lower
  rw [d14] at close
  have low4 := accepted_aligned_pair (tableFrame 75) [10,10,10,10,10]
    U ([2,2]++R 0) 14 (B 4) 1 1 2 1 4
    (by rfl) (by rfl) rfl (Nat.lt_of_lt_of_le (by decide) rootlen) close
  have last := low4.2
  change (B 4+1)%10+(B 4+beta)%10=coeff (R 0) 3 at last
  exact low_fourth_lower (B 4) beta (coeff (R 0) 3) lower hbeta out0 last

private theorem right228_root22_head17_six_fourth_le_eight
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) (six : coeff (R 6) 2=6) :
    coeff (R 0) 3≤8 := by
  have rootFacts := right228_root22_head17_six_root_third_and_carry
    R h hw W hroot head8 six
  have trace := root22_six_third_trace R h hw W hroot head8 six
  have opening := right228_root22_head17_opening R h hw W hroot head8
  let A := fun t => coeff (R t) 3
  let T := fun t => (R t).drop 4
  let K := fun t => exitCarry (T t).reverse (tableFrame (t%76)).highIn
  have q0 : coeff (R 0) 2=9 := rootFacts.1
  have q1 : coeff (R 1) 2=11 := trace.2.1
  have q2 : coeff (R 2) 2=3 := trace.2.2.1
  have q3 : coeff (R 3) 2=12 := trace.2.2.2.1
  have q4 : coeff (R 4) 2=5 := trace.2.2.2.2.1
  have p0 := opening 0 (by decide)
  change coeff (R 0) 0=2 ∧ coeff (R 0) 1=2 at p0
  have row0 := split_four (R 0) (hw (0 : Fin 228))
  rw [p0.1,p0.2,q0] at row0
  change R 0=2::2::9::A 0::T 0 at row0
  have p1 := opening 1 (by decide)
  change coeff (R 1) 0=4 ∧ coeff (R 1) 1=4 at p1
  have row1 := split_four (R 1) (hw (1 : Fin 228))
  rw [p1.1,p1.2,q1] at row1
  change R 1=4::4::11::A 1::T 1 at row1
  have p2 := opening 2 (by decide)
  change coeff (R 2) 0=8 ∧ coeff (R 2) 1=9 at p2
  have row2 := split_four (R 2) (hw (2 : Fin 228))
  rw [p2.1,p2.2,q2] at row2
  change R 2=8::9::3::A 2::T 2 at row2
  have p3 := opening 3 (by decide)
  change coeff (R 3) 0=16 ∧ coeff (R 3) 1=17 at p3
  have row3 := split_four (R 3) (hw (3 : Fin 228))
  rw [p3.1,p3.2,q3] at row3
  change R 3=16::17::12::A 3::T 3 at row3
  have p4 := opening 4 (by decide)
  change coeff (R 4) 0=14 ∧ coeff (R 4) 1=16 at p4
  have row4 := split_four (R 4) (hw (4 : Fin 228))
  rw [p4.1,p4.2,q4] at row4
  change R 4=14::16::5::A 4::T 4 at row4
  have drop0 : (R 0).drop 3=A 0::T 0 :=
    congrArg (fun L : List Nat => L.drop 3) row0
  have rootExit := rootFacts.2
  rw [drop0,reverse_exit] at rootExit
  change (A 0+K 0)/10=0 at rootExit
  have b0 := actual_fourth_bounds R h 0 2 2 9 (A 0) (T 0) (by decide) row0
  have b1 := actual_fourth_bounds R h 1 4 4 11 (A 1) (T 1) (by decide) row1
  have b2 := actual_fourth_bounds R h 2 8 9 3 (A 2) (T 2) (by decide) row2
  have b3 := actual_fourth_bounds R h 3 16 17 12 (A 3) (T 3) (by decide) row3
  have edge0 := h 0 (by decide)
  change Accept (rightFrame (tableFrame 0) 0 2 4)
    ([2,2]++R 0) ([4,4]++R 1) at edge0
  rw [row0,row1] at edge0
  have e0 := actual_high_value (tableFrame 0) [2,2,2,2] (T 0)
    (4::4::4::4::11::A 1::T 1) 9 (A 0) 0 2 4 5
    (by rfl) (by rfl) (by simp) edge0
  change highPairValue 9 (A 0) 0 (K 0)=A 1 at e0
  have edge1 := h 1 (by decide)
  change Accept (rightFrame (tableFrame 1) 0 4 8)
    ([4,4]++R 1) ([8,8]++R 2) at edge1
  rw [row1,row2] at edge1
  have e1 := actual_low_value (tableFrame 1) [4,4,4,4] (T 1)
    (8::8::8::9::3::A 2::T 2) 11 (A 1) 0 4 8 4
    (by rfl) (by rfl) (by simp) edge1
  change lowJointValue 11 (A 1) 0 (K 1)=(3,A 2) at e1
  have edge2 := h 2 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 8 16)
    ([8,8]++R 2) ([16,16]++R 3) at edge2
  rw [row2,row3] at edge2
  have e2 := actual_high_value (tableFrame 2) [8,8,8,9] (T 2)
    (16::16::16::17::12::A 3::T 3) 3 (A 2) 0 8 16 5
    (by rfl) (by rfl) (by simp) edge2
  change highPairValue 3 (A 2) 0 (K 2)=A 3 at e2
  have edge3 := h 3 (by decide)
  change Accept (rightFrame (tableFrame 3) 1 7 14)
    ([16,16]++R 3) ([14,14]++R 4) at edge3
  rw [row3,row4] at edge3
  have e3 := actual_low_value (tableFrame 3) [16,16,16,17] (T 3)
    (14::14::14::16::5::A 4::T 4) 12 (A 3) 1 7 14 4
    (by rfl) (by rfl) (by simp) edge3
  change lowJointValue 12 (A 3) 1 (K 3)=(5,A 4) at e3
  exact early_fourth_upper (A 0) (A 1) (A 2) (A 3) (A 4)
    (K 0) (K 1) (K 2) (K 3)
    b0.1 b2.1 b3.1 b0.2 b1.2 b2.2 b3.2 rootExit e0 e1 e2 e3

/-- The entire phase6 third6 branch is incompatible with the original
root22/head17 cap. The real closing and opening windows force opposite
bounds on the same fourth root coefficient. No finite envelope or rank
premise is needed. The inherited minimum4 assumption is unchanged. -/
theorem right228_root22_head17_phase6_third_ne_six
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) : coeff (R 6) 2≠6 := by
  intro six
  have hw5 : ∀ p : Fin 228,5≤(R p).length := by
    intro p
    have hge := hw p
    have hne := right228_phase_width_ne_four R h p
    omega
  have rootFacts := right228_root22_head17_six_root_third_and_carry
    R h hw W hroot head8 six
  have h0 : coeff (R 0) 0=2 := by simp [coeff,hroot]
  have h1 : coeff (R 0) 1=2 := by simp [coeff,hroot]
  have lower := right228_root229_fourth_ge_nine R h hw5 h0 h1 rootFacts.1
  have upper := right228_root22_head17_six_fourth_le_eight
    R h hw W hroot head8 six
  omega

#print axioms right228_root229_fourth_ge_nine
#print axioms right228_root22_head17_phase6_third_ne_six
end N76RightPhaseEightSixClosingCut
