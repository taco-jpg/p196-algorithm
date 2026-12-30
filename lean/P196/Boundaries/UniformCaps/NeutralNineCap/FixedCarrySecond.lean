import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryHead
import Lean

/-! Local persistence of one leading neutral nine through the first four
nonmoving edges. Only five actual rows are peeled; no returning predicate
is asserted for the peeled tails. All original228 edges remain premises. -/
namespace NeutralNineCap.FixedCarrySecond

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- A local scalar certificate with the actual five tail carries. -/
def OpeningFour (C : Nat → Nat) (x : Nat) : Prop :=
  ∃ (x1 x2 x3 x4 b0 b1 b2 b3 b4 : Nat),
    (x≤18 ∧ x1≤18 ∧ x2≤18 ∧ x3≤18 ∧ x4≤18) ∧
    (b0≤1 ∧ b1≤1 ∧ b2≤1 ∧ b3≤1 ∧ b4≤1) ∧
    C 0+(x+b0)/10=1 ∧
    C 1+(x1+b1)/10=1 ∧
    C 2+(x2+b2)/10=1 ∧
    C 3+(x3+b3)/10=1 ∧
    C 4+(x4+b4)/10=1 ∧
    x1=(x+C 0)%10+9*C 0 ∧
    x2=(x1+C 1)%10+(x1+b1)%10 ∧
    x3=(x2+C 2)%10+9*C 2 ∧
    x4=(x3+C 3)%10+(x3+b3)%10

private theorem local_zero_options (x : Nat)
    (d : OpeningFour (fixedCarry 0) x) : x∈[4,5,6,7,9] := by
  have hs : x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=9 := by
    run_tac
      let name := Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryHead
        `NeutralNineCap.FixedCarryHead.offset_zero_arithmetic
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply $(Lean.mkIdent name)))
    exact d
  simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using hs

private theorem local_two_options (x : Nat)
    (d : OpeningFour (fixedCarry 2) x) : x∈[9,11,12,13,14] := by
  have hs : x=9 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 := by
    run_tac
      let name := Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryHead
        `NeutralNineCap.FixedCarryHead.offset_two_arithmetic
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply $(Lean.mkIdent name)))
    exact d
  simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using hs

private theorem accepted_nine_head (f : CapFrame) (H : Bool)
    (c y : Nat) (T Z : List Nat) (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hm : f.targetLeft.length=0)
    (ha : Accept (rightFrame f c (9*c) 9)
      (9::9::9::T) (9::9::y::Z)) : y=9 := by
  have ht : bounded T.reverse := by
    intro a ham
    exact ha.1 a (by simp [List.mem_reverse.mp ham])
  have hb := exit_bound T.reverse f.highIn hh ht
  have he := accepted_head_equations f H false c 9 y T Z hc hh hH hm ha
  have hn := shifted_head_iff 9 c (exitCarry T.reverse f.highIn)
    (by decide) hc hb he.1
  cases H
  · exact he.2.trans (hn.2.mpr (Or.inl rfl))
  · exact he.2.trans (hn.1.mpr rfl)

private theorem next_pair (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228) (H : Bool)
    (hH : (tableFrame (t%76)).highLeft0.length=if H then 1 else 0)
    (hm : (tableFrame (t%76)).targetLeft.length=0)
    (x : Nat) (T : List Nat) (hrow : Q t=9::x::T) :
    ∃ y U, Q ((t+1)%228)=9::y::U := by
  have hw := returning_neutral_step_width C Q h t ht
  cases he : Q ((t+1)%228) with
  | nil => simp [hrow,he] at hw
  | cons y W =>
    cases W with
    | nil => simp [hrow,he] at hw
    | cons z U =>
      have ha : Accept (rightFrame (tableFrame (t%76)) (C t) (9*C t) 9)
          (9::9::9::x::T) (9::9::y::z::U) := by
        simpa [hrow,he] using (h t ht).2
      have hy := accepted_nine_head (tableFrame (t%76)) H (C t) y (x::T) (z::U)
        (h t ht).1 (original_high_in_le (t%76) (Nat.mod_lt _ (by decide)))
        hH hm ha
      exact ⟨z,U,by simpa only [hy] using he⟩

/-- This reads the second free cell of the same accepted padded edge.
The extra leading nine is retained in both actual source and target. -/
private theorem second_equations (f : CapFrame) (H : Bool)
    (c x y : Nat) (T Z : List Nat) (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hm : f.targetLeft.length=0)
    (ha : Accept (rightFrame f c (9*c) 9)
      (9::9::9::x::T) (9::9::9::y::Z)) :
    c+(x+exitCarry T.reverse f.highIn)/10=1 ∧
    y=(x+c)%10+(if H then 9*c else (x+exitCarry T.reverse f.highIn)%10) := by
  let b := exitCarry T.reverse f.highIn
  let k := (x+b)/10
  have hx : x≤18 := ha.1 x (by simp)
  have ht : bounded T.reverse := by
    intro a ham
    exact ha.1 a (by simp [List.mem_reverse.mp ham])
  have hb : b≤1 := exit_bound T.reverse f.highIn hh ht
  have hk : k≤1 := by dsimp [k]; omega
  have hnc := nine_carry c hc
  have hnk := nine_carry k hk
  have he := accepted_head_equations f H false c 9 9 (x::T) (y::Z)
    hc hh hH hm ha
  have hop0 : c+(9+k)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,k,b] using he.1
  have hopp : c+k=1 := by simpa only [hnk] using hop0
  have hd : (9+k)%10=9*c := by
    have hc' : c=0 ∨ c=1 := by omega
    rcases hc' with rfl|rfl <;> omega
  have hlo : digits (9::9::9::x::T) c =
      (9+c)%10::(9+c)%10::(9+c)%10::(x+c)%10::digits T ((x+c)/10) := by
    simp only [digits,hnc]
  have hhi : (digits (9::9::9::x::T).reverse f.highIn).reverse =
      (9+k)%10::(9+k)%10::(9+k)%10::(x+b)%10::
        (digits T.reverse f.highIn).reverse := by
    simp only [List.reverse_cons,digits_append,exit_append,digits,exitCarry,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,hnk,b,k]
  have hp := congrArg (fun A : List Nat => A.getD 3 0) ha.2.2.1
  refine ⟨hopp,?_⟩
  cases H <;>
    simp only [frameWindow,rightFrame,window,ite_self,hlo,hhi,hH,hm,
      Bool.false_eq_true,↓reduceIte,List.replicate_zero,List.replicate_succ,
      List.nil_append,List.cons_append,List.zipWith_cons_cons,
      List.getD_cons_succ,List.getD_cons_zero,hd] at hp ⊢
  all_goals exact hp.symm

private theorem second_bounds (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228)
    (x : Nat) (T : List Nat) (he : Q t=9::x::T) :
    x≤18 ∧ exitCarry T.reverse (tableFrame (t%76)).highIn≤1 := by
  have ha := (h t ht).2
  have hx : x≤18 := ha.1 x (by simp [he])
  have hT : bounded T.reverse := by
    intro a ham
    exact ha.1 a (by simp [he,List.mem_reverse.mp ham])
  exact ⟨hx,exit_bound T.reverse (tableFrame (t%76)).highIn
    (original_high_in_le (t%76) (Nat.mod_lt _ (by decide))) hT⟩

/-- The peeled local certificate uses actual rows0 through4 only.
It is not a returning-cap assertion about their tails. -/
theorem neutral_prefix_second_four_edges (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (x : Nat) (T : List Nat) (hroot : Q 0=9::x::T) :
    OpeningFour C x := by
  obtain ⟨x1,T1,e1⟩ := next_pair C Q h 0 (by decide) true (by decide) (by decide)
    x T hroot
  obtain ⟨x2,T2,e2⟩ := next_pair C Q h 1 (by decide) false (by decide) (by decide)
    x1 T1 e1
  obtain ⟨x3,T3,e3⟩ := next_pair C Q h 2 (by decide) true (by decide) (by decide)
    x2 T2 e2
  obtain ⟨x4,T4,e4⟩ := next_pair C Q h 3 (by decide) false (by decide) (by decide)
    x3 T3 e3
  let b0 := exitCarry T.reverse (tableFrame 0).highIn
  let b1 := exitCarry T1.reverse (tableFrame 1).highIn
  let b2 := exitCarry T2.reverse (tableFrame 2).highIn
  let b3 := exitCarry T3.reverse (tableFrame 3).highIn
  let b4 := exitCarry T4.reverse (tableFrame 4).highIn
  have hb0 := second_bounds C Q h 0 (by decide) x T hroot
  have hb1 := second_bounds C Q h 1 (by decide) x1 T1 e1
  have hb2 := second_bounds C Q h 2 (by decide) x2 T2 e2
  have hb3 := second_bounds C Q h 3 (by decide) x3 T3 e3
  have hb4 := second_bounds C Q h 4 (by decide) x4 T4 e4
  have ha0 : Accept (rightFrame (tableFrame 0) (C 0) (9*C 0) 9)
      (9::9::9::x::T) (9::9::9::x1::T1) := by
    simpa [hroot,e1] using (h 0 (by decide)).2
  have ha1 : Accept (rightFrame (tableFrame 1) (C 1) (9*C 1) 9)
      (9::9::9::x1::T1) (9::9::9::x2::T2) := by
    simpa [e1,e2] using (h 1 (by decide)).2
  have ha2 : Accept (rightFrame (tableFrame 2) (C 2) (9*C 2) 9)
      (9::9::9::x2::T2) (9::9::9::x3::T3) := by
    simpa [e2,e3] using (h 2 (by decide)).2
  have ha3 : Accept (rightFrame (tableFrame 3) (C 3) (9*C 3) 9)
      (9::9::9::x3::T3) (9::9::9::x4::T4) := by
    simpa [e3,e4] using (h 3 (by decide)).2
  have he0 := second_equations (tableFrame 0) true (C 0) x x1 T T1
    (h 0 (by decide)).1 (original_high_in_le 0 (by decide)) (by decide) (by decide) ha0
  have he1 := second_equations (tableFrame 1) false (C 1) x1 x2 T1 T2
    (h 1 (by decide)).1 (original_high_in_le 1 (by decide)) (by decide) (by decide) ha1
  have he2 := second_equations (tableFrame 2) true (C 2) x2 x3 T2 T3
    (h 2 (by decide)).1 (original_high_in_le 2 (by decide)) (by decide) (by decide) ha2
  have he3 := second_equations (tableFrame 3) false (C 3) x3 x4 T3 T4
    (h 3 (by decide)).1 (original_high_in_le 3 (by decide)) (by decide) (by decide) ha3
  have hop4 := returning_neutral_actual_opposition C Q h 4 (by decide)
  rw [e4] at hop4
  have hk4 : (x4+b4)/10≤1 := by
    have hx4 := hb4.1
    have hb4' : b4≤1 := hb4.2
    omega
  have he4 : C 4+(x4+b4)/10=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry] at hop4
    change C 4+(9+(x4+b4)/10)/10=1 at hop4
    simpa only [nine_carry _ hk4] using hop4
  exact ⟨x1,x2,x3,x4,b0,b1,b2,b3,b4,
    ⟨hb0.1,hb1.1,hb2.1,hb3.1,hb4.1⟩,
    ⟨hb0.2,hb1.2,hb2.2,hb3.2,hb4.2⟩,
    he0.1,he1.1,he2.1,he3.1,he4,he0.2,he1.2,he2.2,he3.2⟩

theorem fixed_zero_root_second (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (x : Nat) (T : List Nat) (hroot : Q 0=9::x::T) :
    x∈[4,5,6,7,9] :=
  local_zero_options x (neutral_prefix_second_four_edges (fixedCarry 0) Q h x T hroot)

theorem fixed_two_root_second (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 2) Q)
    (x : Nat) (T : List Nat) (hroot : Q 0=9::x::T) :
    x∈[9,11,12,13,14] :=
  local_two_options x (neutral_prefix_second_four_edges (fixedCarry 2) Q h x T hroot)

theorem fixed_root_second_options (offset : Nat) (hoff : offset=0 ∨ offset=2)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap (fixedCarry offset) Q)
    (x : Nat) (T : List Nat) (hroot : Q 0=9::x::T) :
    x∈[4,5,6,7,9,11,12,13,14] := by
  rcases hoff with rfl|rfl
  · have hs := fixed_zero_root_second Q h x T hroot
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs ⊢
    omega
  · have hs := fixed_two_root_second Q h x T hroot
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs ⊢
    omega

theorem fixed_root_second_ne_eight (offset : Nat) (hoff : offset=0 ∨ offset=2)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap (fixedCarry offset) Q)
    (T : List Nat) : Q 0≠9::8::T := by
  intro hroot
  have hs := fixed_root_second_options offset hoff Q h 8 T hroot
  simp at hs

theorem fixed_root_second_ne_ten (offset : Nat) (hoff : offset=0 ∨ offset=2)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap (fixedCarry offset) Q)
    (T : List Nat) : Q 0≠9::10::T := by
  intro hroot
  have hs := fixed_root_second_options offset hoff Q h 10 T hroot
  simp at hs

#print axioms neutral_prefix_second_four_edges
#print axioms fixed_zero_root_second
#print axioms fixed_two_root_second
#print axioms fixed_root_second_options
#print axioms fixed_root_second_ne_eight
#print axioms fixed_root_second_ne_ten
end NeutralNineCap.FixedCarrySecond
