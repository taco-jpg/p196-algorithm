import P196.Boundaries.UniformCaps.NeutralNineRightWidthSevenConstruction.RootCheck

/-! The first four actual nonmoving edges and phase-four opposition
restrict the free RIGHT root head for the two selected carry streams.
All tails and widths remain arbitrary. No first-defect index is fixed. -/
namespace NeutralNineCap.FixedCarryHead

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem row_cons (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228) :
    ∃ x T, Q t=x::T := by
  cases he : Q t with
  | nil =>
    exact False.elim (returning_neutral_rows_nonempty C Q h t ht he)
  | cons x T => exact ⟨x,T,rfl⟩

private theorem row_bounds (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (t : Nat) (ht : t<228)
    (x : Nat) (T : List Nat) (he : Q t=x::T) :
    x≤18 ∧ exitCarry T.reverse (tableFrame (t%76)).highIn≤1 := by
  have ha := (h t ht).2
  have hx : x≤18 := ha.1 x (by simp [he])
  have hT : bounded T.reverse := by
    intro a ham
    exact ha.1 a (by simp [he,List.mem_reverse.mp ham])
  exact ⟨hx,exit_bound T.reverse (tableFrame (t%76)).highIn
    (original_high_in_le (t%76) (Nat.mod_lt _ (by decide))) hT⟩

/-- Every quantity comes from the same actual row and its genuine tail. -/
private def FourEdges (C : Nat → Nat) (x : Nat) : Prop :=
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

private theorem opening_data (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (x : Nat) (T : List Nat)
    (hroot : Q 0=x::T) : FourEdges C x := by
  obtain ⟨x1,T1,e1⟩ := row_cons C Q h 1 (by decide)
  obtain ⟨x2,T2,e2⟩ := row_cons C Q h 2 (by decide)
  obtain ⟨x3,T3,e3⟩ := row_cons C Q h 3 (by decide)
  obtain ⟨x4,T4,e4⟩ := row_cons C Q h 4 (by decide)
  let b0 := exitCarry T.reverse (tableFrame 0).highIn
  let b1 := exitCarry T1.reverse (tableFrame 1).highIn
  let b2 := exitCarry T2.reverse (tableFrame 2).highIn
  let b3 := exitCarry T3.reverse (tableFrame 3).highIn
  let b4 := exitCarry T4.reverse (tableFrame 4).highIn
  have hb0 := row_bounds C Q h 0 (by decide) x T hroot
  have hb1 := row_bounds C Q h 1 (by decide) x1 T1 e1
  have hb2 := row_bounds C Q h 2 (by decide) x2 T2 e2
  have hb3 := row_bounds C Q h 3 (by decide) x3 T3 e3
  have hb4 := row_bounds C Q h 4 (by decide) x4 T4 e4
  have ha0 : Accept (rightFrame (tableFrame 0) (C 0) (9*C 0) 9)
      (9::9::x::T) (9::9::x1::T1) := by
    simpa [hroot,e1] using (h 0 (by decide)).2
  have ha1 : Accept (rightFrame (tableFrame 1) (C 1) (9*C 1) 9)
      (9::9::x1::T1) (9::9::x2::T2) := by
    simpa [e1,e2] using (h 1 (by decide)).2
  have ha2 : Accept (rightFrame (tableFrame 2) (C 2) (9*C 2) 9)
      (9::9::x2::T2) (9::9::x3::T3) := by
    simpa [e2,e3] using (h 2 (by decide)).2
  have ha3 : Accept (rightFrame (tableFrame 3) (C 3) (9*C 3) 9)
      (9::9::x3::T3) (9::9::x4::T4) := by
    simpa [e3,e4] using (h 3 (by decide)).2
  have he0 := accepted_head_equations (tableFrame 0) true false
    (C 0) x x1 T T1 (h 0 (by decide)).1
    (original_high_in_le 0 (by decide)) (by decide) (by decide) ha0
  have he1 := accepted_head_equations (tableFrame 1) false false
    (C 1) x1 x2 T1 T2 (h 1 (by decide)).1
    (original_high_in_le 1 (by decide)) (by decide) (by decide) ha1
  have he2 := accepted_head_equations (tableFrame 2) true false
    (C 2) x2 x3 T2 T3 (h 2 (by decide)).1
    (original_high_in_le 2 (by decide)) (by decide) (by decide) ha2
  have he3 := accepted_head_equations (tableFrame 3) false false
    (C 3) x3 x4 T3 T4 (h 3 (by decide)).1
    (original_high_in_le 3 (by decide)) (by decide) (by decide) ha3
  have hop4 := returning_neutral_actual_opposition C Q h 4 (by decide)
  rw [e4] at hop4
  have he4 : C 4+(x4+b4)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,b4] using hop4
  exact ⟨x1,x2,x3,x4,b0,b1,b2,b3,b4,
    ⟨hb0.1,hb1.1,hb2.1,hb3.1,hb4.1⟩,
    ⟨hb0.2,hb1.2,hb2.2,hb3.2,hb4.2⟩,
    he0.1,he1.1,he2.1,he3.1,he4,
    he0.2,he1.2,he2.2,he3.2⟩

private theorem offset_zero_arithmetic (x : Nat)
    (d : FourEdges (fixedCarry 0) x) :
    x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=9 := by
  rcases d with ⟨x1,x2,x3,x4,b0,b1,b2,b3,b4,hx,hb,
    op0,op1,op2,op3,op4,e0,e1,e2,e3⟩
  rcases hx with ⟨hx0,hx1,hx2,hx3,hx4⟩
  rcases hb with ⟨hb0,hb1,hb2,hb3,hb4⟩
  change 1+(x+b0)/10=1 at op0
  change 0+(x1+b1)/10=1 at op1
  change 0+(x2+b2)/10=1 at op2
  simp only [Nat.zero_add] at op1 op2
  change 1+(x3+b3)/10=1 at op3
  change 1+(x4+b4)/10=1 at op4
  change x1=(x+1)%10+9 at e0
  change x2=x1%10+(x1+b1)%10 at e1
  change x3=x2%10 at e2
  change x4=(x3+1)%10+(x3+b3)%10 at e3
  by_cases hx9 : x=9
  · omega
  · have hx8 : x≤8 := by omega
    have h1 : x1=x+10 := by omega
    have h2 : x2=2*x+b1 := by omega
    by_cases h29 : x2=9
    · have : x=4 := by omega
      omega
    · have h2lo : 10≤x2 := by omega
      have h3 : x3+10=x2 := by omega
      have h4 : x4=2*x3+b3+1 := by omega
      have h4hi : x4≤9 := by omega
      omega

private theorem offset_two_arithmetic (x : Nat)
    (d : FourEdges (fixedCarry 2) x) :
    x=9 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 := by
  rcases d with ⟨x1,x2,x3,x4,b0,b1,b2,b3,b4,hx,hb,
    op0,op1,op2,op3,op4,e0,e1,e2,e3⟩
  rcases hx with ⟨hx0,hx1,hx2,hx3,hx4⟩
  rcases hb with ⟨hb0,hb1,hb2,hb3,hb4⟩
  change 0+(x+b0)/10=1 at op0
  change 1+(x1+b1)/10=1 at op1
  change 1+(x2+b2)/10=1 at op2
  change 0+(x3+b3)/10=1 at op3
  change 0+(x4+b4)/10=1 at op4
  simp only [Nat.zero_add] at op0 op3 op4
  change x1=x%10 at e0
  change x2=(x1+1)%10+(x1+b1)%10 at e1
  change x3=(x2+1)%10+9 at e2
  change x4=x3%10+(x3+b3)%10 at e3
  by_cases hx9 : x=9
  · omega
  · have hx10 : 10≤x := by omega
    have h1 : x1+10=x := by omega
    have h2 : x2=2*x1+b1+1 := by omega
    by_cases h29 : x2=9
    · have : x=14 := by omega
      omega
    · have h2hi : x2≤8 := by omega
      have h3 : x3=x2+10 := by omega
      have h4 : x4=2*x2+b3 := by omega
      have h4lo : 9≤x4 := by omega
      omega

/-- Offset zero keeps its actual 1,0,0,1,1 opening inlets. -/
theorem fixed_zero_root_head (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (x : Nat) (T : List Nat) (hroot : Q 0=x::T) :
    x∈[4,5,6,7,9] := by
  have hs := offset_zero_arithmetic x (opening_data (fixedCarry 0) Q h x T hroot)
  simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using hs

/-- Offset two keeps its actual 0,1,1,0,0 opening inlets. -/
theorem fixed_two_root_head (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 2) Q)
    (x : Nat) (T : List Nat) (hroot : Q 0=x::T) :
    x∈[9,11,12,13,14] := by
  have hs := offset_two_arithmetic x (opening_data (fixedCarry 2) Q h x T hroot)
  simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using hs

/-- An all-width necessary condition within the two prescribed carry
subsets, with every original edge including227-to0 retained. -/
theorem fixed_root_head_options (offset : Nat) (hoff : offset=0 ∨ offset=2)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap (fixedCarry offset) Q)
    (x : Nat) (T : List Nat) (hroot : Q 0=x::T) :
    x∈[4,5,6,7,9,11,12,13,14] := by
  rcases hoff with rfl|rfl
  · have hs := fixed_zero_root_head Q h x T hroot
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs ⊢
    omega
  · have hs := fixed_two_root_head Q h x T hroot
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs ⊢
    omega

theorem fixed_root_head_ne_eight (offset : Nat) (hoff : offset=0 ∨ offset=2)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap (fixedCarry offset) Q)
    (T : List Nat) : Q 0≠8::T := by
  intro hroot
  have hs := fixed_root_head_options offset hoff Q h 8 T hroot
  simp at hs

theorem fixed_root_head_ne_ten (offset : Nat) (hoff : offset=0 ∨ offset=2)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap (fixedCarry offset) Q)
    (T : List Nat) : Q 0≠10::T := by
  intro hroot
  have hs := fixed_root_head_options offset hoff Q h 10 T hroot
  simp at hs

#print axioms fixed_zero_root_head
#print axioms fixed_two_root_head
#print axioms fixed_root_head_options
#print axioms fixed_root_head_ne_eight
#print axioms fixed_root_head_ne_ten
end NeutralNineCap.FixedCarryHead
