import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerOpening
import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryOpeningTrace

/-!
Two same-row opening exclusions for the selected fixedCarry 0 stream.
An arbitrary tail cannot follow the initial pairs 5,9 or 7,9. The accepted
eight-head trajectory and the accepted actual second-cell equations are used
together; their reverse-tail quotients are not chosen independently.
No finite root check, returning peeled tail or complement construction is used.
-/
namespace NeutralNineCap.FixedCarryFiveSevenPairs

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- These exact private declarations belong to the already accepted Opening
-- module. The macros only name the imported proof constants.
macro "acceptedFourSpacerPairBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerOpening
    `NeutralNineCap.FixedCarryFourSpacerOpening.pair_bounds))

macro "acceptedFourSpacerPairStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerOpening
    `NeutralNineCap.FixedCarryFourSpacerOpening.pair_step))

private abbrev headAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).headD 0
private abbrev secondAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).tail.headD 0
private abbrev restAt (Q : Nat → List Nat) (t : Nat) : List Nat := (Q t).tail.tail
private abbrev restCarry (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (restAt Q t).reverse (tableFrame (t%76)).highIn

private theorem five_heads (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (T : List Nat) (hroot : Q 0=5::9::T) :
    headAt Q 1=15 ∧ headAt Q 2=11 ∧ headAt Q 3=1 ∧ headAt Q 4=4 := by
  have hs := FixedCarryOpeningTrace.fixed_zero_opening_heads Q h
  change [headAt Q 0,headAt Q 1,headAt Q 2,headAt Q 3,
    headAt Q 4,headAt Q 5,headAt Q 6,headAt Q 7]∈
    [[4,14,9,9,9,9,9,9],[5,15,11,1,4,14,9,9],
     [6,16,13,3,7,17,14,4],[7,17,14,4,9,9,9,9],
     [9,9,9,9,9,9,9,9]] at hs
  have hx0 : headAt Q 0=5 := by simp [headAt,hroot]
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,
    or_false,List.cons.injEq] at hs
  omega

private theorem seven_heads (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (T : List Nat) (hroot : Q 0=7::9::T) :
    headAt Q 1=17 ∧ headAt Q 2=14 := by
  have hs := FixedCarryOpeningTrace.fixed_zero_opening_heads Q h
  change [headAt Q 0,headAt Q 1,headAt Q 2,headAt Q 3,
    headAt Q 4,headAt Q 5,headAt Q 6,headAt Q 7]∈
    [[4,14,9,9,9,9,9,9],[5,15,11,1,4,14,9,9],
     [6,16,13,3,7,17,14,4],[7,17,14,4,9,9,9,9],
     [9,9,9,9,9,9,9,9]] at hs
  have hx0 : headAt Q 0=7 := by simp [headAt,hroot]
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,
    or_false,List.cons.injEq] at hs
  omega

/-- The head-five trajectory needs a reverse carry at phase three that its
actual second cell cannot supply when the root's second cell is nine. -/
theorem fixed_zero_five_nine_impossible (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q) (T : List Nat) :
    Q 0≠5::9::T := by
  intro hroot
  have hw : 2≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_cons]
    omega
  obtain ⟨hx1,hx2,hx3,hx4⟩ := five_heads Q h T hroot
  have hx0 : headAt Q 0=5 := by simp [headAt,hroot]
  have hu0 : secondAt Q 0=9 := by simp [secondAt,hroot]
  have hb0 : restCarry Q 0≤1 :=
    (acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 0 (by decide)).2.2
  have hb1 : restCarry Q 1≤1 :=
    (acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 1 (by decide)).2.2
  have hb2 : restCarry Q 2≤1 :=
    (acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 2 (by decide)).2.2
  have hb3 : restCarry Q 3≤1 :=
    (acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 3 (by decide)).2.2
  have e0 := acceptedFourSpacerPairStep (fixedCarry 0) Q h hw
    0 (by decide) true (by decide) (by decide)
  have e1 := acceptedFourSpacerPairStep (fixedCarry 0) Q h hw
    1 (by decide) false (by decide) (by decide)
  have e2 := acceptedFourSpacerPairStep (fixedCarry 0) Q h hw
    2 (by decide) true (by decide) (by decide)
  have e3 := acceptedFourSpacerPairStep (fixedCarry 0) Q h hw
    3 (by decide) false (by decide) (by decide)
  have u0 := e0.2
  change secondAt Q 1=(secondAt Q 0+(headAt Q 0+1)/10)%10+
    (headAt Q 0+(secondAt Q 0+restCarry Q 0)/10)%10 at u0
  rw [hx0,hu0] at u0
  have hu1 : 14≤secondAt Q 1 ∧ secondAt Q 1≤15 := by omega
  have u1 := e1.2
  change secondAt Q 2=(secondAt Q 1+headAt Q 1/10)%10+
    (secondAt Q 1+restCarry Q 1)%10 at u1
  rw [hx1] at u1
  have hu2 : 9≤secondAt Q 2 ∧ secondAt Q 2≤12 := by omega
  have u2 := e2.2
  change secondAt Q 3=(secondAt Q 2+headAt Q 2/10)%10+
    (headAt Q 2+(secondAt Q 2+restCarry Q 2)/10)%10 at u2
  rw [hx2] at u2
  have hu3 : secondAt Q 3≤5 := by omega
  have hk3 : (secondAt Q 3+restCarry Q 3)/10=0 := by omega
  have x3 := e3.1
  change headAt Q 4=(headAt Q 3+1)%10+
    (headAt Q 3+(secondAt Q 3+restCarry Q 3)/10)%10 at x3
  rw [hx3,hx4,hk3] at x3
  omega

/-- The head-seven trajectory needs the phase-one reverse quotient to be
zero, while its actual second cell is already at least sixteen. -/
theorem fixed_zero_seven_nine_impossible (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q) (T : List Nat) :
    Q 0≠7::9::T := by
  intro hroot
  have hw : 2≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_cons]
    omega
  obtain ⟨hx1,hx2⟩ := seven_heads Q h T hroot
  have hx0 : headAt Q 0=7 := by simp [headAt,hroot]
  have hu0 : secondAt Q 0=9 := by simp [secondAt,hroot]
  have hb0 : restCarry Q 0≤1 :=
    (acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 0 (by decide)).2.2
  have hb1 : restCarry Q 1≤1 :=
    (acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 1 (by decide)).2.2
  have e0 := acceptedFourSpacerPairStep (fixedCarry 0) Q h hw
    0 (by decide) true (by decide) (by decide)
  have e1 := acceptedFourSpacerPairStep (fixedCarry 0) Q h hw
    1 (by decide) false (by decide) (by decide)
  have u0 := e0.2
  change secondAt Q 1=(secondAt Q 0+(headAt Q 0+1)/10)%10+
    (headAt Q 0+(secondAt Q 0+restCarry Q 0)/10)%10 at u0
  rw [hx0,hu0] at u0
  have hu1 : 16≤secondAt Q 1 ∧ secondAt Q 1≤17 := by omega
  have hk1 : (secondAt Q 1+restCarry Q 1)/10=1 := by omega
  have x1 := e1.1
  change headAt Q 2=headAt Q 1%10+
    (headAt Q 1+(secondAt Q 1+restCarry Q 1)/10)%10 at x1
  rw [hx1,hx2,hk1] at x1
  omega

#print axioms fixed_zero_five_nine_impossible
#print axioms fixed_zero_seven_nine_impossible

end NeutralNineCap.FixedCarryFiveSevenPairs
