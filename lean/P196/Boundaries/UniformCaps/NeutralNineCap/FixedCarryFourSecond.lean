import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerOpening
import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryOpeningTrace
import Lean

/-!
The first free cell four forces the actual second cell to be nine.
Only original coupled pair equations and the actual phase-two opposition
are used. The tail is arbitrary, and all original 228 edges remain premises.
-/
namespace NeutralNineCap.FixedCarryFourSecond

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

macro "acceptedHeadFourPairBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerOpening
    `NeutralNineCap.FixedCarryFourSpacerOpening.pair_bounds))

macro "acceptedHeadFourPairStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerOpening
    `NeutralNineCap.FixedCarryFourSpacerOpening.pair_step))

macro "acceptedHeadFourRowPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerOpening
    `NeutralNineCap.FixedCarryFourSpacerOpening.row_pair))

private abbrev headAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).headD 0
private abbrev secondAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).tail.headD 0
private abbrev restAt (Q : Nat → List Nat) (t : Nat) : List Nat := (Q t).tail.tail
private abbrev restCarry (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (restAt Q t).reverse (tableFrame (t%76)).highIn

private theorem four_heads (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u : Nat) (T : List Nat) (hroot : Q 0=4::u::T) :
    headAt Q 1=14 ∧ headAt Q 2=9 := by
  have hs := FixedCarryOpeningTrace.fixed_zero_opening_heads Q h
  change [headAt Q 0,headAt Q 1,headAt Q 2,headAt Q 3,
    headAt Q 4,headAt Q 5,headAt Q 6,headAt Q 7]∈
    [[4,14,9,9,9,9,9,9],[5,15,11,1,4,14,9,9],
     [6,16,13,3,7,17,14,4],[7,17,14,4,9,9,9,9],
     [9,9,9,9,9,9,9,9]] at hs
  have hx0 : headAt Q 0=4 := by simp [headAt,hroot]
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,
    or_false,List.cons.injEq] at hs
  omega

private theorem four_second_arithmetic (u v w b c d : Nat)
    (hu : u≤18) (hv : v≤18) (hw : w≤18)
    (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (e0 : v=u%10+(4+(u+b)/10)%10)
    (e1 : 9=4+(14+(v+c)/10)%10)
    (e2 : w=(v+1)%10+(v+c)%10)
    (op : (9+(w+d)/10)/10=1) : u=9 := by
  have hq0 : (u+b)/10≤1 := by omega
  have hmod0 : (4+(u+b)/10)%10=4+(u+b)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod0] at e0
  have hv14 : v≤14 := by omega
  have hk : (v+c)/10=1 := by omega
  have hw9 : 9≤w := by omega
  have heq : v=14 := by omega
  omega

/-- An arbitrary tail behind an initial four must have second cell nine.
The phase-one head and phase-two opposition refer to the same actual row. -/
theorem fixed_zero_four_second (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u : Nat) (T : List Nat) (hroot : Q 0=4::u::T) : u=9 := by
  have hw : 2≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_cons]
    omega
  obtain ⟨hx1,hx2⟩ := four_heads Q h u T hroot
  have hx0 : headAt Q 0=4 := by simp [headAt,hroot]
  have hu0 : secondAt Q 0=u := by simp [secondAt,hroot]
  have hb0 := acceptedHeadFourPairBounds (fixedCarry 0) Q h hw 0 (by decide)
  have hb1 := acceptedHeadFourPairBounds (fixedCarry 0) Q h hw 1 (by decide)
  have hb2 := acceptedHeadFourPairBounds (fixedCarry 0) Q h hw 2 (by decide)
  change headAt Q 0≤18 ∧ secondAt Q 0≤18 ∧ restCarry Q 0≤1 at hb0
  change headAt Q 1≤18 ∧ secondAt Q 1≤18 ∧ restCarry Q 1≤1 at hb1
  change headAt Q 2≤18 ∧ secondAt Q 2≤18 ∧ restCarry Q 2≤1 at hb2
  have e0 := acceptedHeadFourPairStep (fixedCarry 0) Q h hw
    0 (by decide) true (by decide) (by decide)
  have e1 := acceptedHeadFourPairStep (fixedCarry 0) Q h hw
    1 (by decide) false (by decide) (by decide)
  have u0 := e0.2
  change secondAt Q 1=(secondAt Q 0+(headAt Q 0+1)/10)%10+
    (headAt Q 0+(secondAt Q 0+restCarry Q 0)/10)%10 at u0
  rw [hx0,hu0] at u0
  have x1 := e1.1
  change headAt Q 2=headAt Q 1%10+
    (headAt Q 1+(secondAt Q 1+restCarry Q 1)/10)%10 at x1
  rw [hx1,hx2] at x1
  have u1 := e1.2
  change secondAt Q 2=(secondAt Q 1+headAt Q 1/10)%10+
    (secondAt Q 1+restCarry Q 1)%10 at u1
  rw [hx1] at u1
  have hrow2 : Q 2=headAt Q 2::secondAt Q 2::restAt Q 2 :=
    acceptedHeadFourRowPair (fixedCarry 0) Q h hw 2 (by decide)
  have hop2 := returning_neutral_actual_opposition (fixedCarry 0) Q h 2 (by decide)
  rw [hrow2] at hop2
  change 0+exitCarry (headAt Q 2::secondAt Q 2::restAt Q 2).reverse
    (tableFrame 2).highIn=1 at hop2
  have op2 : (headAt Q 2+(secondAt Q 2+restCarry Q 2)/10)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.zero_add,restCarry]
      using hop2
  rw [hx2] at op2
  have hu : u≤18 := by rw [hu0] at hb0; exact hb0.2.1
  change secondAt Q 1=u%10+(4+(u+restCarry Q 0)/10)%10 at u0
  change 9=4+(14+(secondAt Q 1+restCarry Q 1)/10)%10 at x1
  change secondAt Q 2=(secondAt Q 1+1)%10+
    (secondAt Q 1+restCarry Q 1)%10 at u1
  exact four_second_arithmetic u (secondAt Q 1) (secondAt Q 2)
    (restCarry Q 0) (restCarry Q 1) (restCarry Q 2)
    hu hb1.2.1 hb2.2.1 hb0.2.2 hb1.2.2 hb2.2.2 u0 x1 u1 op2

/-- Both constraints are on the original tail, without a peeled return. -/
theorem fixed_zero_four_second_and_exit (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u : Nat) (T : List Nat) (hroot : Q 0=4::u::T) :
    u=9 ∧ exitCarry T.reverse (tableFrame 0).highIn=1 := by
  have hu := fixed_zero_four_second Q h u T hroot
  refine ⟨hu,?_⟩
  subst u
  exact FixedCarryFourSpacerOpening.fixed_zero_four_nine_rest_exit Q h T hroot

#print axioms fixed_zero_four_second
#print axioms fixed_zero_four_second_and_exit

end NeutralNineCap.FixedCarryFourSecond
