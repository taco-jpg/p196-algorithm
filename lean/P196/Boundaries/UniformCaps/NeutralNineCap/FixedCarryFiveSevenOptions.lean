import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFiveSevenPairs

/-!
Necessary second-cell restrictions for the remaining fixedCarry 0 heads 5 and 7.
The head trajectory and every second-cell equation refer to the same actual
rows and reverse-rest carries. These are necessary conditions for the full
original return, with arbitrary remaining tail. No root census is performed.
-/
namespace NeutralNineCap.FixedCarryFiveSevenOptions

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private abbrev headAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).headD 0
private abbrev secondAt (Q : Nat → List Nat) (t : Nat) : Nat := (Q t).tail.headD 0
private abbrev restAt (Q : Nat → List Nat) (t : Nat) : List Nat := (Q t).tail.tail
private abbrev restCarry (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (restAt Q t).reverse (tableFrame (t%76)).highIn

private theorem selected_heads (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (x u : Nat) (T : List Nat) (hroot : Q 0=x::u::T) :
    (x=5 → headAt Q 1=15 ∧ headAt Q 2=11 ∧ headAt Q 3=1 ∧ headAt Q 4=4) ∧
    (x=7 → headAt Q 1=17 ∧ headAt Q 2=14 ∧ headAt Q 3=4 ∧ headAt Q 4=9) := by
  have hs := FixedCarryOpeningTrace.fixed_zero_opening_heads Q h
  change [headAt Q 0,headAt Q 1,headAt Q 2,headAt Q 3,
    headAt Q 4,headAt Q 5,headAt Q 6,headAt Q 7]∈
    [[4,14,9,9,9,9,9,9],[5,15,11,1,4,14,9,9],
     [6,16,13,3,7,17,14,4],[7,17,14,4,9,9,9,9],
     [9,9,9,9,9,9,9,9]] at hs
  have hx0 : headAt Q 0=x := by simp [headAt,hroot]
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,
    or_false,List.cons.injEq] at hs
  constructor <;> intro hx <;> omega

private theorem five_second_arithmetic (u v w z b c d e : Nat)
    (hu : u≤18) (hv : v≤18) (hw : w≤18) (hz : z≤18)
    (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (e0 : v=u%10+(5+(u+b)/10)%10)
    (x1 : 11=5+(15+(v+c)/10)%10)
    (e1 : w=(v+1)%10+(v+c)%10)
    (e2 : z=(w+1)%10+(11+(w+d)/10)%10)
    (x3 : 4=2+(1+(z+e)/10)%10) : u∈[8,17] := by
  have hq0 : (u+b)/10≤1 := by omega
  have hq2 : (w+d)/10≤1 := by omega
  have hmod0 : (5+(u+b)/10)%10=5+(u+b)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hmod2 : (11+(w+d)/10)%10=1+(w+d)/10 := by omega
  rw [hmod0] at e0
  rw [hmod2] at e2
  have hk1 : (v+c)/10=1 := by omega
  have hk3 : (z+e)/10=1 := by omega
  have hvb : 9≤v ∧ v≤15 := by omega
  have hwhi : w≤12 := by omega
  have hzlo : 9≤z := by omega
  have hwb : 7≤w ∧ w≤8 := by omega
  have hveq : v=13 := by omega
  simp only [List.mem_cons,List.mem_singleton]
  have hq0cases : (u+b)/10=0 ∨ (u+b)/10=1 := by omega
  rcases hq0cases with hq0zero|hq0one <;> omega

private theorem seven_second_arithmetic (u v w z b c d e : Nat)
    (hu : u≤18) (hv : v≤18) (hw : w≤18) (hz : z≤18)
    (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (e0 : v=u%10+(7+(u+b)/10)%10)
    (x1 : 14=7+(17+(v+c)/10)%10)
    (e1 : w=(v+1)%10+(v+c)%10)
    (e2 : z=(w+1)%10+(14+(w+d)/10)%10)
    (x3 : 9=5+(4+(z+e)/10)%10) : u∈[2,11] := by
  have hq0 : (u+b)/10≤1 := by omega
  have hq2 : (w+d)/10≤1 := by omega
  have hmod0 : (7+(u+b)/10)%10=7+(u+b)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hmod2 : (14+(w+d)/10)%10=4+(w+d)/10 := by omega
  rw [hmod0] at e0
  rw [hmod2] at e2
  have hk1 : (v+c)/10=0 := by omega
  have hk3 : (z+e)/10=0 := by omega
  have hvb : 7≤v ∧ v≤9 := by omega
  have hzhi : z≤9 := by omega
  have hveq : v=9 := by
    have hvCases : v=7 ∨ v=8 ∨ v=9 := by omega
    rcases hvCases with hv7|hv8|hv9
    · subst v
      have hcCases : c=0 ∨ c=1 := by omega
      have hdCases : d=0 ∨ d=1 := by omega
      rcases hcCases with rfl|rfl <;> rcases hdCases with rfl|rfl <;> omega
    · subst v
      have hcCases : c=0 ∨ c=1 := by omega
      have hdCases : d=0 ∨ d=1 := by omega
      rcases hcCases with rfl|rfl <;> rcases hdCases with rfl|rfl <;> omega
    · exact hv9
  simp only [List.mem_cons,List.mem_singleton]
  have hq0cases : (u+b)/10=0 ∨ (u+b)/10=1 := by omega
  rcases hq0cases with hq0zero|hq0one <;> omega

/-- Necessary actual second-cell options for head five. -/
theorem fixed_zero_five_second_options (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u : Nat) (T : List Nat) (hroot : Q 0=5::u::T) :
    u∈[8,17] := by
  have hw : 2≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_cons]
    omega
  obtain ⟨hx1,hx2,hx3,hx4⟩ := (selected_heads Q h 5 u T hroot).1 rfl
  have hx0 : headAt Q 0=5 := by simp [headAt,hroot]
  have hu0 : secondAt Q 0=u := by simp [secondAt,hroot]
  have b0 := acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 0 (by decide)
  have b1 := acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 1 (by decide)
  have b2 := acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 2 (by decide)
  have b3 := acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 3 (by decide)
  have hu0b : secondAt Q 0≤18 := b0.2.1
  have hu : u≤18 := by simpa only [hu0] using hu0b
  have hu1b : secondAt Q 1≤18 := b1.2.1
  have hu2b : secondAt Q 2≤18 := b2.2.1
  have hu3b : secondAt Q 3≤18 := b3.2.1
  have hb0 : restCarry Q 0≤1 := b0.2.2
  have hb1 : restCarry Q 1≤1 := b1.2.2
  have hb2 : restCarry Q 2≤1 := b2.2.2
  have hb3 : restCarry Q 3≤1 := b3.2.2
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
  change secondAt Q 1=u%10+(5+(u+restCarry Q 0)/10)%10 at u0
  have x1 := e1.1
  change headAt Q 2=headAt Q 1%10+
    (headAt Q 1+(secondAt Q 1+restCarry Q 1)/10)%10 at x1
  rw [hx1,hx2] at x1
  change 11=5+(15+(secondAt Q 1+restCarry Q 1)/10)%10 at x1
  have u1 := e1.2
  change secondAt Q 2=(secondAt Q 1+headAt Q 1/10)%10+
    (secondAt Q 1+restCarry Q 1)%10 at u1
  rw [hx1] at u1
  change secondAt Q 2=(secondAt Q 1+1)%10+
    (secondAt Q 1+restCarry Q 1)%10 at u1
  have u2 := e2.2
  change secondAt Q 3=(secondAt Q 2+headAt Q 2/10)%10+
    (headAt Q 2+(secondAt Q 2+restCarry Q 2)/10)%10 at u2
  rw [hx2] at u2
  change secondAt Q 3=(secondAt Q 2+1)%10+
    (11+(secondAt Q 2+restCarry Q 2)/10)%10 at u2
  have x3 := e3.1
  change headAt Q 4=(headAt Q 3+1)%10+
    (headAt Q 3+(secondAt Q 3+restCarry Q 3)/10)%10 at x3
  rw [hx3,hx4] at x3
  change 4=2+(1+(secondAt Q 3+restCarry Q 3)/10)%10 at x3
  exact five_second_arithmetic u (secondAt Q 1) (secondAt Q 2) (secondAt Q 3)
    (restCarry Q 0) (restCarry Q 1) (restCarry Q 2) (restCarry Q 3)
    hu hu1b hu2b hu3b hb0 hb1 hb2 hb3 u0 x1 u1 u2 x3

/-- Necessary actual second-cell options for head seven. -/
theorem fixed_zero_seven_second_options (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q)
    (u : Nat) (T : List Nat) (hroot : Q 0=7::u::T) :
    u∈[2,11] := by
  have hw : 2≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_cons]
    omega
  obtain ⟨hx1,hx2,hx3,hx4⟩ := (selected_heads Q h 7 u T hroot).2 rfl
  have hx0 : headAt Q 0=7 := by simp [headAt,hroot]
  have hu0 : secondAt Q 0=u := by simp [secondAt,hroot]
  have b0 := acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 0 (by decide)
  have b1 := acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 1 (by decide)
  have b2 := acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 2 (by decide)
  have b3 := acceptedFourSpacerPairBounds (fixedCarry 0) Q h hw 3 (by decide)
  have hu0b : secondAt Q 0≤18 := b0.2.1
  have hu : u≤18 := by simpa only [hu0] using hu0b
  have hu1b : secondAt Q 1≤18 := b1.2.1
  have hu2b : secondAt Q 2≤18 := b2.2.1
  have hu3b : secondAt Q 3≤18 := b3.2.1
  have hb0 : restCarry Q 0≤1 := b0.2.2
  have hb1 : restCarry Q 1≤1 := b1.2.2
  have hb2 : restCarry Q 2≤1 := b2.2.2
  have hb3 : restCarry Q 3≤1 := b3.2.2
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
  change secondAt Q 1=u%10+(7+(u+restCarry Q 0)/10)%10 at u0
  have x1 := e1.1
  change headAt Q 2=headAt Q 1%10+
    (headAt Q 1+(secondAt Q 1+restCarry Q 1)/10)%10 at x1
  rw [hx1,hx2] at x1
  change 14=7+(17+(secondAt Q 1+restCarry Q 1)/10)%10 at x1
  have u1 := e1.2
  change secondAt Q 2=(secondAt Q 1+headAt Q 1/10)%10+
    (secondAt Q 1+restCarry Q 1)%10 at u1
  rw [hx1] at u1
  change secondAt Q 2=(secondAt Q 1+1)%10+
    (secondAt Q 1+restCarry Q 1)%10 at u1
  have u2 := e2.2
  change secondAt Q 3=(secondAt Q 2+headAt Q 2/10)%10+
    (headAt Q 2+(secondAt Q 2+restCarry Q 2)/10)%10 at u2
  rw [hx2] at u2
  change secondAt Q 3=(secondAt Q 2+1)%10+
    (14+(secondAt Q 2+restCarry Q 2)/10)%10 at u2
  have x3 := e3.1
  change headAt Q 4=(headAt Q 3+1)%10+
    (headAt Q 3+(secondAt Q 3+restCarry Q 3)/10)%10 at x3
  rw [hx3,hx4] at x3
  change 9=5+(4+(secondAt Q 3+restCarry Q 3)/10)%10 at x3
  exact seven_second_arithmetic u (secondAt Q 1) (secondAt Q 2) (secondAt Q 3)
    (restCarry Q 0) (restCarry Q 1) (restCarry Q 2) (restCarry Q 3)
    hu hu1b hu2b hu3b hb0 hb1 hb2 hb3 u0 x1 u1 u2 x3

#print axioms fixed_zero_five_second_options
#print axioms fixed_zero_seven_second_options

end NeutralNineCap.FixedCarryFiveSevenOptions
