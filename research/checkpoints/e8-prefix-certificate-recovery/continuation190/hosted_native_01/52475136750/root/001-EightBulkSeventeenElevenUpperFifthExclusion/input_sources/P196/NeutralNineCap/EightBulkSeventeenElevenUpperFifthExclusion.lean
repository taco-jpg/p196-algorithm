import P196.NeutralNineCap.EightBulkSeventeenElevenProfile
import P196.NeutralNineCap.EightBulkLateTwentyEightCorrelatedProfile

/-! Original phase17 [q,11,6,5,5], 13<=q<=15 forces an incompatible
phase25 penultimate under the same complete positive return.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkSeventeenElevenUpperFifthExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkSeventeenElevenProfile
open NeutralNineCap.EightBulkLateTwentyEightCorrelatedProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000
macro "existingElevenUpperActualStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTwentyEightBoundary
    `NeutralNineCap.EightBulkLateTwentyEightBoundary.actual_tail_equation))

private theorem first_nineteen_values (q n u z c w : Nat)
    (hq : 13≤q ∧ q≤15) (hn : n≤1) (hu : u≤1) (hw : w≤1)
    (hz : z=(q+n)%10+(q+1)%10)
    (hc : c=3+(z+u)/10+z%10)
    (zero : (c+w)/10=0) : c=4 ∨ c=5 ∨ c=6 := by
  have qs : q=13 ∨ q=14 ∨ q=15 := by omega
  have ns : n=0 ∨ n=1 := by omega
  have us : u=0 ∨ u=1 := by omega
  rcases qs with rfl | rfl | rfl <;>
    rcases ns with rfl | rfl <;>
    rcases us with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hz <;>
    subst z <;> simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hc <;>
    omega

private theorem twenty_one_values (c w v d e r : Nat)
    (hc : c=4 ∨ c=5 ∨ c=6) (hw : w≤1) (hv : v≤1) (hr : r≤1)
    (hd : d=2*c+w)
    (he : e=(14+(d+v)/10)%10+(d+1)%10)
    (one : (e+r)/10=1) :
    e=13 ∨ (e=9 ∧ r=1) := by
  have ws : w=0 ∨ w=1 := by omega
  rcases hc with rfl | rfl | rfl <;>
    rcases ws with rfl | rfl <;>
    simp only [Nat.reduceMul,Nat.reduceAdd] at hd <;>
    subst d <;> omega

private theorem twenty_three_values (e r u d v c w : Nat)
    (he : e=13 ∨ (e=9 ∧ r=1))
    (hr : r≤1) (hu : u≤1) (hv : v≤1) (hw : w≤1)
    (hd : d=(e+r)%10+e%10)
    (hvEq : v=(d+u)/10)
    (hc : c=(13+v)%10+(d+1)%10)
    (zero : (c+w)/10=0) : c=3 ∨ c=4 := by
  rcases he with thirteen | nine
  · have e13 : e=13 := thirteen
    have dr : d=6+r := by omega
    have v0 : v=0 := by omega
    have cr : c=10+r := by omega
    omega
  · rcases nine with ⟨e9,r1⟩
    have d9 : d=9 := by simpa only [e9,r1] using hd
    omega

private theorem twenty_five_conflict (c w u d v p : Nat)
    (hc : c=3 ∨ c=4) (hw : w≤1) (hu : u≤1)
    (hd : d=(c+w)%10+c%10)
    (hv : v=(d+u)/10)
    (hp : p=(10+v)%10+(d+1)%10)
    (allowed : p=2 ∨ p=4 ∨ p=6) : False := by
  have ws : w=0 ∨ w=1 := by omega
  rcases hc with rfl | rfl <;>
    rcases ws with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hd <;>
    subst d <;> omega


/-- The whole actual branch is impossible at every allowed cap width. -/
theorem returning_phase_seventeen_eleven_upper_fifth_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (upper : 13≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 5 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 5≤15)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 4=11)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 2=5)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 1=5) : False := by
  have tr := actual_tail_trace k R hk h hw
  let A := tailCell k R
  let L := tailLow k R
  let H := tailHigh k R
  change TailTrace A L H at tr
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have qBound : 13≤A 17 1 ∧ A 17 1≤15 := by
    simpa only [A,cap 17 1 (by decide)] using upper
  have a172 : A 17 2=11 := (cap 17 2 (by decide)).trans a2
  have a173 : A 17 3=6 := (cap 17 3 (by decide)).trans a3
  have a174 : A 17 4=5 := (cap 17 4 (by decide)).trans a4
  have a175 : A 17 5=5 := (cap 17 5 (by decide)).trans a5
  have l172 : L 17 2=1 := by
    have eqn := tr.low 17 1 (by decide)
    have bit := tr.low_bound 17 1
    change L 17 (1+1)=(A 17 1+L 17 1)/10 at eqn
    simp only [Nat.reduceAdd] at eqn
    omega
  have profile := returning_phase_seventeen_eleven_correlated_profile
    k R hk h hw a2 a3 a4 a5
  have later :
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=6 ∧
      L 21 4=1 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=5 ∧
      L 23 4=0 ∧
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=10 := by
    rcases profile.2.2.1 with zero | one
    · have impossible : L 17 2=0 := zero.1
      omega
    · exact one.2
  have zero193 : L 19 3=0 := profile.1
  have a214 : A 21 4=6 := (cap 21 4 (by decide)).trans later.1
  have a215 : A 21 5=5 := (cap 21 5 (by decide)).trans profile.2.1
  have a234 : A 23 4=5 := (cap 23 4 (by decide)).trans later.2.2.1
  have a244 : A 24 4=10 := (cap 24 4 (by decide)).trans later.2.2.2.2
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by simpa [a175,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by simpa [a174,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by simpa [a173,h174] using tr.high 17 3 (by decide)
  have h172 : H 17 2=1 := by simpa [a172,h173] using tr.high 17 2 (by decide)
  have l173 : L 17 3=1 := by simpa [a172,l172] using tr.low 17 2 (by decide)
  have l174 : L 17 4=0 := by simpa [a173,l173] using tr.low 17 3 (by decide)
  have l175 : L 17 5=0 := by simpa [a174,l174] using tr.low 17 4 (by decide)
  have b1 : A 18 1=(A 17 1+L 17 1)%10+(A 17 1+1)%10 := by
    simpa only [h172,Nat.reduceAdd] using tr.odd 17 (by decide) 1 (by decide)
  have b2 : A 18 2=3 := by simpa [a172,l172,h173] using tr.odd 17 (by decide) 2 (by decide)
  have b3 : A 18 3=13 := by simpa [a173,l173,h174] using tr.odd 17 (by decide) 3 (by decide)
  have b4 : A 18 4=10 := by simpa [a174,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by simpa [a175,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by simpa [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by simpa [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=1 := by simpa [b3,h184] using tr.high 18 3 (by decide)
  have h182 : H 18 2=0 := by simpa [b2,h183] using tr.high 18 2 (by decide)
  have l182 : L 18 2=(A 18 1+L 18 1)/10 := tr.low 18 1 (by decide)
  have l183 : L 18 3=0 := by
    have eqn := tr.low 18 2 (by decide)
    have bit := tr.low_bound 18 2
    change L 18 (2+1)=(A 18 2+L 18 2)/10 at eqn
    simp only [Nat.reduceAdd] at eqn
    rw [b2] at eqn
    omega
  have l184 : L 18 4=1 := by simpa [b3,l183] using tr.low 18 3 (by decide)
  have l185 : L 18 5=1 := by simpa [b4,l184] using tr.low 18 4 (by decide)


  have c2 : A 19 2=3+(A 18 1+L 18 1)/10+A 18 1%10 := by
    have eqn := tr.even 18 (by decide) 2 (by decide) (by decide)
    have bit := tr.low_bound 18 2
    have small : (3+L 18 2)%10=3+L 18 2 := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceAdd,Nat.reduceSub,b2,h182,Nat.add_zero] at eqn
    rw [small,l182] at eqn
    exact eqn
  have c3 : A 19 3=7 := by
    simpa [b3,l183,b2,h183] using tr.even 18 (by decide) 3 (by decide) (by decide)
  have c4 : A 19 4=5 := by
    simpa [b4,l184,b3,h184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by
    simpa [b5,l185,b4,h185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have scan19 : (A 19 2+L 19 2)/10=0 :=
    (tr.low 19 2 (by decide)).symm.trans zero193
  have cValues : A 19 2=4 ∨ A 19 2=5 ∨ A 19 2=6 :=
    first_nineteen_values (A 17 1) (L 17 1) (L 18 1) (A 18 1)
      (A 19 2) (L 19 2) qBound (tr.low_bound 17 1)
      (tr.low_bound 18 1) (tr.low_bound 19 2) b1 c2 scan19
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by simpa [c5,h196] using tr.high 19 5 (by decide)
  have h194 : H 19 4=0 := by simpa [c4,h195] using tr.high 19 4 (by decide)
  have h193 : H 19 3=0 := by simpa [c3,h194] using tr.high 19 3 (by decide)
  have d2 : A 20 2=2*A 19 2+L 19 2 := by
    have eqn := tr.odd 19 (by decide) 2 (by decide)
    have small : (A 19 2+L 19 2)%10=A 19 2+L 19 2 :=
      Nat.mod_eq_of_lt (by omega)
    have small0 : A 19 2%10=A 19 2 := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceAdd,h193,Nat.add_zero,small,small0] at eqn
    omega
  have d3 : A 20 3=14 := by
    simpa [c3,zero193,h194] using tr.odd 19 (by decide) 3 (by decide)
  have l194 : L 19 4=0 := by
    simpa [c3,zero193] using tr.low 19 3 (by decide)
  have d4 : A 20 4=10 := by
    simpa [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
  have l195 : L 19 5=0 := by
    simpa [c4,l194] using tr.low 19 4 (by decide)
  have d5 : A 20 5=4 := by
    simpa [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by simpa [d5,h206] using tr.high 20 5 (by decide)
  have h204 : H 20 4=1 := by simpa [d4,h205] using tr.high 20 4 (by decide)
  have h203 : H 20 3=1 := by simpa [d3,h204] using tr.high 20 3 (by decide)
  have l203 : L 20 3=(A 20 2+L 20 2)/10 := tr.low 20 2 (by decide)
  have e3 : A 21 3=(14+(A 20 2+L 20 2)/10)%10+(A 20 2+1)%10 := by
    simpa only [Nat.reduceAdd,Nat.reduceSub,d3,l203,h203] using
      tr.even 20 (by decide) 3 (by decide) (by decide)
  have scan21 : (A 21 3+L 21 3)/10=1 :=
    (tr.low 21 3 (by decide)).symm.trans later.2.1
  have eValues : A 21 3=13 ∨ (A 21 3=9 ∧ L 21 3=1) :=
    twenty_one_values (A 19 2) (L 19 2) (L 20 2) (A 20 2)
      (A 21 3) (L 21 3) cValues (tr.low_bound 19 2)
      (tr.low_bound 20 2) (tr.low_bound 21 3) d2 e3 scan21


  have h216 : H 21 6=0 := tr.high_end 21
  have h215 : H 21 5=0 := by simpa [a215,h216] using tr.high 21 5 (by decide)
  have h214 : H 21 4=0 := by simpa [a214,h215] using tr.high 21 4 (by decide)
  have f3 : A 22 3=(A 21 3+L 21 3)%10+A 21 3%10 := by
    simpa only [Nat.reduceAdd,h214,Nat.add_zero] using tr.odd 21 (by decide) 3 (by decide)
  have f4 : A 22 4=13 := by
    simpa [a214,later.2.1,h215] using tr.odd 21 (by decide) 4 (by decide)
  have l215 : L 21 5=0 := by
    simpa [a214,later.2.1] using tr.low 21 4 (by decide)
  have f5 : A 22 5=10 := by
    simpa [a215,l215,h216] using tr.odd 21 (by decide) 5 (by decide)
  have h226 : H 22 6=1 := tr.high_end 22
  have h225 : H 22 5=1 := by simpa [f5,h226] using tr.high 22 5 (by decide)
  have h224 : H 22 4=1 := by simpa [f4,h225] using tr.high 22 4 (by decide)
  have l224 : L 22 4=(A 22 3+L 22 3)/10 := tr.low 22 3 (by decide)
  have g3 : A 23 3=(13+L 22 4)%10+(A 22 3+1)%10 := by
    simpa only [Nat.reduceAdd,f4,h224] using tr.crop22 3 (by decide)
  have scan23 : (A 23 3+L 23 3)/10=0 :=
    (tr.low 23 3 (by decide)).symm.trans later.2.2.2.1
  have gValues : A 23 3=3 ∨ A 23 3=4 :=
    twenty_three_values (A 21 3) (L 21 3) (L 22 3) (A 22 3)
      (L 22 4) (A 23 3) (L 23 3) eValues (tr.low_bound 21 3)
      (tr.low_bound 22 3) (tr.low_bound 22 4) (tr.low_bound 23 3)
      f3 l224 g3 scan23
  have l226 : L 22 6=1 := by
    have eqn := tr.low 22 5 (by decide)
    have bit := tr.low_bound 22 5
    simp only [Nat.reduceAdd,f5] at eqn
    omega
  have g5 : A 23 5=2 := by simpa [l226,f5] using tr.pad22
  have h236 : H 23 6=0 := tr.high_end 23
  have h235 : H 23 5=0 := by simpa [g5,h236] using tr.high 23 5 (by decide)
  have h234 : H 23 4=0 := by simpa [a234,h235] using tr.high 23 4 (by decide)
  have t3 : A 24 3=(A 23 3+L 23 3)%10+A 23 3%10 := by
    simpa only [Nat.reduceAdd,h234,Nat.add_zero] using tr.odd 23 (by decide) 3 (by decide)
  have l235 : L 23 5=0 := by
    simpa [a234,later.2.2.2.1] using tr.low 23 4 (by decide)
  have t5 : A 24 5=4 := by
    simpa [g5,l235,h236] using tr.odd 23 (by decide) 5 (by decide)
  have h246 : H 24 6=1 := tr.high_end 24
  have h245 : H 24 5=0 := by simpa [t5,h246] using tr.high 24 5 (by decide)
  have h244 : H 24 4=1 := by simpa [a244,h245] using tr.high 24 4 (by decide)
  have l244 : L 24 4=(A 24 3+L 24 3)/10 := tr.low 24 3 (by decide)


  have p25 : A 25 4=(10+L 24 4)%10+(A 24 3+1)%10 := by
    have eqn := existingElevenUpperActualStep k R hk h 24 4
      (by decide) (by decide) (by rfl)
    change A 25 4=(A 24 4+L 24 4)%10+(A 24 3+H 24 4)%10 at eqn
    simpa only [a244,h244] using eqn
  have allowedCap := returning_phase_twenty_five_penult_low_profile k R hk h hw
  have allowed : A 25 4=2 ∨ A 25 4=4 ∨ A 25 4=6 := by
    rcases allowedCap with two | four | six
    · exact Or.inl ((cap 25 4 (by decide)).trans two.1)
    · exact Or.inr (Or.inl ((cap 25 4 (by decide)).trans four.1))
    · exact Or.inr (Or.inr ((cap 25 4 (by decide)).trans six.1))
  exact twenty_five_conflict (A 23 3) (L 23 3) (L 24 3) (A 24 3)
    (L 24 4) (A 25 4) gValues (tr.low_bound 23 3)
    (tr.low_bound 24 3) t3 l244 p25 allowed

#print axioms returning_phase_seventeen_eleven_upper_fifth_impossible
end NeutralNineCap.EightBulkSeventeenElevenUpperFifthExclusion
