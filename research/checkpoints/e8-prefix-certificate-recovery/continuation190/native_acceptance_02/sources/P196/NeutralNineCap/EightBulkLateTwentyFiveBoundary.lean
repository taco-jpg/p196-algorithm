import P196.NeutralNineCap.EightBulkLateTerminalBoundary

/-! Actual phase25 obstruction for the phase21 terminal pair [8,5].
The retained six-cell trace reaches phase24.  The final contradiction
uses the original complete even24 edge and original odd25 terminal exit,
on the SAME returning rows.  No phase25 relation is postulated.

SOURCE_ONLY_UNCOMPILED.  Native verification and axiom audits pending.
-/
namespace NeutralNineCap.EightBulkLateTwentyFiveBoundary

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingTwentyFiveLastFiveLows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTerminalBoundary
    `NeutralNineCap.EightBulkLateTerminalBoundary.tail_last_five_lows))

private theorem trace_eight_five_to_twenty_four
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (penult : A 21 4=8) (last : A 21 5=5) :
    16≤A 24 4 ∧ A 24 4≤18 ∧ A 24 5=4 := by
  have lows := existingTwentyFiveLastFiveLows A L H tr last
  have bit214 : L 21 4=0 ∨ L 21 4=1 := by
    have hb := tr.low_bound 21 4
    omega
  have h216 : H 21 6=0 := tr.high_end 21
  have h215 : H 21 5=0 := by
    simpa only [last,h216] using tr.high 21 5 (by decide)
  have a224 : A 22 4=16+L 21 4 := by
    have step := tr.odd 21 (by decide) 4 (by decide)
    rcases bit214 with h0 | h1
    · simpa only [penult,h215,h0] using step
    · simpa only [penult,h215,h1] using step
  have a225 : A 22 5=10 := by
    simpa only [last,lows.1,h216] using tr.odd 21 (by decide) 5 (by decide)
  have h226 : H 22 6=1 := tr.high_end 22
  have h225 : H 22 5=1 := by
    simpa only [a225,h226] using tr.high 22 5 (by decide)
  have l225 : L 22 5=1 := by
    have low := tr.low 22 4 (by decide)
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at low
    have b214 := tr.low_bound 21 4
    have b224 := tr.low_bound 22 4
    omega
  have a234 : A 23 4=8+L 21 4 := by
    have step := tr.crop22 4 (by decide)
    rcases bit214 with h0 | h1
    · simpa only [a225,l225,a224,h225,h0] using step
    · simpa only [a225,l225,a224,h225,h1] using step
  have range234 : 8≤A 23 4 ∧ A 23 4≤9 := by
    have hb := tr.low_bound 21 4
    omega
  have l226 : L 22 6=1 := by
    simpa only [a225,l225] using tr.low 22 5 (by decide)
  have a235 : A 23 5=2 := by
    simpa only [l226,a225] using tr.pad22
  have h236 : H 23 6=0 := tr.high_end 23
  have h235 : H 23 5=0 := by
    simpa only [a235,h236] using tr.high 23 5 (by decide)
  have scan23 : (A 23 4+L 23 4)/10=0 :=
    (tr.low 23 4 (by decide)).symm.trans lows.2
  have sumSmall : A 23 4+L 23 4<10 := by omega
  have cellSmall : A 23 4<10 := by omega
  have modSum : (A 23 4+L 23 4)%10=A 23 4+L 23 4 :=
    Nat.mod_eq_of_lt sumSmall
  have modCell : A 23 4%10=A 23 4 := Nat.mod_eq_of_lt cellSmall
  have a244 : A 24 4=(A 23 4+L 23 4)+A 23 4 := by
    simpa only [h235,Nat.add_zero,modSum,modCell] using
      tr.odd 23 (by decide) 4 (by decide)
  have a245 : A 24 5=4 := by
    simpa only [a235,lows.2,h236] using tr.odd 23 (by decide) 5 (by decide)
  exact ⟨by omega,by omega,a245⟩

private theorem even_twenty_four_last_large
    (x a : Nat) (lower : 16≤x) (upper : x≤18)
    (step : a=(4+1)%10+(x+0)%10) : 11≤a := by
  have hcandidates : x=16 ∨ x=17 ∨ x=18 := by omega
  rcases hcandidates with rfl | rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at step <;> omega

/-- The actual phase21 terminal pair [8,5] cannot occur in a returning cap. -/
theorem returning_phase_twenty_one_eight_five_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (penult : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=8) (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5) : False := by
  have tr := actual_tail_trace k R hk h hw
  have p : tailCell k R 21 4=8 :=
    (actual_tail_cap k R hw 21 4 (by decide)).trans penult
  have q : tailCell k R 21 5=5 :=
    (actual_tail_cap k R hw 21 5 (by decide)).trans last
  have late := trace_eight_five_to_twenty_four
    (tailCell k R) (tailLow k R) (tailHigh k R) tr p q
  have l245 : tailLow k R 24 5=1 := by
    have low := tr.low 24 4 (by decide)
    simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
      Nat.reduceDiv,Nat.reduceMod] at low
    have hb := tr.low_bound 24 4
    omega
  have h246 : tailHigh k R 24 6=1 := tr.high_end 24
  have h245 : tailHigh k R 24 5=0 := by
    simpa only [late.2.2,h246] using tr.high 24 5 (by decide)
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  have edge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
    dsimp only [j]
    omega
  have crop : (rightFrameAt 24).targetLeft.length=0 := rfl
  have parity : 24%2=0 := by decide
  have positive : 0<j+5 := by omega
  have source : j+5<(Q 24).length := by rw [hlen]; omega
  have target : j+5<(Q 25).length := by rw [hlen]; omega
  have predecessor : j+5-1=j+4 := by omega
  have actual := right_cap_interior_step 24 (j+5) (Q 24) (Q 25)
    (edge 24) positive source
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero]; exact target)
  have step :
      cell (Q 25) (j+5)=
        (cell (Q 24) (j+5)+lowAt (Q 24) (rightFrameAt 24).lowIn (j+5))%10+
        (cell (Q 24) (j+4)+highAt (Q 24) (rightFrameAt 24).highIn (j+5))%10 := by
    simpa only [cell,crop,Nat.sub_zero,parity,ite_true,predecessor] using actual
  have tailStep :
      tailCell k R 25 5=
        (tailCell k R 24 5+tailLow k R 24 5)%10+
        (tailCell k R 24 4+tailHigh k R 24 5)%10 := by
    simpa only [tailCell,tailLow,tailHigh,Q,j] using step
  have last25 : 11≤tailCell k R 25 5 :=
    even_twenty_four_last_large (tailCell k R 24 4) (tailCell k R 25 5)
      late.1 late.2.1
      (by simpa only [late.2.2,l245,h245] using tailStep)
  have exit25 : tailLow k R 25 6=0 := by
    have e := existingPhaseNineRefinementOddExit (rightFrameAt 25) (Q 25) (Q 26) 5
      (low_in_le 25) (edge 25) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change exitCarry ((Q 25).take (j+6)) (rightFrameAt 25).lowIn=0
    rw [←hlen 25,List.take_length]
    exact e
  have scan25 := tr.low 25 5 (by decide)
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.zero_add,Nat.add_zero,
    Nat.reduceDiv,Nat.reduceMod] at scan25
  omega

/-- The former penultimate bound eight improves to seven when the last cell is5. -/
theorem returning_phase_twenty_one_last_five_penult_le_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2≤7 := by
  have bound := returning_phase_twenty_one_last_five_penult_le_eight k R hk h hw last
  have excluded : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2≠8 := by
    intro penult
    exact returning_phase_twenty_one_eight_five_impossible k R hk h hw penult last
  omega

#print axioms returning_phase_twenty_one_eight_five_impossible
#print axioms returning_phase_twenty_one_last_five_penult_le_seven
end NeutralNineCap.EightBulkLateTwentyFiveBoundary
