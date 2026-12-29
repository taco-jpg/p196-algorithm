import P196.NeutralNineCap.EightBulkLateTerminalBoundary

/-! Actual phase27/28 excludes phase25 penultimate8/9 with last5. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkLateTwentyEightBoundary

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


private theorem late_pair_arithmetic
    (a l y r w v b t c f : Nat)
    (ha : a=8 ∨ a=9)
    (hl : l≤1) (hy : y≤1) (hr : r≤1) (hw : w≤1)
    (scan25 : v=(a+l)/10)
    (penult26 : b=(a+l)%10+a%10)
    (scan26 : t=(b+y)/10)
    (last27 : c=(10+v+t)%10+(b+1)%10)
    (exit27 : (c+r)/10=0)
    (last28 : f=(c+r)%10+c%10)
    (terminal28 : 1=(f+w)/10+f%10) : False := by
  rcases ha with rfl | rfl
  all_goals rcases existingCarry06BitCases l hl with rfl | rfl
  all_goals rcases existingCarry06BitCases y hy with rfl | rfl
  all_goals rcases existingCarry06BitCases r hr with rfl | rfl
  all_goals rcases existingCarry06BitCases w hw with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at scan25
    subst v
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at penult26
    subst b
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at scan26
    subst t
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at last27
    subst c
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at last28
    subst f
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at terminal28 exit27 <;> omega

private theorem actual_tail_equation
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u i : Nat) (hi : 1≤i) (hi5 : i≤5)
    (crop : (rightFrameAt u).targetLeft.length=0) :
    tailCell k R (u+1) i=
      if u%2=0 then
        (tailCell k R u i+tailLow k R u i)%10+
        (tailCell k R u (i-1)+tailHigh k R u i)%10
      else
        (tailCell k R u i+tailLow k R u i)%10+
        (tailCell k R u i+tailHigh k R u (i+1))%10 := by
  let Q := fun t => fullRow k R t
  let j := 2+(R 0).length
  have hlen (t : Nat) : (Q t).length=j+6 := by
    have hb := (existingPhaseElevenPorts t).1
    have hr := existingPhaseElevenWidth k R hk h t
    simp only [Q,fullRow,List.length_append,hb,hr]
    dsimp only [j]
    omega
  have previous : j+i-1=j+(i-1) := by omega
  have next : j+i+1=j+(i+1) := by omega
  have raw := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
    (existingPhaseElevenEdge k R hk h u) (by omega)
    (by rw [hlen]; omega)
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero,hlen]; omega)
  have step :
      cell (Q (u+1)) (j+i)=
      if u%2=0 then
        (cell (Q u) (j+i)+lowAt (Q u) (rightFrameAt u).lowIn (j+i))%10+
        (cell (Q u) (j+(i-1))+highAt (Q u) (rightFrameAt u).highIn (j+i))%10
      else
        (cell (Q u) (j+i)+lowAt (Q u) (rightFrameAt u).lowIn (j+i))%10+
        (cell (Q u) (j+i)+highAt (Q u) (rightFrameAt u).highIn (j+(i+1)))%10 := by
    simpa only [cell,crop,Nat.sub_zero,previous,next] using raw
  simpa only [tailCell,tailLow,tailHigh,Q,j] using step


private theorem actual_twenty_seven_twenty_eight_boundary
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) :
    tailLow k R 27 6=0 ∧
    1=(tailCell k R 28 5+tailLow k R 28 5)/10+tailCell k R 28 5%10 := by
  have tr := actual_tail_trace k R hk h hw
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
  have lowEnd (u : Nat) :
      tailLow k R u 6=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+6)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have lastCell (u : Nat) : (Q u).reverse.headD 0=tailCell k R u 5 :=
    existingPhaseNineRefinementReverseHead (Q u) (j+5) (by rw [hlen])

  have exit27 : tailLow k R 27 6=0 := by
    rw [lowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 27) (Q 27) (Q 28) 2
      (low_in_le 27) (edge 27) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have terminal28 :
      1=(tailCell k R 28 5+tailLow k R 28 5)/10+tailCell k R 28 5%10 := by
    have ht := NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output
      28 (periodicRow (304*k) R 28) (Q 29)
      (by rw [existingPhaseElevenWidth k R hk h 28]
          exact Nat.lt_of_lt_of_le (by decide : 0<6) hw)
      (edge 28) (by rfl) (by rfl)
      (by change (Q 28).length=(Q 29).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 28) (rightFrameAt 28).lowIn+
      ((Q 28).reverse.headD 0+0)%10 at ht
    have low := tr.low 28 5 (by decide)
    simp only [Nat.reduceAdd] at low
    have reduced :
        5=4+(tailCell k R 28 5+tailLow k R 28 5)/10+tailCell k R 28 5%10 := by
      simpa only [Nat.add_zero,←lowEnd 28,lastCell 28,low] using ht
    omega
  exact ⟨exit27,terminal28⟩


theorem returning_phase_twenty_five_eight_or_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5)
    (penult : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2=8 ∨ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2=9) : False := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have lastTail : tailCell k R 25 5=5 := (cap 25 5 (by decide)).trans last
  have penultTail : tailCell k R 25 4=8 ∨ tailCell k R 25 4=9 := by
    rcases penult with h8 | h9
    · exact Or.inl ((cap 25 4 (by decide)).trans h8)
    · exact Or.inr ((cap 25 4 (by decide)).trans h9)
  have boundary := actual_twenty_seven_twenty_eight_boundary k R hk h hw
  have h256 : tailHigh k R 25 6=0 := tr.high_end 25
  have h255 : tailHigh k R 25 5=0 := by
    simpa only [lastTail,h256] using tr.high 25 5 (by decide)
  have scan25 := tr.low 25 4 (by decide)
  simp only [Nat.reduceAdd] at scan25
  have penult26 := actual_tail_equation k R hk h 25 4 (by decide) (by decide) (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,Nat.one_ne_zero,
    ite_false,h255,Nat.add_zero] at penult26
  have step25 := actual_tail_equation k R hk h 25 5 (by decide) (by decide) (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,Nat.one_ne_zero,
    ite_false,lastTail,h256,Nat.add_zero] at step25
  have last26 : tailCell k R 26 5=10+tailLow k R 25 5 := by
    have bit := tr.low_bound 25 5
    omega

  have h266 : tailHigh k R 26 6=1 := tr.high_end 26
  have h265 : tailHigh k R 26 5=1 := by
    have eqn := tr.high 26 5 (by decide)
    have bit := tr.low_bound 25 5
    simp only [Nat.reduceAdd,last26,h266] at eqn
    omega
  have scan26 := tr.low 26 4 (by decide)
  simp only [Nat.reduceAdd] at scan26
  have last27 := actual_tail_equation k R hk h 26 5 (by decide) (by decide) (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,ite_true,last26,h265] at last27
  have scan27 : (tailCell k R 27 5+tailLow k R 27 5)/10=0 :=
    (tr.low 27 5 (by decide)).symm.trans boundary.1
  have h276 : tailHigh k R 27 6=0 := tr.high_end 27
  have last28 := actual_tail_equation k R hk h 27 5 (by decide) (by decide) (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod,Nat.one_ne_zero,
    ite_false,h276,Nat.add_zero] at last28
  exact late_pair_arithmetic
    (tailCell k R 25 4) (tailLow k R 25 4) (tailLow k R 26 4)
    (tailLow k R 27 5) (tailLow k R 28 5) (tailLow k R 25 5)
    (tailCell k R 26 4) (tailLow k R 26 5) (tailCell k R 27 5) (tailCell k R 28 5)
    penultTail (tr.low_bound 25 4) (tr.low_bound 26 4)
    (tr.low_bound 27 5) (tr.low_bound 28 5)
    scan25 penult26 scan26 last27 scan27 last28 boundary.2


theorem returning_phase_twenty_five_penult_not_eight_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2≠8 ∧ NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2≠9 := by
  constructor
  · intro eight
    exact returning_phase_twenty_five_eight_or_nine_impossible
      k R hk h hw last (Or.inl eight)
  · intro nine
    exact returning_phase_twenty_five_eight_or_nine_impossible
      k R hk h hw last (Or.inr nine)

theorem returning_phase_twenty_five_low_zero_penult_le_seven
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5)
    (lowZero : tailLow k R 25 5=0) : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2≤7 := by
  have tr := actual_tail_trace k R hk h hw
  have scan := tr.low 25 4 (by decide)
  simp only [Nat.reduceAdd,lowZero] at scan
  have tailBound : tailCell k R 25 4≤9 := by omega
  have bound : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 2≤9 := by
    simpa only [actual_tail_cap k R hw 25 4 (by decide)] using tailBound
  have excluded := returning_phase_twenty_five_penult_not_eight_nine k R hk h hw last
  omega

#print axioms returning_phase_twenty_five_eight_or_nine_impossible
#print axioms returning_phase_twenty_five_penult_not_eight_nine
#print axioms returning_phase_twenty_five_low_zero_penult_le_seven
end NeutralNineCap.EightBulkLateTwentyEightBoundary
