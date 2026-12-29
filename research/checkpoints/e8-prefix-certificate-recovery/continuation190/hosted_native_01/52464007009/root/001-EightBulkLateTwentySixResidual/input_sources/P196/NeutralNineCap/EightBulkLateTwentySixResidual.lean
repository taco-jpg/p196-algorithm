import P196.NeutralNineCap.EightBulkLateTwentyFiveBoundary

/-! Actual last-five residual through the original phase26 boundary.
The accepted phase25 obstruction bounds the phase21 penultimate by7.
The original even24, odd25 and terminal26 equations restrict that
penultimate to2,4,6 and force the actual phase25/26 last cells to5/10.

SOURCE_ONLY_UNCOMPILED. No occurrence or unrestricted-return verdict.
-/
namespace NeutralNineCap.EightBulkLateTwentySixResidual

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkLateTwentyFiveBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingTwentySixLastFiveLows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLateTerminalBoundary
    `NeutralNineCap.EightBulkLateTerminalBoundary.tail_last_five_lows))

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem terminal_two_cases (f r : Nat)
    (hf : f≤18) (hr : r≤1)
    (terminal : 2=(f+r)/10+(f+1)%10) : f=1 ∨ f=10 := by
  have hcandidates : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨
      f=7 ∨ f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨
      f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
  rcases hcandidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases r hr with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] at terminal <;> omega

private theorem last_twenty_five_forced (e f v r : Nat)
    (he : 4≤e) (hv : v≤1) (hr : r≤1)
    (scan : (e+v)/10=0)
    (step : f=(e+v)%10+e%10)
    (terminal : 2=(f+r)/10+(f+1)%10) :
    e=5 ∧ v=0 ∧ f=10 := by
  have small : e+v<10 := by omega
  have cellSmall : e<10 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt cellSmall] at step
  have bound : f≤18 := by omega
  have candidates := terminal_two_cases f r bound hr terminal
  rcases candidates with h1 | h10 <;> omega

private theorem predecessor_penult_cases (d w u : Nat)
    (hd : d≤18) (hw : w≤1)
    (scan : u=(d+w)/10)
    (step : 5=(4+u)%10+(d+0)%10) : d=1 ∨ d=10 := by
  have hcandidates : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨
      d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨
      d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 := by omega
  rcases hcandidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases w hw with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] at scan <;>
    subst u <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] at step <;> omega

private theorem crop_predecessor_profile (b l y c : Nat)
    (hb : b≤7) (hl : l≤1) (hy : y≤1)
    (step : c=(2*b+l+y)/10+(2*b+l+1)%10)
    (hc : c=0 ∨ c=5) :
    (b=2 ∧ l=0 ∧ c=5) ∨
    (b=4 ∧ l=1 ∧ y=0 ∧ c=0) ∨
    (b=6 ∧ l=1 ∧ c=5) := by
  have hcandidates : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by
    omega
  rcases hcandidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases l hl with rfl | rfl <;>
    rcases bit_cases y hy with rfl | rfl <;> simp_all

private theorem trace_last_five_support
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (last : A 21 5=5) (bound : A 21 4≤7) :
    A 22 5=10 ∧ A 23 5=2 ∧ A 24 5=4 ∧
    A 22 4=2*A 21 4+L 21 4 ∧
    A 23 4=(A 22 4+L 22 4)/10+(A 22 4+1)%10 ∧
    A 24 4=2*A 23 4+L 23 4 ∧ A 24 4≤18 := by
  have lows := existingTwentySixLastFiveLows A L H tr last
  have h216 : H 21 6=0 := tr.high_end 21
  have h215 : H 21 5=0 := by
    simpa only [last,h216] using tr.high 21 5 (by decide)
  have sum21 : A 21 4+L 21 4<10 := by
    have hb := tr.low_bound 21 4
    omega
  have cell21 : A 21 4<10 := by omega
  have a224 : A 22 4=2*A 21 4+L 21 4 := by
    have eqn := tr.odd 21 (by decide) 4 (by decide)
    simp only [Nat.reduceAdd,h215,Nat.add_zero,
      Nat.mod_eq_of_lt sum21,Nat.mod_eq_of_lt cell21] at eqn
    omega
  have a225 : A 22 5=10 := by
    simpa only [last,lows.1,h216] using tr.odd 21 (by decide) 5 (by decide)
  have h226 : H 22 6=1 := tr.high_end 22
  have h225 : H 22 5=1 := by
    simpa only [a225,h226] using tr.high 22 5 (by decide)
  have l225 : L 22 5=(A 22 4+L 22 4)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 22 4 (by decide)
  have lowMod : (10+L 22 5)%10=L 22 5 := by
    rcases bit_cases _ (tr.low_bound 22 5) with h0 | h1
    · rw [h0]
    · rw [h1]
  have a234 : A 23 4=(A 22 4+L 22 4)/10+(A 22 4+1)%10 := by
    have eqn := tr.crop22 4 (by decide)
    simp only [Nat.reduceAdd,a225,h225] at eqn
    rw [lowMod,l225] at eqn
    exact eqn
  have l226 : L 22 6=1 := by
    rcases bit_cases _ (tr.low_bound 22 5) with h0 | h1
    · simpa only [a225,h0] using tr.low 22 5 (by decide)
    · simpa only [a225,h1] using tr.low 22 5 (by decide)
  have a235 : A 23 5=2 := by
    simpa only [l226,a225] using tr.pad22
  have h236 : H 23 6=0 := tr.high_end 23
  have h235 : H 23 5=0 := by
    simpa only [a235,h236] using tr.high 23 5 (by decide)
  have scan23 : (A 23 4+L 23 4)/10=0 :=
    (tr.low 23 4 (by decide)).symm.trans lows.2
  have sum23 : A 23 4+L 23 4<10 := by omega
  have cell23 : A 23 4<10 := by omega
  have a244 : A 24 4=2*A 23 4+L 23 4 := by
    have eqn := tr.odd 23 (by decide) 4 (by decide)
    simp only [Nat.reduceAdd,h235,Nat.add_zero,
      Nat.mod_eq_of_lt sum23,Nat.mod_eq_of_lt cell23] at eqn
    omega
  have a245 : A 24 5=4 := by
    simpa only [a235,lows.2,h236] using tr.odd 23 (by decide) 5 (by decide)
  exact ⟨a225,a235,a245,a224,a234,a244,by omega⟩

/-- The original full-row interior equation at the actual last coefficient. -/
private theorem actual_tail_last_equation
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u : Nat) (crop : (rightFrameAt u).targetLeft.length=0) :
    tailCell k R (u+1) 5=
      if u%2=0 then
        (tailCell k R u 5+tailLow k R u 5)%10+
        (tailCell k R u 4+tailHigh k R u 5)%10
      else
        (tailCell k R u 5+tailLow k R u 5)%10+
        (tailCell k R u 5+tailHigh k R u 6)%10 := by
  let Q := fun t => fullRow k R t
  let j := 2+(R 0).length
  have hlen (t : Nat) : (Q t).length=j+6 := by
    have hb := (existingPhaseElevenPorts t).1
    have hr := existingPhaseElevenWidth k R hk h t
    simp only [Q,fullRow,List.length_append,hb,hr]
    dsimp only [j]
    omega
  have previous : j+5-1=j+4 := by omega
  have next : j+5+1=j+6 := by omega
  have raw := right_cap_interior_step u (j+5) (Q u) (Q (u+1))
    (existingPhaseElevenEdge k R hk h u) (by omega)
    (by rw [hlen]; omega)
    (by rw [crop]; exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero,hlen]; omega)
  have step :
      cell (Q (u+1)) (j+5)=
      if u%2=0 then
        (cell (Q u) (j+5)+lowAt (Q u) (rightFrameAt u).lowIn (j+5))%10+
        (cell (Q u) (j+4)+highAt (Q u) (rightFrameAt u).highIn (j+5))%10
      else
        (cell (Q u) (j+5)+lowAt (Q u) (rightFrameAt u).lowIn (j+5))%10+
        (cell (Q u) (j+5)+highAt (Q u) (rightFrameAt u).highIn (j+6))%10 := by
    simpa only [cell,crop,Nat.sub_zero,previous,next] using raw
  simpa only [tailCell,tailLow,tailHigh,Q,j] using step

/-- Necessary phase21/25/26 values on the same original positive returning cap. -/
theorem returning_phase_twenty_one_last_five_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5) :
    ((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=2 ∧
        tailLow k R 21 4=0 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=5 ∧
        tailLow k R 23 4=0 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=10) ∨
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=4 ∧
        tailLow k R 21 4=1 ∧ tailLow k R 22 4=0 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=0 ∧
        tailLow k R 23 4=1 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=1) ∨
      (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=6 ∧
        tailLow k R 21 4=1 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=5 ∧
        tailLow k R 23 4=0 ∧
        NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=10)) ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧
    tailLow k R 25 5=0 := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  have lastTail : tailCell k R 21 5=5 := (cap 21 5 (by decide)).trans last
  have boundCap := returning_phase_twenty_one_last_five_penult_le_seven k R hk h hw last
  have bound : tailCell k R 21 4≤7 := by
    simpa only [cap 21 4 (by decide)] using boundCap
  have data := trace_last_five_support
    (tailCell k R) (tailLow k R) (tailHigh k R) tr lastTail bound
  rcases data with ⟨a225,a235,a245,a224,a234,a244,b244⟩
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
  have exit25 : tailLow k R 25 6=0 := by
    rw [lowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 25) (Q 25) (Q 26) 5
      (low_in_le 25) (edge 25) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have terminal26 :
      2=(tailCell k R 26 5+tailLow k R 26 5)/10+
        (tailCell k R 26 5+1)%10 := by
    have ht := NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output
      26 (periodicRow (304*k) R 26) (Q 27)
      (by rw [existingPhaseElevenWidth k R hk h 26]
          exact Nat.lt_of_lt_of_le (by decide : 0<6) hw)
      (edge 26) (by rfl) (by rfl)
      (by change (Q 26).length=(Q 27).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 26) (rightFrameAt 26).lowIn+
      ((Q 26).reverse.headD 0+1)%10 at ht
    have low := tr.low 26 5 (by decide)
    simp only [Nat.reduceAdd] at low
    simpa only [Nat.zero_add,←lowEnd 26,lastCell 26,low] using ht
  have h246 : tailHigh k R 24 6=1 := tr.high_end 24
  have h245 : tailHigh k R 24 5=0 := by
    simpa only [a245,h246] using tr.high 24 5 (by decide)
  have h256 : tailHigh k R 25 6=0 := tr.high_end 25
  have step24 := actual_tail_last_equation k R hk h 24 (by rfl)
  have step25 := actual_tail_last_equation k R hk h 25 (by rfl)
  simp only [Nat.reduceAdd,Nat.reduceMod,ite_true,a245,h245] at step24
  simp only [Nat.reduceAdd,Nat.reduceMod,Nat.one_ne_zero,ite_false,h256,Nat.add_zero] at step25
  have low245 : tailLow k R 24 5≤1 := tr.low_bound 24 5
  have firstSmall : 4+tailLow k R 24 5<10 := by omega
  have lower25 : 4≤tailCell k R 25 5 := by
    have lowerStep := step24
    rw [Nat.mod_eq_of_lt firstSmall] at lowerStep
    omega
  have scan25 : (tailCell k R 25 5+tailLow k R 25 5)/10=0 :=
    (tr.low 25 5 (by decide)).symm.trans exit25
  have forced := last_twenty_five_forced
    (tailCell k R 25 5) (tailCell k R 26 5)
    (tailLow k R 25 5) (tailLow k R 26 5)
    lower25 (tr.low_bound 25 5) (tr.low_bound 26 5) scan25 step25 terminal26
  have dCases : tailCell k R 24 4=1 ∨ tailCell k R 24 4=10 :=
    predecessor_penult_cases
      (tailCell k R 24 4) (tailLow k R 24 4) (tailLow k R 24 5)
      b244 (tr.low_bound 24 4) (tr.low 24 4 (by decide))
      (by simpa only [forced.1] using step24)
  have cCases : tailCell k R 23 4=0 ∨ tailCell k R 23 4=5 := by
    have hb := tr.low_bound 23 4
    rcases dCases with h1 | h10 <;> omega
  have bProfile := crop_predecessor_profile
    (tailCell k R 21 4) (tailLow k R 21 4) (tailLow k R 22 4)
    (tailCell k R 23 4) bound (tr.low_bound 21 4) (tr.low_bound 22 4)
    (by simpa only [a224] using a234) cCases
  have cFive : tailCell k R 23 4=5 →
      tailLow k R 23 4=0 ∧ tailCell k R 24 4=10 := by
    intro hc
    have hb := tr.low_bound 23 4
    rcases dCases with h1 | h10 <;> omega
  have cZero : tailCell k R 23 4=0 →
      tailLow k R 23 4=1 ∧ tailCell k R 24 4=1 := by
    intro hc
    have hb := tr.low_bound 23 4
    rcases dCases with h1 | h10 <;> omega
  refine ⟨?_,?_,?_,forced.2.1⟩
  · rcases bProfile with h2 | h4 | h6
    · rcases h2 with ⟨b2,l0,c5⟩
      have later := cFive c5
      exact Or.inl ⟨(cap 21 4 (by decide)).symm.trans b2,l0,
        (cap 23 4 (by decide)).symm.trans c5,later.1,
        (cap 24 4 (by decide)).symm.trans later.2⟩
    · rcases h4 with ⟨b4,l1,y0,c0⟩
      have later := cZero c0
      exact Or.inr (Or.inl ⟨(cap 21 4 (by decide)).symm.trans b4,l1,y0,
        (cap 23 4 (by decide)).symm.trans c0,later.1,
        (cap 24 4 (by decide)).symm.trans later.2⟩)
    · rcases h6 with ⟨b6,l1,c5⟩
      have later := cFive c5
      exact Or.inr (Or.inr ⟨(cap 21 4 (by decide)).symm.trans b6,l1,
        (cap 23 4 (by decide)).symm.trans c5,later.1,
        (cap 24 4 (by decide)).symm.trans later.2⟩)
  · exact (cap 25 5 (by decide)).symm.trans forced.1
  · exact (cap 26 5 (by decide)).symm.trans forced.2.2

/-- The original coarse residual follows directly from the correlated profile. -/
theorem returning_phase_twenty_one_last_five_residual
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (last : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5) :
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=2 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=4 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=6) ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧
    tailLow k R 25 5=0 := by
  have profile := returning_phase_twenty_one_last_five_profile k R hk h hw last
  refine ⟨?_,profile.2⟩
  rcases profile.1 with h2 | h4 | h6
  · exact Or.inl h2.1
  · exact Or.inr (Or.inl h4.1)
  · exact Or.inr (Or.inr h6.1)

#print axioms returning_phase_twenty_one_last_five_profile
#print axioms returning_phase_twenty_one_last_five_residual
end NeutralNineCap.EightBulkLateTwentySixResidual
