import Lean
import P196.W20ScalarT240.Terminal56SixTwelveClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenLowFutureClosed
import P196.W20ScalarT240.Terminal56SixSixteenElevenClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenCut58Actual
import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Actual
import P196.W20ScalarT240.Terminal56SixSixteenSeventeenEighthActual

namespace W20ScalarT240.Terminal56SixSurvivorFuture
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SurvivorTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev take_value := p196SurvivorTakeValue

/-- Projection of the accepted selection; no finite classifier replay. -/
theorem selection_fourteen (c r : Nat)
    (p : Terminal61EightHighFifth.Selection 14 c r) :
    c=0 ∧ (r=7 ∨ r=8) := by
  simp only [Terminal61EightHighFifth.Selection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p
  all_goals omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  high61 : ∃ (w x : Fin 19) (a b c d k : Fin 2),
    Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k
  fifth56 : (rows.getD (base+56) []).getD 4 0=16
  sixth56 : (rows.getD (base+56) []).getD 5 0∈[12,16,17]
  fourth61 : (rows.getD (base+61) []).getD 3 0∈[14,16]
  third65 : (rows.getD (base+65) []).getD 2 0∈[7,8]
  seven_requires_sixteen :
    (rows.getD (base+65) []).getD 2 0=7 →
      (rows.getD (base+56) []).getD 5 0=16

/-- Compose the three survivor consequences on the same actual rows.
The full accepted High61 history is retained, and every branch uses its
original-caller supplier directly. -/
theorem caps_phase56_six_survivor_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    ActualProfile width rows base := by
  have fifth := Terminal56SixTwelveClosed.caps_phase56_six_fifth_sixteen
    width rows hc base hb h56
  have four := Terminal56SixSixteenLowFutureClosed.caps_phase56_six_sixteen_four_sixths
    width rows hc base hb h56 fifth
  have noEleven : (rows.getD (base+56) []).getD 5 0≠11 :=
    fun h => Terminal56SixSixteenElevenClosed.caps_phase56_six_sixteen_eleven_excluded
      width rows hc base hb h56 fifth h
  have three : (rows.getD (base+56) []).getD 5 0∈[12,16,17] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false,noEleven,false_or] using four
  obtain ⟨w,x,A,B,C,D,K,high⟩ :=
    Terminal56SixSixteenLowFutureClosed.caps_phase56_six_sixteen_high_profile
      width rows hc base hb h56 fifth
  have narrow :
      (rows.getD (base+61) []).getD 3 0∈[14,16] ∧
      (rows.getD (base+65) []).getD 2 0∈[7,8] ∧
      ((rows.getD (base+65) []).getD 2 0=7 →
        (rows.getD (base+56) []).getD 5 0=16) := by
    have cases := three
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
    rcases cases with twelve | sixteen | seventeen
    · obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
        Terminal56SixSixteenTwelveHigh61.caps_phase56_six_sixteen_twelve_high61_profile
          width rows hc base hb h56 fifth twelve
      obtain ⟨u,y,t,a,b,c,d,e,f,g,h,carry⟩ := p.carry
      have w16 := (carry.twelve twelve).2.1
      refine ⟨?_,?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr w16
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr p.third65
      · intro seven
        have eight := p.third65
        omega
    · have q61 := Terminal56SixSixteenSixteenCut58.caps_phase56_six_sixteen_sixteen_future61
        width rows hc base hb h56 fifth sixteen
      have w14 : (rows.getD (base+61) []).getD 3 0=14 :=
        take_value _ _ 4 3 (by decide) q61
      have selected : Terminal61EightHighFifth.Selection 14
          (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4)
          ((rows.getD (base+65) []).getD 2 0) := by
        simpa only [w14] using high.selected
      have result := selection_fourteen _ _ selected
      refine ⟨?_,?_,fun _ => sixteen⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inl w14
      · simpa only [List.mem_cons,List.not_mem_nil,or_false] using result.2
    · have p := Terminal56SixSixteenSeventeenEighth.caps_phase56_six_sixteen_seventeen_eighth_profile
        width rows hc base hb h56 fifth seventeen
      have w16 : (rows.getD (base+61) []).getD 3 0=16 :=
        take_value _ _ 6 3 (by decide) p.q61
      have r8 : (rows.getD (base+65) []).getD 2 0=8 :=
        take_value _ _ 5 2 (by decide) p.q65
      refine ⟨?_,?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr w16
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact Or.inr r8
      · intro seven
        omega
  exact {
    high61 := ⟨w,x,A,B,C,D,K,high⟩
    fifth56 := fifth
    sixth56 := three
    fourth61 := narrow.1
    third65 := narrow.2.1
    seven_requires_sixteen := narrow.2.2 }

theorem caps_phase56_six_future65
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) :
    (rows.getD (base+65) []).take 3∈[[5,13,7],[5,13,8]] := by
  have p := caps_phase56_six_survivor_profile width rows hc base hb h56
  obtain ⟨w,x,a,b,c,d,k,high⟩ := p.high61
  have cases := p.third65
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases ⊢
  rcases cases with seven | eight
  · exact Or.inl (by simpa only [seven] using high.later65.entry)
  · exact Or.inr (by simpa only [eight] using high.later65.entry)

theorem caps_phase56_six_seven_requires_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h7 : (rows.getD (base+65) []).getD 2 0=7) :
    (rows.getD (base+56) []).getD 5 0=16 :=
  (caps_phase56_six_survivor_profile width rows hc base hb h56).seven_requires_sixteen h7

#print axioms selection_fourteen
#print axioms caps_phase56_six_survivor_profile
#print axioms caps_phase56_six_future65
#print axioms caps_phase56_six_seven_requires_sixteen
end W20ScalarT240.Terminal56SixSurvivorFuture
