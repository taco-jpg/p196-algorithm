import Lean
import P196.W20ScalarT240.Terminal53SevenSixHighClosedActual
import P196.W20ScalarT240.Terminal53TwelveSixteenClosedActual
import P196.W20ScalarT240.Terminal53GlobalResidualActual

namespace W20ScalarT240.Terminal57SevenSource
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenSourceValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196SevenSourceValue

private theorem source_candidates
    (rows : List (List Nat)) (base : Nat)
    (p : Terminal53GlobalResidual.ActualProfile rows base)
    (seven : (rows.getD (base+57) []).getD 2 0=7) :
    (((rows.getD (base+53) []).take 4=[12,10,7,6] ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1) ∨
     ((rows.getD (base+53) []).take 4=[12,14,12,11] ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1) ∨
     ((rows.getD (base+53) []).take 4=[12,14,12,16] ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=0)) := by
  have prefixes := p.q53
  have selected := p.correlated
  simp only [Terminal53GlobalResidual.PrefixCases,List.mem_cons,
    List.not_mem_nil,or_false] at prefixes
  simp only [Terminal53GlobalResidual.CorrelatedCases,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  rcases prefixes with q | q | q | q | q | q
  · have v : (rows.getD (base+53) []).getD 3 0=6 :=
      take_value _ _ 4 3 (by decide) q
    exact Or.inl ⟨q,by omega⟩
  · have v : (rows.getD (base+53) []).getD 3 0=8 :=
      take_value _ _ 4 3 (by decide) q
    omega
  · have v : (rows.getD (base+53) []).getD 3 0=11 :=
      take_value _ _ 4 3 (by decide) q
    exact Or.inr (Or.inl ⟨q,by omega⟩)
  · have v : (rows.getD (base+53) []).getD 3 0=13 :=
      take_value _ _ 4 3 (by decide) q
    omega
  · have v : (rows.getD (base+53) []).getD 3 0=15 :=
      take_value _ _ 4 3 (by decide) q
    omega
  · have v : (rows.getD (base+53) []).getD 3 0=16 :=
      take_value _ _ 4 3 (by decide) q
    exact Or.inr (Or.inr ⟨q,by omega⟩)

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  global_prior : Terminal53GlobalResidual.ActualProfile rows base
  future57 : Terminal57SevenSix.ActualProfile rows base
  twelve : ∃ x : Fin 19, ∃ a b c d : Fin 2,
    Terminal53TwelveFourthRefined.ActualProfile rows base x a b c d
  entry57 : (rows.getD (base+57) []).take 3=[8,9,7]
  q53 : (rows.getD (base+53) []).take 4=[12,14,12,11]
  cut53_four : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1
  cut55_four : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=1
  fourth56 : (rows.getD (base+56) []).getD 3 0=1

/-- Filter the existing global histories using the two independent incoming
obstructions. The caller supplies only the original phase57-seven branch. -/
theorem caps_phase57_seven_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (rows.getD (base+57) []).take 3=[8,9,7]) :
    ActualProfile rows base := by
  have prior := Terminal53GlobalResidual.caps_global_profile width rows hc base hb
  have seven : (rows.getD (base+57) []).getD 2 0=7 :=
    take_value _ _ 3 2 (by decide) entry57
  have chosen := source_candidates rows base prior seven
  have fixed : (rows.getD (base+53) []).take 4=[12,14,12,11] ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1 := by
    rcases chosen with h | h | h
    · exact False.elim
        (Terminal53SevenSixHighClosed.caps_phase53_seven_six_high_excluded
          width rows hc base hb h.1 h.2)
    · exact h
    · exact False.elim
        (Terminal53TwelveSixteenClosed.caps_phase53_twelve_sixteen_excluded
          width rows hc base hb h.1)
  have future : Terminal57SevenSix.ActualProfile rows base := by
    rcases prior.future57.future57 with h | h
    · have five := h.1
      omega
    · exact h.2
  have twelve : ∃ x : Fin 19, ∃ a b c d : Fin 2,
      Terminal53TwelveFourthRefined.ActualProfile rows base x a b c d := by
    rcases prior.source53 with h | h
    · have old : (rows.getD (base+53) []).getD 2 0=7 :=
        take_value _ _ 3 2 (by decide) h.1
      have current : (rows.getD (base+53) []).getD 2 0=12 :=
        take_value _ _ 4 2 (by decide) fixed.1
      omega
    · exact h.2
  have fourth56 : (rows.getD (base+56) []).getD 3 0=1 := by
    have pair := prior.future_pair
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
    omega
  exact {
    global_prior := prior
    future57 := future
    twelve := twelve
    entry57 := entry57
    q53 := fixed.1
    cut53_four := fixed.2
    cut55_four := prior.cut55_four
    fourth56 := fourth56 }

theorem caps_phase57_seven_source53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (rows.getD (base+57) []).take 3=[8,9,7]) :
    (rows.getD (base+53) []).take 4=[12,14,12,11] ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=1 ∧
    (rows.getD (base+56) []).getD 3 0=1 := by
  have p := caps_phase57_seven_source_profile width rows hc base hb entry57
  exact ⟨p.q53,p.cut53_four,p.cut55_four,p.fourth56⟩

#print axioms caps_phase57_seven_source_profile
#print axioms caps_phase57_seven_source53
end W20ScalarT240.Terminal57SevenSource
