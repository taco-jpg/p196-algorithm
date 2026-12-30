import Lean
import P196.W20ScalarT240.Terminal61EightFourthActual
import P196.W20ScalarT240.Terminal61SixFourSevenClosedActual
import P196.W20ScalarT240.Terminal57FiveHighMiddleActual

namespace W20ScalarT240.Terminal61EightElevenFourteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []

elab "p196ElevenFourteenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightFourthActual
    `W20ScalarT240.Terminal61EightFourth.take_value)
private abbrev take_value := p196ElevenFourteenValue

theorem selected_fourteen (a c d r : Nat)
    (h : Terminal61EightFourth.Selection 11 14 a c d r) :
    a=1 ∧ c=1 ∧ r=4 := by
  simp only [Terminal61EightFourth.Selection,Terminal61EightFourth.Eleven,
    Terminal61EightFourth.TwelveLow,Terminal61EightFourth.TwelveHigh] at h
  omega

private theorem fourteen_row64 : ∀ b : Fin 2,
    Terminal61EightFourth.row64 11 14 (1 : Fin 2) b (1 : Fin 2)=[15,9,3,10] := by
  decide +kernel

theorem caps_phase61_eleven_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 4=[7,8,11,14]) : False := by
  have entry3 : (Q rows base 61).take 3=[7,8,11] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨w,a,b,c,d,p⟩ := Terminal61EightFourth.caps_phase61_eight_fourth_profile
    width rows hc base hb 11 (Or.inl rfl) entry3
  have w14 : w.val=14 := p.wval.trans (take_value _ _ 4 3 (by decide) entry)
  have hs := p.selection
  rw [w14] at hs
  have selected := selected_fourteen a.val c.val d.val _ hs
  have a1 : a=(1 : Fin 2) := Fin.ext selected.1
  have c1 : c=(1 : Fin 2) := Fin.ext selected.2.1
  have image : Terminal61EightFourth.row64 11 w.val a b c=[15,9,3,10] := by
    rw [w14,a1,c1]
    exact fourteen_row64 b
  exact Terminal61SixFourSevenClosed.caps_phase64_ten_excluded
    width rows hc base hb (p.q64.trans image)

private theorem seven_return : ∀ d : Fin 2,
    Terminal57FiveHighMiddle.row61 (7 : Fin 19) (1 : Fin 2) d=[7,8,11,14] := by
  decide +kernel

private theorem eight_return : ∀ d : Fin 2,
    Terminal57FiveHighMiddle.row61 (8 : Fin 19) (0 : Fin 2) d=[7,8,11,15] := by
  decide +kernel

structure OriginalProfile (rows : List (List Nat)) (base : Nat) : Prop where
  middle : ∃ w x v : Fin 19, ∃ a b c d : Fin 2,
    Terminal57FiveHighMiddle.ActualProfile rows base w x v a b c d
  fifth59 : (Q rows base 59).getD 4 0=8
  cut59 : highCarryAt (Q rows base 59) (scalarCarry (base+59)) 5=0
  q61 : (Q rows base 61).take 4=[7,8,11,15]

theorem caps_phase57_thirteen_eleven_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    OriginalProfile rows base := by
  have cut := (Terminal57FiveHighFifth.caps_phase57_five_remaining_values
    width rows hc base hb hfive).2 hthirteen
  obtain ⟨w,x,v,a,b,c,d,p⟩ := Terminal57FiveHighMiddle.caps_phase57_five_high_middle_profile
    width rows hc base hb hfive (Or.inl ⟨hthirteen,cut⟩)
  have sel := p.selection
  rw [heleven] at sel
  have cases := Terminal57FiveHighMiddle.source13_eleven _ _ _ sel
    (p.lower13 (p.wval.trans hthirteen))
  rcases cases with h7 | h8
  · have v7 : v=(7 : Fin 19) := Fin.ext h7.1
    have c1 : c=(1 : Fin 2) := Fin.ext h7.2.1
    have q61 : (Q rows base 61).take 4=[7,8,11,14] := by
      have image := p.q61
      rw [v7,c1] at image
      exact image.trans (seven_return d)
    exact False.elim (caps_phase61_eleven_fourteen_excluded width rows hc base hb q61)
  · have v8 : v=(8 : Fin 19) := Fin.ext h8.1
    have c0 : c=(0 : Fin 2) := Fin.ext h8.2.1
    have q61 : (Q rows base 61).take 4=[7,8,11,15] := by
      have image := p.q61
      rw [v8,c0] at image
      exact image.trans (eight_return d)
    exact {
      middle := ⟨w,x,v,a,b,c,d,p⟩
      fifth59 := p.vval.symm.trans h8.1
      cut59 := p.ccut.symm.trans h8.2.1
      q61 := q61 }

#print axioms selected_fourteen
#print axioms caps_phase61_eleven_fourteen_excluded
#print axioms caps_phase57_thirteen_eleven_return
end W20ScalarT240.Terminal61EightElevenFourteenClosed
