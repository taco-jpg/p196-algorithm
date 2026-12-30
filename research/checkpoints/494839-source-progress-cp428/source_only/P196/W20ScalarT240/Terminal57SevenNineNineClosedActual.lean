import Lean
import P196.W20ScalarT240.Terminal57SevenNineNineClosedAlgebra
import P196.W20ScalarT240.Terminal57SevenNineBoundedActual
import P196.W20ScalarT240.Terminal61SixFourSixFifthActual

namespace W20ScalarT240.Terminal57SevenNineNineClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196SevenNineNineValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.take_value)
private abbrev take_value := p196SevenNineNineValue
elab "p196SevenNineNineForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.actual_forward)
private abbrev actual_forward := p196SevenNineNineForward
elab "p196SevenNineNineCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.actual_cut)
private abbrev actual_cut := p196SevenNineNineCut
elab "p196SevenNineNinePhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.phase_lt)
private abbrev phase_lt := p196SevenNineNinePhase

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  prior57 : ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal57SevenFourthFifth.ActualProfile rows base z A B C D
  later61 : ∃ x : Fin 19, ∃ A B C D E : Fin 2,
    Terminal61SixFourSixFifth.ActualProfile rows base x A B C D E
  width_six : 6≤width
  q57 : (Q rows base 57).take 6=[8,9,7,7,9,9]
  q58 : (Q rows base 58).take 6=[16,18,14,15,9,9]
  q59 : (Q rows base 59).take 6=[15,16,14,11,5,9]
  q60 : (Q rows base 60).take 6=[11,14,10,3,12,9]
  q61 : (Q rows base 61).take 5=[7,6,4,6,2+d.val]
  acut : a.val=H rows base 57 6
  bcut : b.val=H rows base 58 6
  ccut : c.val=H rows base 59 6
  dcut : d.val=H rows base 60 6
  a_one : a.val=1
  b_zero : b.val=0
  c_one : c.val=1
  cut57_five : H rows base 57 5=1
  cut58_five : H rows base 58 5=0
  cut59_five : H rows base 59 5=1
  cut64_three : H rows base 64 3=0

theorem caps_phase57_seven_nine_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 6=[8,9,7,7,9,9]) :
    ∃ a b c d : Fin 2, ActualProfile width rows base a b c d := by
  have entry4 : (Q rows base 57).take 4=[8,9,7,7] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  have entry5 : (Q rows base 57).take 5=[8,9,7,7,9] := by
    simpa only [List.take_take] using congrArg (List.take 5) entry
  have value5 : (Q rows base 57).getD 4 0=9 :=
    take_value _ _ 6 4 (by decide) entry
  have value6 : (Q rows base 57).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) entry
  have hw6 := Terminal57SevenFourthRefined.caps_phase57_seven_fourth_width_six
    width rows hc base hb entry4
  obtain ⟨z,A,B,C,D,prior⟩ :=
    Terminal57SevenFourthFifth.caps_phase57_seven_fourth_fifth_profile
      width rows hc base hb entry4
  have pairs := Terminal57SevenFourthFifth.profile_pairs _ _ _ _ _ _ _ _ prior.scalar
  have z9 : z.val=9 := prior.zval.trans value5
  have A1 : A.val=1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs
    omega
  have cut57 : H rows base 57 5=1 := prior.acut.symm.trans A1
  have future := Terminal57SevenNineBounded.caps_phase57_seven_nine_bounded_future
    width rows hc base hb entry5 (by omega)
  have cut58 : H rows base 58 5=0 := future.1
  have cut59 : H rows base 59 5=1 := future.2.1
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have linked57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 5 hw6 _ entry a acut
  change H rows base 57 5=(9+a.val)/10 at linked57
  have a1 : a.val=1 := by
    have ha := a.isLt
    rw [cut57] at linked57
    omega
  have literal := literal_rows d
  have q58 : (Q rows base 58).take 6=[16,18,14,15,9,9] := by
    change (Q rows base 58).take 6=
      (step 57 ((Q rows base 57).take 6) a.val).take 6 at out57
    rw [entry,a1] at out57
    exact out57.trans literal.1
  have linked58 := actual_cut width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 5 hw6 _ q58 b bcut
  change H rows base 58 5=(9+b.val)/10 at linked58
  have b0 : b.val=0 := by
    have hb' := b.isLt
    rw [cut58] at linked58
    omega
  have q59 : (Q rows base 59).take 6=[15,16,14,11,5,9] := by
    change (Q rows base 59).take 6=
      (step 58 ((Q rows base 58).take 6) b.val).take 6 at out58
    rw [q58,b0] at out58
    exact out58.trans literal.2.1
  have linked59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 c ccut
  change H rows base 59 5=(9+c.val)/10 at linked59
  have c1 : c.val=1 := by
    have hc' := c.isLt
    rw [cut59] at linked59
    omega
  have q60 : (Q rows base 60).take 6=[11,14,10,3,12,9] := by
    change (Q rows base 60).take 6=
      (step 59 ((Q rows base 59).take 6) c.val).take 6 at out59
    rw [q59,c1] at out59
    exact out59.trans literal.2.2.1
  have q61 : (Q rows base 61).take 5=[7,6,4,6,2+d.val] := by
    change (Q rows base 61).take 5=
      (step 60 ((Q rows base 60).take 6) d.val).take 5 at out60
    rw [q60] at out60
    exact out60.trans literal.2.2.2
  have entry61 : (Q rows base 61).take 4=[7,6,4,6] := by
    simpa only [List.take_take] using congrArg (List.take 4) q61
  obtain ⟨x,I,J,K,L,M,later⟩ :=
    Terminal61SixFourSixFifth.caps_phase61_six_four_six_fifth_profile
      width rows hc base hb entry61
  exact ⟨a,b,c,d,{
    prior57 := ⟨z,A,B,C,D,prior⟩
    later61 := ⟨x,I,J,K,L,M,later⟩
    width_six := hw6
    q57 := entry
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    a_one := a1
    b_zero := b0
    c_one := c1
    cut57_five := cut57
    cut58_five := cut58
    cut59_five := cut59
    cut64_three := future.2.2.2.2.2.2 }⟩

theorem caps_phase57_seven_nine_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 6=[8,9,7,7,9,9]) : False := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase57_seven_nine_nine_profile width rows hc base hb entry
  obtain ⟨x,A,B,C,D,E,later⟩ := p.later61
  have value := take_value _ _ 5 4 (by decide) p.q61
  change (Q rows base 61).getD 4 0=2+d.val at value
  have xval : x.val=2+d.val := later.trace.xval.trans value
  have selected := Terminal61SixFourSixFifth.profile_values
    _ _ _ _ _ _ _ _ _ _ later.selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  have hd := d.isLt
  omega

#print axioms caps_phase57_seven_nine_nine_profile
#print axioms caps_phase57_seven_nine_nine_excluded
end W20ScalarT240.Terminal57SevenNineNineClosed
