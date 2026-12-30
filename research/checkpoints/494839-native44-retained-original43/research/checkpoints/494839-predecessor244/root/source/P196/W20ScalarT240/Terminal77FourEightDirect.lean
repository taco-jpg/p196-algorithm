import P196.W20ScalarT240.Terminal77FourEightDirectAlgebra
import P196.W20ScalarT240.Terminal0SixFourthReturn
import P196.W20ScalarT240.LatePrefixBoundary
import P196.W20ScalarT240.LatePrefixTransport
import P196.W20ScalarT240.ColumnNormalization

/-! Direct explicit-prefix return, avoiding the broader held low-profile producer. -/
namespace W20ScalarT240.Terminal77FourEightDirect
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_phase77_3248_direct_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+77) []).take 4=[3,2,4,8]) :
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 4=0 ∧
    highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4=0 ∧
    (rows.getD ((base+80)%240) []).take 4=[17,3,6,11] := by
  let a := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 4
  let b := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 4
  let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4
  have e77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 4 (by decide) hw
  have e78 := caps_late_partial_edge width rows hc base hb
    78 (by decide) (by decide) 4 (by decide) hw
  have e79 := LatePrefixBoundary.caps_phase79_partial_edge width rows hc base hb
    4 (by decide) hw
  have f77 := partial_edge_forward 77 _ _ a e77
  have f78 := partial_edge_forward 78 _ _ b e78
  have f79 := partial_edge_forward 79 _ _ e e79
  have q78 : (rows.getD (base+78) []).take 4=[7,4,8,16+a] := by
    have h := f77.2
    change (rows.getD (base+78) []).take 4=
      step 77 ((rows.getD (base+77) []).take 4) a at h
    rw [hentry,eight_step77 a f77.1] at h
    exact h
  have q79 : (rows.getD (base+79) []).take 4=[8,11,12,15+a] := by
    have h := f78.2
    change (rows.getD (base+79) []).take 4=
      step 78 ((rows.getD (base+78) []).take 4) b at h
    rw [q78,eight_step78 a b f77.1 f78.1] at h
    exact h
  have next : (rows.getD ((base+80)%240) []).take 4=[17,3,6,11+2*a+e] := by
    have h := f79.2
    change (rows.getD ((base+80)%240) []).take 4=
      step 79 ((rows.getD (base+79) []).take 4) e at h
    rw [q79,eight_step79 a e f77.1 f79.1] at h
    exact h
  have ab : a≤1 := f77.1
  have eb : e≤1 := f79.1
  have cover := Terminal0SixFourthReturn.caps_next_base_1736_fourth_cover_refined
    width rows hc base hb hw (11+2*a+e) (by omega) next
  have selected := eight_return_gate a e ab eb cover
  refine ⟨selected.1,selected.2,?_⟩
  simpa only [selected.1,selected.2] using next

#print axioms caps_phase77_3248_direct_cuts
end W20ScalarT240.Terminal77FourEightDirect
