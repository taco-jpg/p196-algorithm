import P196.W20ScalarT240.Terminal77FourFifthFourReturnAlgebra
import P196.W20ScalarT240.Terminal0SixElevenFifth
import P196.W20ScalarT240.LatePrefixBoundary
import P196.W20ScalarT240.LatePrefixTransport
import P196.W20ScalarT240.ColumnNormalization

/-! Shared actual return for Q77 prefix32484, with all carries on the same rows. -/
namespace W20ScalarT240.Terminal77FourFifthFourReturn
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_phase77_32484_return_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+77) []).take 5=[3,2,4,8,4])
    (hcut : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1) :
    highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5=0 ∧
    highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=1 ∧
    (rows.getD ((base+80)%240) []).take 5=[17,3,6,11,14] := by
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5
  let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5
  let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5
  have e77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 5 (by decide) hw
  have e78 := caps_late_partial_edge width rows hc base hb
    78 (by decide) (by decide) 5 (by decide) hw
  have e79 := LatePrefixBoundary.caps_phase79_partial_edge width rows hc base hb
    5 (by decide) hw
  have f77 := partial_edge_forward 77 _ _ b e77
  have f78 := partial_edge_forward 78 _ _ c e78
  have f79 := partial_edge_forward 79 _ _ e e79
  have b1 : b=1 := hcut
  have q78 : (rows.getD (base+78) []).take 5=
      step 77 ((rows.getD (base+77) []).take 5) b := f77.2
  have q79 : (rows.getD (base+79) []).take 5=
      step 78 ((rows.getD (base+78) []).take 5) c := f78.2
  have q80 : (rows.getD ((base+80)%240) []).take 5=[17,3,6,11,13+2*c+e] := by
    have h := f79.2
    change (rows.getD ((base+80)%240) []).take 5=
      step 79 ((rows.getD (base+79) []).take 5) e at h
    rw [q79,q78,hentry,b1,four_fifth_return_steps c e f78.1 f79.1] at h
    exact h
  have xb : 13+2*c+e≤18 := by
    have cb := f78.1
    have eb := f79.1
    omega
  have cover := Terminal0SixElevenFifth.caps_next_base_173611_fifth_cover
    width rows hc base hb hw (13+2*c+e) xb q80
  have gate := four_fifth_return_gate c e f78.1 f79.1 cover
  exact ⟨gate.1,gate.2.1,by simpa only [gate.2.2] using q80⟩

#print axioms caps_phase77_32484_return_cuts
end W20ScalarT240.Terminal77FourFifthFourReturn
