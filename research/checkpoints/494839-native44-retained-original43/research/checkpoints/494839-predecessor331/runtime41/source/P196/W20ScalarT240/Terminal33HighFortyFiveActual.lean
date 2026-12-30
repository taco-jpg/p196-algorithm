import P196.W20ScalarT240.Terminal41FourThirdActual
import P196.W20ScalarT240.Terminal33HighRefined

namespace W20ScalarT240.Terminal33HighFortyFive
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The complete incoming33 history and complete new41-to45 history use
one original caps caller and the identical base and rows. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal33HighRefined.RefinedProfile rows base
  future : ∃ a b c d : Fin 2,
    Terminal41FourThird.ActualProfile rows base a b c d

theorem caps_phase33_high_forty_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    ActualProfile rows base := by
  have prior := Terminal33HighRefined.caps_phase33_high_refined_profile
    width rows hc base hb entry
  have future := Terminal41FourThird.caps_phase41_four_third_profile
    width rows hc base hb prior.q41 prior.third41
  exact {
    prior := prior
    future := future
  }

theorem caps_phase33_high_forty_five_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    (rows.getD (base+41) []).take 3=[2,4,5] ∧
    (rows.getD (base+45) []).take 2=[9,7] ∧
    (rows.getD (base+45) []).getD 2 0∈[2,3,4,6,7] ∧
    highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0 ∧
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1 := by
  have p := caps_phase33_high_forty_five_profile width rows hc base hb entry
  obtain ⟨a,b,c,d,q⟩ := p.future
  exact ⟨q.q41,q.q45,q.third45,q.acut.symm.trans q.a_one,
    q.ccut.symm.trans q.c_zero,p.prior.cut39,p.prior.cut43⟩

#print axioms caps_phase33_high_forty_five_profile
#print axioms caps_phase33_high_forty_five_values
end W20ScalarT240.Terminal33HighFortyFive
