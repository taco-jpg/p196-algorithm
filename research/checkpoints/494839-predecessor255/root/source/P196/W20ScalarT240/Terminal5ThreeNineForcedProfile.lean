import P196.W20ScalarT240.Terminal5ThreeNineTailActual
import P196.W20ScalarT240.Terminal11SevenFutureActual

/-! Composition on the same actual caps. Native invocation waits for the
original Terminal11SevenFutureActual provider; no independent replay. -/
namespace W20ScalarT240.Terminal5ThreeNineForcedProfile
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false

theorem caps_phase5_71039_forced_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+5) []).take 4=[7,10,3,9]) :
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 4=1 ∧
    highCarryAt (rows.getD (base+6) []) (scalarCarry (base+6)) 4=0 ∧
    highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 4=1 ∧
    highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 3=1 ∧
    highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 3=0 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 2=0 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 2=1 ∧
    (rows.getD (base+7) []).take 4=[10,6,8,17] ∧
    (rows.getD (base+8) []).take 4=[1,13,17,15] ∧
    (rows.getD (base+9) []).take 3=[5,12,14] ∧
    (rows.getD (base+10) []).take 3=[11,5,10] ∧
    (rows.getD (base+11) []).take 3=[1,7,6] ∧
    (rows.getD (base+12) []).take 3=[3,14,12] ∧
    (rows.getD (base+13) []).take 2=[8,8] ∧
    (rows.getD (base+14) []).take 2=[17,16] ∧
    (rows.getD (base+15) []).take 2=[8,15] ∧
    (rows.getD (base+16) []).take 2=[17,11] ∧
    (rows.getD (base+17) []).take 1=[10] := by
  obtain ⟨cut5,n,lower,_upper,q11,conditional⟩ :=
    Terminal5ThreeNineTail.caps_phase5_71039_tail_profile width rows hc base hb hw hentry
  obtain ⟨n6,cut11,cut13,cut15,q12,q13,q14,q15,q16,q17⟩ :=
    Terminal11SevenFuture.caps_phase11_17_third_six width rows hc base hb
      (by omega) n lower q11
  obtain ⟨cut6,cut7,cut9,q7,q8,q9,q10⟩ := conditional n6
  exact ⟨cut5,cut6,cut7,cut9,cut11,cut13,cut15,q7,q8,q9,q10,
    by simpa only [n6] using q11,q12,q13,q14,q15,q16,q17⟩

#print axioms caps_phase5_71039_forced_profile
end W20ScalarT240.Terminal5ThreeNineForcedProfile
