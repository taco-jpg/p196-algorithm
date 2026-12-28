import P196.W20ScalarT240.Terminal73ElevenFourthEquations
import P196.W20ScalarT240.Terminal76ZeroFourth
import P196.W20ScalarT240.Terminal73SixteenClosed
import P196.W20ScalarT240.Terminal73MiddleThird
import P196.W20ScalarT240.Terminal73FifteenZeroCut

/-! The surviving third11 branch has three correlated fourth profiles.
The outgoing persistent trap removes the return fourth value8. -/
namespace W20ScalarT240.Terminal73ElevenBoundary
open ColumnNormalization Terminal73ThirdReturn Terminal73SixteenClosed
open Terminal76ZeroFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_third11_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11) :
    FourthProfile ((rows.getD (b+73) []).getD 3 0)
      (highCarryAt (rows.getD (b+73) []) (scalarCarry (b+73)) 4)
      ((rows.getD (b+74) []).getD 3 0)
      (highCarryAt (rows.getD (b+74) []) (scalarCarry (b+74)) 3)
      (highCarryAt (rows.getD (b+74) []) (scalarCarry (b+74)) 4)
      ((rows.getD (b+75) []).getD 3 0)
      (highCarryAt (rows.getD (b+75) []) (scalarCarry (b+75)) 4)
      ((rows.getD (b+76) []).getD 3 0) := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := Terminal73WholeSuffix.actualState b A B C D
  have hr : Terminal73WholeSuffix.Run b width A B C D s :=
    Terminal73WholeSuffix.caps_run width rows hc b hb (by omega)
  have profile := caps_third11_profile_refined width rows hc b hb (by omega) hz
  have ret := caps_phase76_zero_fourth_cover width rows hc b hb (by omega) profile.2.2
  have band := Terminal73MiddleThird.caps_middle_fourth_band
    width rows hc b hb hw (by omega) (by omega)
  have lower := band.1
  have upper := band.2
  have yl : 2≤A.getD 3 0 := by
    change (rows.getD (b+73) []).getD 2 0-9≤A.getD 3 0 at lower
    omega
  have yu : A.getD 3 0≤13 := by
    change A.getD 3 0≤(rows.getD (b+73) []).getD 2 0+2 at upper
    omega
  exact run_eleven_fourth_profile b width A B C D s hr (by omega)
    hz profile.1 profile.2.1 yl yu ret

#print axioms run_eleven_fourth_profile
#print axioms caps_third11_fourth_profile
end W20ScalarT240.Terminal73ElevenBoundary
