import P196.W20ScalarT240.Terminal73ElevenEightTightIncoming
import P196.W20ScalarT240.Terminal73MiddleThird

/-! Exact actual attachment of the sixth coefficient plus its reverse carry. -/
namespace W20ScalarT240.Terminal73ElevenEightTightIncoming
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_third11_eight_small_sixth_tight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hz : (rows.getD (base+73) []).getD 2 0=11)
    (four : (rows.getD (base+73) []).getD 3 0=8)
    (plo : 5≤(rows.getD (base+73) []).getD 4 0)
    (phi : (rows.getD (base+73) []).getD 4 0≤8) :
    (rows.getD (base+73) []).getD 5 0+
      highCarryAt (rows.getD (base+73) []) (scalarCarry (base+73)) 6≤
      (rows.getD (base+73) []).getD 4 0+5 := by
  let U := rows.getD (base+71) []
  let V := rows.getD (base+72) []
  let A := rows.getD (base+73) []
  let s := Terminal73WholeIncoming.actualState base U V A
  have run : Terminal73WholeIncoming.Run base width U V A s :=
    Terminal73WholeIncoming.caps_run width rows hc base hb (by omega)
  have middle := Terminal73MiddleThird.incoming_run_middle_adjacent
    base width U V A s run (by omega) (by omega) (by omega)
  have predecessor : V.getD 3 0=3 ∨ V.getD 3 0=12 := by
    have h := middle.1
    have z : A.getD 2 0=11 := hz
    omega
  exact incoming_run_eight_small_sixth_tight
    base width U V A s run hw predecessor four plo phi

#print axioms caps_third11_eight_small_sixth_tight
end W20ScalarT240.Terminal73ElevenEightTightIncoming
