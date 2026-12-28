import P196.W20ScalarT240.Terminal73ElevenEightFifth
import P196.W20ScalarT240.Terminal73ElevenOneCutFifthActual
import P196.W20ScalarT240.Terminal77FourReturnRefined

/-! Seven exact correlated fifth tuples on the SAME actual fourth8 branch. -/
namespace W20ScalarT240.Terminal73ElevenEightFifth
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_third11_eight_fifth_sharp
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 5≤width)
    (hz : (rows.getD (b+73) []).getD 2 0=11)
    (four : (rows.getD (b+73) []).getD 3 0=8) :
    let A := rows.getD (b+73) []
    let B := rows.getD (b+74) []
    let C := rows.getD (b+75) []
    let D := rows.getD (b+76) []
    let s := actualState b A B C D
    SharpProfile (A.getD 4 0) (s 5).hiA (B.getD 4 0)
      (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0) := by
  let A := rows.getD (b+73) []
  let B := rows.getD (b+74) []
  let C := rows.getD (b+75) []
  let D := rows.getD (b+76) []
  let s := actualState b A B C D
  have run : Run b width A B C D s := caps_run width rows hc b hb (by omega)
  have old := Terminal73ElevenOneCutFifth.caps_third11_three_eight_fifth
    width rows hc b hb hw hz (Or.inr four)
  have bounds := old.2.2.2.2 four
  have cut := Terminal73ElevenOneCut.caps_third11_three_eight_one_cut
    width rows hc b hb hw hz (Or.inr four)
  have late := Terminal77FourReturnRefined.caps_phase76_zero_four_fifth_six_cover
    width rows hc b hb hw cut.2
  exact run_eight_fifth_sharp b width A B C D s run hw four
    bounds.1 bounds.2.1 old.1 late

#print axioms caps_third11_eight_fifth_sharp
end W20ScalarT240.Terminal73ElevenEightFifth
