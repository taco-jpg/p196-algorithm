import P196.W20ScalarT240.Terminal61EightTwelveElevenTenClosedActual
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenThirteenReturnActual

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenClosed
open ExceptionalPrefix ColumnNormalization
open Terminal65SeventeenSevenSmallFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_phase57_five_seventeen_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hsixteen : (Q rows base 57).getD 4 0=16) : False := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,prior⟩ :=
    Terminal57FiveSeventeenSixteenThirteenReturn.caps_phase57_five_seventeen_sixteen_thirteen_return_profile
      width rows hc base hb hfive hseventeen hsixteen
  exact Terminal61EightTwelveElevenTenClosed.profile_ten_excluded
    width rows hc base hb (Nat.le_trans (by decide : 6≤8) prior.width_eight) prior.future61

#print axioms caps_phase57_five_seventeen_sixteen_excluded
end W20ScalarT240.Terminal57FiveSeventeenSixteenClosed
