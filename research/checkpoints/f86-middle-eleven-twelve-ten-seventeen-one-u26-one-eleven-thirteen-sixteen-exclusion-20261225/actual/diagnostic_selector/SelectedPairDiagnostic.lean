import SeventeenOneU26OneFiftyTwoPairs2829
open P196.Research.SeventeenOneU26OneFiftyTwoPairs2829
set_option autoImplicit false
set_option Elab.async false
theorem selected_pair_diagnostic (t0 r0 a0 b0 c0 t r q a b c : Nat)
    (h : ((11,t0,r0,13,a0,b0,c0),(11,t,r,q,a,b,c)) ∈ AllowedPairs52) :
    t=4 ∧ r=8 ∧ q=16 ∧ a=1 := by
  simp [AllowedPairs52,Prod.mk.injEq] at h
  trace_state
  omega

