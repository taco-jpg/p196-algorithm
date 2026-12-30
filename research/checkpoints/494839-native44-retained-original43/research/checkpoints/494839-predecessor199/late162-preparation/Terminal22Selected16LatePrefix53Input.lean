import P196.W20ScalarT240.LatePrefixTransport
import P196.W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough53Tree53

namespace W20ScalarT240.Terminal22Selected16LatePrefix53Input
open LatePrefixTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def initial53 : List (List Nat) :=
  Terminal22Selected16CodeOneThirdResidualThrough53.fullAt53

def depth (s : Nat) : Nat := 13-(s-21)/4

theorem initial53_count : initial53.length=162 := by
  decide +kernel

/-- Same-row head condition only; no old terminal guard is extended. -/
theorem caps_guards54_to69
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs0 : 54≤s) (hs1 : s≤69) :
    headGuard s ((rows.getD (b+s) []).take (depth s))=true := by
  apply caps_late_head_guard width rows hc b hb s hs0 (by omega)
  unfold depth
  omega

#print axioms initial53_count
#print axioms caps_guards54_to69
end W20ScalarT240.Terminal22Selected16LatePrefix53Input
