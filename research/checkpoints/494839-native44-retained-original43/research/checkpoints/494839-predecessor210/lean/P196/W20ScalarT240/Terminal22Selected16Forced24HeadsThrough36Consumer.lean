import P196.W20ScalarT240.Terminal22Selected16Forced24HeadsThrough36Defs
import P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport

namespace W20ScalarT240.Terminal22Selected16Forced24HeadsThrough36
open ExceptionalPrefix JointChargeSupport PrefixTreeForest Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Conditional transport of the SAME actual rows. No provider coverage,
fixed suffix inlet, packed-code value or physical realization is assumed. -/
theorem caps_certificate_endpoint
    (cert : Certificate)
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13)
    (hentry : (rows.getD (b+25) []).take 12∈seedRows) :
    (rows.getD (b+36) []).take 10∈forestMembers (cert.forest 36) := by
  have guards := Terminal22Selected16ShorterProviders.caps_shorter_guards
    width rows hc b hb hw15 h27 h36
  have at25 : (rows.getD (b+25) []).take 12∈forestMembers (cert.forest 25) :=
    cert.seed_cover _ hentry
  have hg26 : oneGuard 26 ((rows.getD (b+26) []).take 12)=true :=
    guards 26 (by decide) (by decide)
  have at26 : (rows.getD (b+26) []).take 12∈forestMembers (cert.forest 26) := by
    exact caps_forest_forward_mem width rows hc b hb
      25 (by decide) 12 (by decide) (by omega)
      (forestMembers (cert.forest 25)) (cert.forest 26) (oneGuard 26)
      at25 hg26 (cert.steps 25 (by decide) (by decide))
  have hg27 : oneGuard 27 ((rows.getD (b+27) []).take 12)=true :=
    guards 27 (by decide) (by decide)
  have at27 : (rows.getD (b+27) []).take 12∈forestMembers (cert.forest 27) := by
    exact caps_forest_forward_mem width rows hc b hb
      26 (by decide) 12 (by decide) (by omega)
      (forestMembers (cert.forest 26)) (cert.forest 27) (oneGuard 27)
      at26 hg27 (cert.steps 26 (by decide) (by decide))
  have hg28 : oneGuard 28 ((rows.getD (b+28) []).take 12)=true :=
    guards 28 (by decide) (by decide)
  have at28 : (rows.getD (b+28) []).take 12∈forestMembers (cert.forest 28) := by
    exact caps_forest_forward_mem width rows hc b hb
      27 (by decide) 12 (by decide) (by omega)
      (forestMembers (cert.forest 27)) (cert.forest 28) (oneGuard 28)
      at27 hg28 (cert.steps 27 (by decide) (by decide))
  have hg29 : oneGuard 29 ((rows.getD (b+29) []).take 11)=true :=
    guards 29 (by decide) (by decide)
  have at29 : (rows.getD (b+29) []).take 11∈forestMembers (cert.forest 29) := by
    exact caps_forest_forward_mem width rows hc b hb
      28 (by decide) 12 (by decide) (by omega)
      (forestMembers (cert.forest 28)) (cert.forest 29) (oneGuard 29)
      at28 hg29 (cert.steps 28 (by decide) (by decide))
  have hg30 : oneGuard 30 ((rows.getD (b+30) []).take 11)=true :=
    guards 30 (by decide) (by decide)
  have at30 : (rows.getD (b+30) []).take 11∈forestMembers (cert.forest 30) := by
    exact caps_forest_forward_mem width rows hc b hb
      29 (by decide) 11 (by decide) (by omega)
      (forestMembers (cert.forest 29)) (cert.forest 30) (oneGuard 30)
      at29 hg30 (cert.steps 29 (by decide) (by decide))
  have hg31 : oneGuard 31 ((rows.getD (b+31) []).take 11)=true :=
    guards 31 (by decide) (by decide)
  have at31 : (rows.getD (b+31) []).take 11∈forestMembers (cert.forest 31) := by
    exact caps_forest_forward_mem width rows hc b hb
      30 (by decide) 11 (by decide) (by omega)
      (forestMembers (cert.forest 30)) (cert.forest 31) (oneGuard 31)
      at30 hg31 (cert.steps 30 (by decide) (by decide))
  have hg32 : oneGuard 32 ((rows.getD (b+32) []).take 11)=true :=
    guards 32 (by decide) (by decide)
  have at32 : (rows.getD (b+32) []).take 11∈forestMembers (cert.forest 32) := by
    exact caps_forest_forward_mem width rows hc b hb
      31 (by decide) 11 (by decide) (by omega)
      (forestMembers (cert.forest 31)) (cert.forest 32) (oneGuard 32)
      at31 hg32 (cert.steps 31 (by decide) (by decide))
  have hg33 : oneGuard 33 ((rows.getD (b+33) []).take 10)=true :=
    guards 33 (by decide) (by decide)
  have at33 : (rows.getD (b+33) []).take 10∈forestMembers (cert.forest 33) := by
    exact caps_forest_forward_mem width rows hc b hb
      32 (by decide) 11 (by decide) (by omega)
      (forestMembers (cert.forest 32)) (cert.forest 33) (oneGuard 33)
      at32 hg33 (cert.steps 32 (by decide) (by decide))
  have hg34 : oneGuard 34 ((rows.getD (b+34) []).take 10)=true :=
    guards 34 (by decide) (by decide)
  have at34 : (rows.getD (b+34) []).take 10∈forestMembers (cert.forest 34) := by
    exact caps_forest_forward_mem width rows hc b hb
      33 (by decide) 10 (by decide) (by omega)
      (forestMembers (cert.forest 33)) (cert.forest 34) (oneGuard 34)
      at33 hg34 (cert.steps 33 (by decide) (by decide))
  have hg35 : oneGuard 35 ((rows.getD (b+35) []).take 10)=true :=
    guards 35 (by decide) (by decide)
  have at35 : (rows.getD (b+35) []).take 10∈forestMembers (cert.forest 35) := by
    exact caps_forest_forward_mem width rows hc b hb
      34 (by decide) 10 (by decide) (by omega)
      (forestMembers (cert.forest 34)) (cert.forest 35) (oneGuard 35)
      at34 hg35 (cert.steps 34 (by decide) (by decide))
  have hg36 : oneGuard 36 ((rows.getD (b+36) []).take 10)=true :=
    guards 36 (by decide) (by decide)
  have at36 : (rows.getD (b+36) []).take 10∈forestMembers (cert.forest 36) := by
    exact caps_forest_forward_mem width rows hc b hb
      35 (by decide) 10 (by decide) (by omega)
      (forestMembers (cert.forest 35)) (cert.forest 36) (oneGuard 36)
      at35 hg36 (cert.steps 35 (by decide) (by decide))
  exact at36

#print axioms caps_certificate_endpoint
end W20ScalarT240.Terminal22Selected16Forced24HeadsThrough36
