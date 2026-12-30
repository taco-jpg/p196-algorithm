import P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextAlgebra

namespace W20ScalarT240.Terminal57FiveFifteenFourteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fixed58 :
    Terminal57FiveFifteenFourteenNext.row58 (1 : Fin 2) (0 : Fin 2)=
      [16,18,11,11,9,9] := by
  decide +kernel

def row59 (u : Fin 19) (b : Fin 2) : List Nat :=
  (step 58 [16,18,11,11,9,9,u.val] b.val).take 7
def row60 (u : Fin 19) (b c : Fin 2) : List Nat :=
  (step 59 (row59 u b) c.val).take 7
def row61 (u : Fin 19) (b c d : Fin 2) : List Nat :=
  (step 60 (row60 u b c) d.val).take 6

private theorem checked_forward : ∀ u : Fin 19, ∀ b c d : Fin 2,
    (u.val+b.val)/10=0 →
    ((row59 u b).getD 6 0+c.val)/10=0 →
    row61 u b c d=[7,8,12,11,11,18] := by
  decide +kernel

theorem forward_certificate (u : Fin 19) (b c d : Fin 2)
    (first : (u.val+b.val)/10=0)
    (middle : ((row59 u b).getD 6 0+c.val)/10=0) :
    row61 u b c d=[7,8,12,11,11,18] :=
  checked_forward u b c d first middle

def late62 (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,11,11,18] a.val).take 6
def late63 (a b : Fin 2) : List Nat :=
  (step 62 (late62 a) b.val).take 6

theorem late_high (a b c : Fin 2) :
    ((late63 a b).getD 5 0+c.val)/10=1 := by
  have checked : ∀ a b c : Fin 2,
      ((late63 a b).getD 5 0+c.val)/10=1 := by
    decide +kernel
  exact checked a b c

#print axioms fixed58
#print axioms forward_certificate
#print axioms late_high
end W20ScalarT240.Terminal57FiveFifteenFourteenClosed
