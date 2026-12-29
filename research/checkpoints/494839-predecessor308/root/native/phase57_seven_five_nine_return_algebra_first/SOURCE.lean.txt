import P196.W20ScalarT240.Terminal57NineZeroReturnAlgebra
namespace W20ScalarT240.Terminal57SevenFiveNineReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def row58 : List Nat := (step 57 [8,9,5,17,12,14,9] 0).take 7
def row59 (a : Fin 2) : List Nat :=
  (step 58 (row58) a.val).take 7
def row60 (a b : Fin 2) : List Nat :=
  (step 59 (row59 a) b.val).take 7
def row61 (a b c : Fin 2) : List Nat :=
  (step 60 (row60 a b) c.val).take 6
def row62 (a b c d : Fin 2) : List Nat :=
  (step 61 (row61 a b c) d.val).take 6
def row63 (a b c d e : Fin 2) : List Nat :=
  (step 62 (row62 a b c d) e.val).take 6
def row64 (a b c d e f : Fin 2) : List Nat :=
  (step 63 (row63 a b c d e) f.val).take 6
def row65 (a b c d e f g : Fin 2) : List Nat :=
  (step 64 (row64 a b c d e f) g.val).take 5

private def Gate (a b c d e f g : Fin 2) : Prop :=
  Terminal57NineZeroReturn.Allowed ((row61 a b c).getD 2 0) ((row61 a b c).getD 3 0)
    ((row65 a b c d e f g).getD 1 0) ((row65 a b c d e f g).getD 2 0) →
  (row65 a b c d e f g).take 4=[5,17,11,8]
private noncomputable instance (a b c d e f g : Fin 2) : Decidable (Gate a b c d e f g) := by
  unfold Gate Terminal57NineZeroReturn.Allowed
  infer_instance
private theorem cells : ∀ a b c d e f g : Fin 2, Gate a b c d e f g := by
  decide +kernel

theorem certificate (a b c d e f g : Fin 2)
    (later : Terminal57NineZeroReturn.Allowed ((row61 a b c).getD 2 0) ((row61 a b c).getD 3 0)
      ((row65 a b c d e f g).getD 1 0) ((row65 a b c d e f g).getD 2 0)) :
    (row65 a b c d e f g).take 4=[5,17,11,8] := cells a b c d e f g later

#print axioms certificate
end W20ScalarT240.Terminal57SevenFiveNineReturn
