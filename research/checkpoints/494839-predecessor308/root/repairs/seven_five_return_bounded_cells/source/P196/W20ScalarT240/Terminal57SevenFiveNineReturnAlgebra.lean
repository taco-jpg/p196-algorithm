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
private theorem two_cases (x : Fin 2) : x=0 ∨ x=1 := by
  have h : x.val=0 ∨ x.val=1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem cells_000 : ∀ d e f g : Fin 2, Gate 0 0 0 d e f g := by
  decide +kernel

private theorem cells_001 : ∀ d e f g : Fin 2, Gate 0 0 1 d e f g := by
  decide +kernel

private theorem cells_010 : ∀ d e f g : Fin 2, Gate 0 1 0 d e f g := by
  decide +kernel

private theorem cells_011 : ∀ d e f g : Fin 2, Gate 0 1 1 d e f g := by
  decide +kernel

private theorem cells_100 : ∀ d e f g : Fin 2, Gate 1 0 0 d e f g := by
  decide +kernel

private theorem cells_101 : ∀ d e f g : Fin 2, Gate 1 0 1 d e f g := by
  decide +kernel

private theorem cells_110 : ∀ d e f g : Fin 2, Gate 1 1 0 d e f g := by
  decide +kernel

private theorem cells_111 : ∀ d e f g : Fin 2, Gate 1 1 1 d e f g := by
  decide +kernel

private theorem cells : ∀ a b c d e f g : Fin 2, Gate a b c d e f g := by
  intro a b c d e f g
  rcases two_cases a with rfl | rfl
  all_goals rcases two_cases b with rfl | rfl
  all_goals rcases two_cases c with rfl | rfl
  · exact cells_000 d e f g
  · exact cells_001 d e f g
  · exact cells_010 d e f g
  · exact cells_011 d e f g
  · exact cells_100 d e f g
  · exact cells_101 d e f g
  · exact cells_110 d e f g
  · exact cells_111 d e f g

theorem certificate (a b c d e f g : Fin 2)
    (later : Terminal57NineZeroReturn.Allowed ((row61 a b c).getD 2 0) ((row61 a b c).getD 3 0)
      ((row65 a b c d e f g).getD 1 0) ((row65 a b c d e f g).getD 2 0)) :
    (row65 a b c d e f g).take 4=[5,17,11,8] := cells a b c d e f g later

#print axioms certificate
end W20ScalarT240.Terminal57SevenFiveNineReturn
