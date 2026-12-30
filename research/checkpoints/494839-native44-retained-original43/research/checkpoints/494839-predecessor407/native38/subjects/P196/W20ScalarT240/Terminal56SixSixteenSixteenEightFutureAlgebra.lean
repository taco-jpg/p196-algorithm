import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source_eight (p c s d k : Nat) (hd : d≤1)
    (pEight : p=8) (corner : p=8 → c=0)
    (image55 : s=2*p+c)
    (image56 : k=(s+1)%10+(16+(s+d)/10)%10) :
    c=0 ∧ s=16 ∧ k=14 := by
  have czero := corner pEight
  have ssixteen : s=16 := by omega
  have quotient : (16+d)/10=1 := by omega
  refine ⟨czero,ssixteen,?_⟩
  rw [ssixteen,quotient] at image56
  simpa using image56

theorem row58_literal :
    (step 57 [8,9,7,8,14,14] 0).take 6=[16,18,14,17,9,9] := by rfl

def row59 (f : Fin 2) : List Nat :=
  (step 58 [16,18,14,17,9,9] f.val).take 6
def row60 (f g : Fin 2) : List Nat :=
  (step 59 (row59 f) g.val).take 6
def row61 (f g h : Fin 2) : List Nat :=
  (step 60 (row60 f g) h.val).take 5

/-- Only the three new actual cut6 bits are evaluated. The same original61
fourth entry14 selects the original58/59 cut6 values and correlated rows. -/
theorem future_certificate : ∀ f g h : Fin 2,
    (row61 f g h).getD 3 0=14 →
    f.val=0 ∧ g.val=1 ∧
      row59 f=[15,16,14,13,7,9] ∧
      row60 f g=[11,14,10,7,16,9] ∧
      row61 f g h=[7,6,8,14,6+h.val] := by
  decide +kernel

#print axioms source_eight
#print axioms row58_literal
#print axioms future_certificate
end W20ScalarT240.Terminal56SixSixteenSixteenEightFuture
