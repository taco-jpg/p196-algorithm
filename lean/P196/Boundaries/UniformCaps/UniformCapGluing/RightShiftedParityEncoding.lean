import P196.Boundaries.UniformCaps.UniformCapGluing.RightShiftedNonNine
import P196.Boundaries.UniformCaps.UniformCapGluing.RightAlignedParityEncoding

/-! Nine checked bit cubes distinguish the parity of x+x/10 for bounded
non-nine coefficients. The high-frame equality is imported unchanged;
81 cube pairs select original target bits. No cover optimality is asserted.
The clause and carry-bound method reuses the earlier checked encoding. -/
namespace N76RightShiftedParityEncoding
open N76UniformCapGluing N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightZeroTripleCoherence N76RightShiftedNonNine
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def foldCube (x : Nat) (k : Fin 9) : Bool :=
  match k.val with
  | 0 => x.testBit 0 && x.testBit 4
  | 1 => x.testBit 0 && x.testBit 1 && x.testBit 3
  | 2 => x.testBit 0 && x.testBit 2 && x.testBit 3
  | 3 => Bool.not (x.testBit 0) && Bool.not (x.testBit 3) && Bool.not (x.testBit 4)
  | 4 => Bool.not (x.testBit 0) && Bool.not (x.testBit 1) &&
      Bool.not (x.testBit 2) && Bool.not (x.testBit 4)
  | 5 => Bool.not (x.testBit 0) && x.testBit 4
  | 6 => Bool.not (x.testBit 0) && x.testBit 1 && x.testBit 3
  | 7 => Bool.not (x.testBit 0) && x.testBit 2 && x.testBit 3
  | _ => x.testBit 0 && Bool.not (x.testBit 3) && Bool.not (x.testBit 4)

def foldClass (k : Fin 9) : Nat := if k.val<5 then 0 else 1

theorem foldCube_sound : ∀ x : Fin 19, ∀ k : Fin 9,
    foldCube x.val k=true → x.val≠9 ∧ (x.val+x.val/10)%2=foldClass k := by
  decide +kernel

theorem foldCube_cover : ∀ x : Fin 19,
    (foldCube x.val 0 || foldCube x.val 1 || foldCube x.val 2 ||
      foldCube x.val 3 || foldCube x.val 4 || foldCube x.val 5 ||
      foldCube x.val 6 || foldCube x.val 7 || foldCube x.val 8)=true ↔ x.val≠9 := by
  decide +kernel

def shiftedParityLiteral (x : Nat) (k l : Fin 9) : Bool :=
  if foldClass k=foldClass l then Bool.not (x.testBit 0) else x.testBit 0

theorem shiftedParityLiteral_exact : ∀ x : Fin 19, ∀ k l : Fin 9,
    shiftedParityLiteral x.val k l=true ↔ x.val%2=(foldClass k+foldClass l)%2 := by
  decide +kernel

private theorem shifted_parity (a q : Nat) :
    ((q+a/10)%10+(a+q/10)%10)%2=
      ((a+a/10)%2+(q+q/10)%2)%2 := by omega

def capShiftedParityClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k l : Fin 9) : Bool :=
  Bool.not (foldCube (coeff (R t) j) k) ||
  Bool.not (foldCube (coeff (R t) (j+1)) l) ||
  shiftedParityLiteral (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)) k l

private theorem clause_of_guards (a b out : Bool)
    (h : a=true → b=true → out=true) :
    (Bool.not a || Bool.not b || out)=true := by
  cases a <;> cases b <;> simp_all

theorem right228_high_pair_parity_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=true)
    (hw : ∀ p : Fin 228, j+2≤(R p).length) (k l : Fin 9) :
    capShiftedParityClause R t j k l=true := by
  unfold capShiftedParityClause
  apply clause_of_guards
  intro ha hq
  have hba := right228_coefficient_le18 R rotation h t j
  have hbq := right228_coefficient_le18 R rotation h t (j+1)
  have hl := foldCube_sound (⟨coeff (R t) j,by omega⟩ : Fin 19) k ha
  have hr := foldCube_sound (⟨coeff (R t) (j+1),by omega⟩ : Fin 19) l hq
  have he := right228_high_non_nine_pair R rotation h t j hH hw hl.1 hr.1
  have hp : coeff (R (nextPhase t)) (if Six.moving t then j else j+1)%2=
      (foldClass k+foldClass l)%2 := by
    rw [he,shifted_parity,hl.2,hr.2]
  have ht := right228_coefficient_le18 R rotation h (nextPhase t)
    (if Six.moving t then j else j+1)
  exact (shiftedParityLiteral_exact
    (⟨coeff (R (nextPhase t)) (if Six.moving t then j else j+1),by omega⟩ : Fin 19) k l).mpr hp

#print axioms foldCube_sound
#print axioms foldCube_cover
#print axioms shiftedParityLiteral_exact
#print axioms right228_high_pair_parity_clause
end N76RightShiftedParityEncoding
