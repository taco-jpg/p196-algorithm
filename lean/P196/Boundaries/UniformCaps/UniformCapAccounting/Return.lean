import P196.Boundaries.UniformCaps.UniformCapAccounting.Root

namespace N76UniformCapAccounting

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ReturningRightCap (r : Nat) (Q : Nat → List Nat) : Prop :=
  ∀ t, t<228 → rightCapStep t r (Q (t%228)) (Q ((t+1)%228))

def ConstantCapWidth (Q : Nat → List Nat) : Prop :=
  ∀ t, t<228 → (Q t).length=(Q 0).length

private theorem reset226 : ∀ r : Fin 6,
    uniformCarry 226 r ≤ 1 ∧
    ∀ b : Fin 2, (uniformValue 226 r+b)/10=uniformCarry 226 r := by decide

private theorem reset227 : ∀ r : Fin 6,
    uniformCarry 227 r ≤ 1 ∧
    ∀ b : Fin 2, (uniformValue 227 r+b)/10=uniformCarry 227 r := by decide

/-- The genuine last two cap edges determine the phase-zero charge. -/
theorem returned_root_expression (r : Fin 6) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningRightCap r Q) :
    alternatingSum (Q 0) % 11 =
      ((uniformValue 228 r:Int)-2*(uniformDigit 226 r:Int)-
        2*(uniformCarry 227 r:Int)-2*paritySign (Q 0).length) % 11 := by
  have h226 := h 226 (by decide)
  have h227 := h 227 (by decide)
  change Accept (rightFrame (tableFrame 74) (uniformCarry 226 r)
    (uniformDigit 226 r) (uniformValue 227 r))
    ([uniformValue 226 r,uniformValue 226 r]++Q 226)
    ([uniformValue 227 r,uniformValue 227 r]++Q 227) at h226
  change Accept (rightFrame (tableFrame 75) (uniformCarry 227 r)
    (uniformDigit 227 r) (uniformValue 228 r))
    ([uniformValue 227 r,uniformValue 227 r]++Q 227)
    ([uniformValue 228 r,uniformValue 228 r]++Q 0) at h227
  have hA := right74_charge (uniformValue 226 r) (uniformCarry 226 r)
    (uniformDigit 226 r) (uniformValue 227 r) (Q 226) (Q 227)
    (reset226 r).1 (fun b hb => (reset226 r).2 ⟨b,by omega⟩)
    ((hW 226 (by decide)).trans (hW 227 (by decide)).symm) h226
  have hB := right75_charge (uniformValue 227 r) (uniformCarry 227 r)
    (uniformDigit 227 r) (uniformValue 228 r) (Q 227) (Q 0)
    (reset227 r).1 (fun b hb => (reset227 r).2 ⟨b,by omega⟩) h227
  rw [hW 226 (by decide)] at hA
  rw [hW 227 (by decide)] at hB
  omega

def rightRootResidue (width r : Nat) : Int :=
  (if width%2=0 then [10,0,2,6,5,3] else [3,4,6,10,9,7]).getD r 0

private theorem residue_table : ∀ r : Fin 6, ∀ p : Fin 2,
    ((uniformValue 228 r:Int)-2*(uniformDigit 226 r:Int)-
      2*(uniformCarry 227 r:Int)-2*(if p.val=0 then 1 else -1)) % 11 =
      rightRootResidue p r := by decide

/-- Width-parity-sensitive exact pruning for an actual returned right cap.
The true 227-to-zero edge is used; no whole-word First228 premise is assumed. -/
theorem returning_right_root_charge (r : Fin 6) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningRightCap r Q) :
    alternatingSum (Q 0) % 11 = rightRootResidue (Q 0).length r := by
  have hr := returned_root_expression r Q hW h
  rw [paritySign_mod] at hr
  have ht := residue_table r ⟨(Q 0).length%2,Nat.mod_lt _ (by decide)⟩
  simp only [Fin.val_mk,rightRootResidue,Nat.mod_mod] at ht
  exact hr.trans ht

theorem odd_root_residues : ∀ r : Fin 6,
    rightRootResidue 13 r = ([3,4,6,10,9,7] : List Int).getD r 0 := by decide

#print axioms returned_root_expression
#print axioms returning_right_root_charge
#print axioms odd_root_residues
end N76UniformCapAccounting
