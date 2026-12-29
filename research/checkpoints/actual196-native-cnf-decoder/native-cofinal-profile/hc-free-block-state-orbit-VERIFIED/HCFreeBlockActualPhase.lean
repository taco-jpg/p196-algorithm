import HCFreeBlockOrbitControl
import OriginalLinkMod9Coset
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Original decimal digit-sum residue, exactly in folded coordinates. -/
def gcActualResidue (t : Nat) : Nat :=
  ((actualWord t).pairs.sum+foldedCenterHalf (actualWord t).center)%9

def gcResiduePhase (t : Nat) : Nat :=
  if t%6=0 then 7 else if t%6=1 then 5 else if t%6=2 then 1 else
    if t%6=3 then 2 else if t%6=4 then 4 else 8

theorem gcResiduePhase_next (t : Nat) :
    gcResiduePhase (t+1)=(2*gcResiduePhase t)%9 := by
  have hmod : (t+1)%6=(t%6+1)%6 := by rw [Nat.mod_add_mod]
  have hlt := Nat.mod_lt t (by decide : 0<6)
  have hc : t%6=0 ∨ t%6=1 ∨ t%6=2 ∨ t%6=3 ∨ t%6=4 ∨ t%6=5 := by omega
  rcases hc with h|h|h|h|h|h <;> simp [gcResiduePhase,hmod,h] <;> decide

theorem gcActualResidue_next (t : Nat) :
    gcActualResidue (t+1)=(2*gcActualResidue t)%9 := by
  have hh := original_link_mod9_center (actual_link t)
  unfold gcActualResidue
  omega

/-- Complete parameter-uniform six-phase original residue theorem. -/
theorem gcActualResidue_exact (t : Nat) : gcActualResidue t=gcResiduePhase t := by
  induction t with
  | zero => decide +kernel
  | succ t ih => rw [gcActualResidue_next,ih,gcResiduePhase_next]

theorem gcActualResidue_seven_iff (t : Nat) :
    gcActualResidue t=7 ↔ t%6=0 := by
  rw [gcActualResidue_exact]
  unfold gcResiduePhase
  have hlt := Nat.mod_lt t (by decide : 0<6)
  have hc : t%6=0 ∨ t%6=1 ∨ t%6=2 ∨ t%6=3 ∨ t%6=4 ∨ t%6=5 := by omega
  rcases hc with h|h|h|h|h|h <;> simp [h]

/-- Exact congruence restriction on actual prefix-state alias to the
    specified auxiliary nine-state block orbit. Both relevant literal
    suffix classes contribute residue3 including half center.
    It is NOT an arbitrary DFA state alias criterion. -/
theorem gcActual_modControl_suffix14_iff (t : Nat) (xs : List Nat)
    (he : actualWord t=⟨xs++[14],some 14⟩) :
    gcBlockOrbit gcModControl (gcModControl.run gcModControl.start xs) ↔ t%6=0 := by
  rw [gcModControl_orbit,←gcActualResidue_seven_iff]
  have hg := gcModControl_run_val xs
  have hr : gcActualResidue t=(xs.sum+21)%9 := by
    unfold gcActualResidue
    rw [he]
    change ((xs++[14]).sum+foldedCenterHalf (some 14))%9=(xs.sum+21)%9
    rw [show foldedCenterHalf (some 14)=7 by decide +kernel,pair_sum_append]
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [hr]
  constructor
  · intro h
    rw [h] at hg
    change 4=xs.sum%9 at hg
    omega
  · intro h
    apply Fin.ext
    change (gcModControl.run gcModControl.start xs).val=4
    omega

theorem gcActual_modControl_suffix1414_iff (t : Nat) (xs : List Nat)
    (he : actualWord t=⟨xs++[14,14],some 4⟩) :
    gcBlockOrbit gcModControl (gcModControl.run gcModControl.start xs) ↔ t%6=0 := by
  rw [gcModControl_orbit,←gcActualResidue_seven_iff]
  have hg := gcModControl_run_val xs
  have hr : gcActualResidue t=(xs.sum+30)%9 := by
    unfold gcActualResidue
    rw [he]
    change ((xs++[14,14]).sum+foldedCenterHalf (some 4))%9=(xs.sum+30)%9
    rw [show foldedCenterHalf (some 4)=2 by decide +kernel,pair_sum_append]
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [hr]
  constructor
  · intro h
    rw [h] at hg
    change 4=xs.sum%9 at hg
    omega
  · intro h
    apply Fin.ext
    change (gcModControl.run gcModControl.start xs).val=4
    omega

#print axioms gcActualResidue
#print axioms gcResiduePhase
#print axioms gcResiduePhase_next
#print axioms gcActualResidue_next
#print axioms gcActualResidue_exact
#print axioms gcActualResidue_seven_iff
#print axioms gcActual_modControl_suffix14_iff
#print axioms gcActual_modControl_suffix1414_iff
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
