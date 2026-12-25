import P196.Boundaries.UniformCaps.NeutralNineRightFiniteSearch.Converse

/-! A positive-certificate interface for the prescribed construction streams.
External search output is not proof: a concrete successful root must discharge
checkRoot under the unchanged Lean kernel. -/
namespace NeutralNineRightWidthSevenConstruction

open NeutralNineRightFiniteSearch.Converse
open NeutralNineCap

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Offsets 0 and 2 are selected construction subsets, not universal carry laws. -/
def fixedCarry (offset t : Nat) : Nat :=
  ([1,0,0,1] : List Nat).getD ((t+offset)%4) 0

/-- The seven-cell root, all physical edges, identical final root and every
prescribed inlet are included in this finite check. -/
def checkRoot (offset : Nat) (A : List Nat) : Bool :=
  @decide (A.length=7 ∧ RootCertificate (fixedCarry offset) A)
    (by unfold RootCertificate; infer_instance)

private theorem checked (offset : Nat) (A : List Nat)
    (h : checkRoot offset A=true) :
    A.length=7 ∧ RootCertificate (fixedCarry offset) A := by
  simpa only [checkRoot,decide_eq_true_eq] using h

theorem checked_root_width (offset : Nat) (A : List Nat)
    (h : checkRoot offset A=true) : A.length=7 :=
  (checked offset A h).1

theorem checked_root_is_returning (offset : Nat) (A : List Nat)
    (h : checkRoot offset A=true) :
    ReturningNeutralRightCap (fixedCarry offset) (rows A) :=
  returning_of_certificate (fixedCarry offset) A (checked offset A h).2

/-- The exact same actual LEFT carry is required at all 228 edges. -/
theorem first228_of_checked_root (offset : Nat) (A : List Nat)
    (P : Nat → List Nat)
    (hL : NeutralNineLeftCharge.LeftCaps228 P)
    (hcarry : ∀ t, t<228 →
      NeutralNineLeftCharge.leftCarry (P t) t=fixedCarry offset t)
    (h : checkRoot offset A=true) :
    N228Construction.First228
      (NeutralNineCompatiblePair.joined P (rows A)) := by
  obtain ⟨_,hf,hclose,hports⟩ := checked offset A h
  apply first228_of_compatible_certificate P A hL
  refine ⟨hf,hclose,?_⟩
  intro t
  exact (hports t).trans (hcarry t.val t.isLt).symm

#print axioms checked_root_width
#print axioms checked_root_is_returning
#print axioms first228_of_checked_root
end NeutralNineRightWidthSevenConstruction
