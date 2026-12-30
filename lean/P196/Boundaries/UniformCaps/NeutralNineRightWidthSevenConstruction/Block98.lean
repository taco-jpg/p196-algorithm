import P196.Boundaries.UniformCaps.NeutralNineRightWidthSevenConstruction.BlockCheck

/-!
The second completed RIGHT7 leading-pair block, 9,8.
The saved physical run is 51799179832; its complete original result has
SHA256 f2219da1d11ba409e567841408cec2a7dcaab7665cf419be301b687c85b2e846.
This source asks the kernel to establish the literal finite result independently.
The domain, signed charge filter, both carry histories and full 228-edge return
are exactly those of the unchanged BlockCheck interface.
-/
namespace NeutralNineRightWidthSevenConstruction.Block98

open NeutralNineCap
open NeutralNineRightWidthSevenConstruction.BlockCheck

set_option autoImplicit false
set_option Elab.async false

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- Exactly the second 9,8 block. No other leading pair or carry schedule is
included in this finite equality. -/
theorem block98_rejects : blockRejects 9 8 = true := by
  decide

/-- The complete original two-offset check is false for every member of the
specified 9,8 family that passes its signed alternating-residue filter. -/
theorem block98_checkRoot_false
    (q e d u offset : Nat)
    (hq : q < 19) (he : e < 19)
    (hd : d ∈ ([1, 3, 5, 10, 12, 14] : List Nat))
    (hu : u ∈ ([1, 10] : List Nat))
    (hres : alternatingResidue 9 8 q e d u = 1)
    (hoffset : offset = 0 ∨ offset = 2) :
    checkRoot offset [9, 8, q, e, d, u, 4] = false :=
  rejected_block_checkRoot_false
    9 8 q e d u offset block98_rejects hq he hd hu hres hoffset

/-- No actual returning RIGHT cap under either prescribed carry stream can
have a root in this exact residue-filtered 9,8 family. All 228 original edges,
including the genuine closing edge, remain in ReturningNeutralRightCap. -/
theorem block98_no_returning
    (q e d u offset : Nat) (R : Nat → List Nat)
    (hq : q < 19) (he : e < 19)
    (hd : d ∈ ([1, 3, 5, 10, 12, 14] : List Nat))
    (hu : u ∈ ([1, 10] : List Nat))
    (hres : alternatingResidue 9 8 q e d u = 1)
    (hoffset : offset = 0 ∨ offset = 2)
    (hroot : R 0 = [9, 8, q, e, d, u, 4]) :
    ¬ ReturningNeutralRightCap (fixedCarry offset) R :=
  rejected_block_no_returning
    9 8 q e d u offset R block98_rejects hq he hd hu hres hoffset hroot

#print axioms block98_rejects
#print axioms block98_checkRoot_false
#print axioms block98_no_returning
end NeutralNineRightWidthSevenConstruction.Block98
