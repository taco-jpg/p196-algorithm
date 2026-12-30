import CompactDepth24

namespace Rec0Rotation.CompactDepth24CaseB
open Agent120.Neutral LatticeBand P8UniversalPump
open Rec0Rotation.CompactDonorGeometry
open Rec0Rotation.CompactDepth24
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem phase_five_cut_thirty_two :
    (rp (tile (phaseIter 0 5)) 4).getD 32 0=4 := by
  decide +kernel

/-- The complementary original n48 time45 case. No additional clock, reference,
periodicity, symmetry, or future-row hypothesis is introduced. -/
theorem time45_head_nine_depth24 {C : List Nat}
    (hB : Bounded C) (hC : C.length=48)
    (hflag : (compactRun 0 C 80).2=true)
    (hhead : (compactRun 0 C 45).1.head?=some 9) (q : Nat) :
    let P := wordIter 45 (template 0 (q+1) (replaceCore 0 periodicDonor C))
    let R := wordIter 5 (template 0 (q+1) periodicDonor)
    let a := 71+20*q
    R=template (phaseIter 0 5) q (run periodicDonor 5) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=9 ∧ R.getD a 0=4 ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=24 := by
  have hg := indexed_head_mismatch_depth24 hB hC hflag
    5 5 q 9 4 (by omega) (by omega) (by omega) hhead
    phase_five_cut_thirty_two (by omega)
  dsimp only at hg ⊢
  have hp : place (5+1) 5=32 := by rfl
  simp only [hp] at hg
  have ha : (phasePrefix 5 q 32).length=71+20*q := by
    have hx := hg.1
    omega
  simpa only [ha] using hg.2

#print axioms time45_head_nine_depth24
end Rec0Rotation.CompactDepth24CaseB
