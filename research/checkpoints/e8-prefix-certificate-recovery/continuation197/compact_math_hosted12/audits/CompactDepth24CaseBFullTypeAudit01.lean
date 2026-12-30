import CompactDepth24CaseB
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactDonorGeometry
set_option autoImplicit false
set_option Elab.async false

example {C : List Nat}
    (hB : Bounded C) (hC : C.length=48)
    (hflag : (compactRun 0 C 80).2=true)
    (hhead : (compactRun 0 C 45).1.head?=some 9) (q : Nat) :
    let P := wordIter 45 (template 0 (q+1) (replaceCore 0 periodicDonor C))
    let R := wordIter 5 (template 0 (q+1) periodicDonor)
    let a := 71+20*q
    R=template (phaseIter 0 5) q (run periodicDonor 5) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=9 ∧ R.getD a 0=4 ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=24 :=
  Rec0Rotation.CompactDepth24CaseB.time45_head_nine_depth24 hB hC hflag hhead q

#print axioms Rec0Rotation.CompactDepth24CaseB.time45_head_nine_depth24
