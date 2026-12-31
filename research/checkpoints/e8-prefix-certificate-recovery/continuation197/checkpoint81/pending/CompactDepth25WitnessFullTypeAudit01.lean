import CompactDepth25Witness
open Agent120.Neutral LatticeBand P8UniversalPump
open Rec0Rotation Rec0Rotation.CompactDonorGeometry
open Rec0Rotation.CompactDepth25Witness
set_option autoImplicit false

example {C : List Nat}
    (hB : Bounded C) (hC : C.length=50)
    (hflag : (compactRun 0 C 80).2=true)
    (hhead : (compactRun 0 C 25).1.head?=some 6) (q : Nat) :
    let P := wordIter 25 (template 0 (q+1) (replaceCore 0 periodicDonor C))
    let R := wordIter 1 (template 0 (q+1) periodicDonor)
    let a := 66+20*q
    R=template (phaseIter 0 1) q (run periodicDonor 1) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=6 ∧ R.getD a 0=8 ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=25 := time25_head_six_depth25 hB hC hflag hhead q

#print axioms time25_head_six_depth25

example
    (C : List Nat) (hB : Bounded C) (hS : C.reverse=C)
    (hC : C.length=50) (j q : Nat)
    (hflag : (compactRun 0 C (80*j+80)).2=true)
    (hhead : (compactRun 0 C (80*j+25)).1.head?=some 6) :
    let E := (compactRun 0 C (80*j)).1
    let P := wordIter 25 (template 0 (q+1) (replaceCore 0 periodicDonor E))
    let R := wordIter 1 (template 0 (q+1) periodicDonor)
    let a := 66+20*q
    E.length=50 ∧
      R=template (phaseIter 0 1) q (run periodicDonor 1) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=6 ∧ R.getD a 0=8 ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=25 := eighty_epoch_time25_head_six_depth25 C hB hS hC j q hflag hhead

#print axioms eighty_epoch_time25_head_six_depth25

