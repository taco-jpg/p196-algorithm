import CompactDepth24
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactDonorGeometry
set_option autoImplicit false
set_option Elab.async false

example {C : List Nat}
    (hB : Bounded C) (hC : C.length=48)
    (hflag : (compactRun 0 C 80).2=true)
    (k i q x y : Nat) (hk : k<10) (hi : i≤8)
    (hphase : (8*k+i)%4=1 ∨ (8*k+i)%4=2)
    (hhead : (compactRun 0 C (8*k+i)).1.head?=some x)
    (hdonor : (rp (tile (phaseIter 0 i)) 4).getD (place (k+1) i) 0=y)
    (hxy : x≠y) :
    let p := place (k+1) i
    let P := wordIter (8*k+i) (template 0 (q+1) (replaceCore 0 periodicDonor C))
    let R := wordIter i (template 0 (q+1) periodicDonor)
    let a := (phasePrefix i q p).length
    a=39+20*q+p ∧
      R=template (phaseIter 0 i) q (run periodicDonor i) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=x ∧ R.getD a 0=y ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=24 :=
  Rec0Rotation.CompactDepth24.indexed_head_mismatch_depth24 hB hC hflag k i q x y hk hi hphase hhead hdonor hxy

#print axioms Rec0Rotation.CompactDepth24.indexed_head_mismatch_depth24

example {C : List Nat}
    (hB : Bounded C) (hC : C.length=48)
    (hflag : (compactRun 0 C 80).2=true)
    (hhead : (compactRun 0 C 25).1.head?=some 6) (q : Nat) :
    let P := wordIter 25 (template 0 (q+1) (replaceCore 0 periodicDonor C))
    let R := wordIter 1 (template 0 (q+1) periodicDonor)
    let a := 66+20*q
    R=template (phaseIter 0 1) q (run periodicDonor 1) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=6 ∧ R.getD a 0=8 ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=24 :=
  Rec0Rotation.CompactDepth24.time25_head_six_depth24 hB hC hflag hhead q

#print axioms Rec0Rotation.CompactDepth24.time25_head_six_depth24
