import P196.OriginalMotifNineProductiveContraction

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifNineRightCore

example : ∀ {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hbridge : e.bridge = [])
    (hcore : a.right.head? ≠ some 9) (hgain : 0 < e.rightAdded),
    5 * (centralDefect b).natAbs * 10 ^ a.right.length <
      (centralDefect a).natAbs * 10 ^ b.right.length :=
  @P196.OriginalMotifNineProductiveContraction.nine_productive_core_contracts

example : ∀
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (gOriginal : Nat → Nat)
    (hgOriginal : ∀ j (hj : j < p), gOriginal j = (e j hj).added)
    (hpositive : 0 < budgetSum gOriginal p),
    ∃ j, ∃ hj : j < p,
      (e j hj).added + rightNineCount (f (j + 1)) = rightNineCount (f j) ∧
      (centralDefect (rightNineCore (f j))).natAbs *
          10 ^ (rightNineCore (f (j + 1))).right.length <
        (centralDefect (rightNineCore (f (j + 1)))).natAbs *
          10 ^ (rightNineCore (f j)).right.length :=
  @P196.OriginalMotifNineProductiveContraction.returned_nine_core_has_nonproductive_amplification

example : ∀ {n : Nat}
    (C : MotifDynamics n) (i : Fin n) (p : Nat) (hp : 0 < p)
    (hphase : (certificateState C i 2 p).1 = i)
    (hInput : (C.frame i).motif = [9]),
    ∃ j, ∃ hj : j < p,
      (C.edge (certificateState C i 2 j).1).added +
          rightNineCount (C.frame (certificateState C i 2 (j + 1)).1) =
        rightNineCount (C.frame (certificateState C i 2 j).1) ∧
      (centralDefect (rightNineCore
          (C.frame (certificateState C i 2 j).1))).natAbs *
          10 ^ (rightNineCore
            (C.frame (certificateState C i 2 (j + 1)).1)).right.length <
        (centralDefect (rightNineCore
          (C.frame (certificateState C i 2 (j + 1)).1))).natAbs *
          10 ^ (rightNineCore
            (C.frame (certificateState C i 2 j).1)).right.length :=
  @P196.OriginalMotifNineProductiveContraction.nine_phase_return_has_nonproductive_amplification

#print axioms P196.OriginalMotifNineProductiveContraction.nine_productive_core_contracts
#print axioms P196.OriginalMotifNineProductiveContraction.returned_nine_core_has_nonproductive_amplification
#print axioms P196.OriginalMotifNineProductiveContraction.nine_phase_return_has_nonproductive_amplification
