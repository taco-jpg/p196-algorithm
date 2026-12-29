import P196.Direct196Nongrowth.KFourUnitFourPositiveInterior

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
set_option autoImplicit false
set_option Elab.async false

example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    columnSum e L 1 = 1 →
      IncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U := by
  exact @Direct196Nongrowth.KFourUnitFourPositiveInterior.same_supplied_positive_interior t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourPositiveInterior.same_supplied_positive_interior



open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
set_option autoImplicit false
set_option Elab.async false

example (U V R M : Nat) (b x z y : Nat → Nat) :
    RetainedIncomingPorts U V R M b x z y ↔
    (((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) := Iff.rfl

example (Y Z : Nat → Nat) (V : Nat) :
    InitialIncomingPorts Y Z V ↔
    ((Y 2 = 9 ∧ Z 2 = 4 ∧ carry Y 3 = 0 ∧ backCarry Y V 3 = 1 ∧
    carry Z 3 = 0 ∧ backCarry Z V 3 = 0) ∨
  (Y 2 = 9 ∧ Z 2 = 9 ∧ carry Y 3 = 0 ∧ backCarry Y V 3 = 1 ∧
    carry Z 3 = 1 ∧ backCarry Z V 3 = 0) ∨
  (Y 2 = 14 ∧ Z 2 = 6 ∧ carry Y 3 = 1 ∧ backCarry Y V 3 = 1 ∧
    carry Z 3 = 0 ∧ backCarry Z V 3 = 1)) := Iff.rfl

example (A B G E Y Z : Nat → Nat) (V U : Nat) :
    IncomingInteriorRestriction A B G E Y Z V U ↔
    (InitialIncomingPorts Y Z V ∧
  (∀ i, i < V →
    A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
      20 * (carry Z (i + 1) + backCarry Z V i) =
      4 * Z i + carry Y i + backCarry Y V (i + 1) +
        2 * carry Z i + 2 * backCarry Z V (i + 1)) ∧
  ∃ j k, 3 ≤ j ∧ j < U ∧ 2 * j + 2 ≤ U ∧
    (∀ i, 2 ≤ i → i < j → B i = 9) ∧
    (∀ i, 2 ≤ i → i < j → E i = 0) ∧
    NineCut B G U j ∧ NineExit B G E U j ∧
    j + 1 ≤ k ∧ k < U + 1 ∧ 2 * k < U + 1 ∧ 10 ≤ E k ∧
    (∀ i, 3 ≤ i → i < j → A i = 9 ∧ IncomingNineCut A V i) ∧
    IncomingNineCut A V j ∧
    4 ≤ A j ∧ A j ≤ 8 ∧ carry A (j + 1) = 0 ∧ B j = A j + 10 ∧
    E j + 9 = 2 * A j + backCarry B U (j + 1) ∧
    E j = 2 * A j + backCarry B U (j + 1) - 9 ∧
    TripleLowCut E (U + 1) j ∧
    (∀ i, 2 ≤ i → i < j → row1 E (U + 1) i ≤ 1 ∧ row2 E (U + 1) i ≤ 3) ∧
    Direct196Nongrowth.TripleLowGuard
      (2 * A j + backCarry B U (j + 1) - 9)
      (carry E (U - j)) (carry (row1 E (U + 1)) (U - j))
      (carry (row2 E (U + 1)) (U - j))) := Iff.rfl

#print axioms Direct196Nongrowth.KFourUnitFourPositiveInterior.RetainedIncomingPorts
#print axioms Direct196Nongrowth.KFourUnitFourPositiveInterior.InitialIncomingPorts
#print axioms Direct196Nongrowth.KFourUnitFourPositiveInterior.IncomingInteriorRestriction
