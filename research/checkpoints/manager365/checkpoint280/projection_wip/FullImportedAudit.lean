import P196.Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

set_option autoImplicit false
set_option Elab.async false

example (H P : Nat) (h p g : Nat → Nat) (growing : Bool) :
    SameGuardContext H P h p g growing ↔
    (3 ≤ H ∧ Admissible H h ∧ Admissible P p ∧ Admissible P g ∧
      P = H + (if growing then 1 else 0) ∧
      carry h H = (if growing then 1 else 0) ∧
      h 0 = (if growing then 15 else 3) ∧
      (growing = false → carry h (H - 1) = 0) ∧
      (∀ i, i < P → nextColumns h H i = p i) ∧
      carry p P = 0 ∧ p 0 = 6 ∧ carry p (P - 1) = 1 ∧
      (∀ i, i < P → nextColumns p P i = g i) ∧
      carry g P = 1 ∧ g 0 = 13 ∧
      carry (nextColumns g P) (P + 1) = 0 ∧
      carry (nextColumns (nextColumns g P) (P + 1)) (P + 1) = 0 ∧
      Direct196History100.SourceGuard g P) := Iff.rfl

example (growing : Bool) (x y u v w z : Nat) :
    PrefixRelation growing x y u v w z ↔
    (x ≤ 18 ∧ y ≤ 18 ∧ u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ z ≤ 1 ∧
      let a := [(if growing then 15 else 3), x, y]
      let p := forwardPrefix a u
      let g := forwardPrefix p v
      let r := forwardPrefix g w
      (highDigits a u).1 = (if growing then 1 else 0) ∧
      (growing = false → (x + (y + u) / 10) / 10 = 0) ∧
      p.getD 0 0 = 6 ∧ (highDigits p v).1 = 0 ∧
      (p.getD 1 0 + (p.getD 2 0 + v) / 10) / 10 = 1 ∧
      g.getD 0 0 = 13 ∧ (highDigits g w).1 = 1 ∧
      (highDigits r z).1 = 0 ∧
      Direct196Nongrowth.LowGuard (r.getD 0 0) 0
        ((r.getD 1 0 + (r.getD 2 0 + z) / 10) / 10) ∧
      Direct196Nongrowth.LowGuard (r.getD 1 0) (r.getD 0 0 / 10)
        ((r.getD 2 0 + z) / 10) ∧
      Direct196Nongrowth.LowGuard (r.getD 2 0)
        ((r.getD 1 0 + r.getD 0 0 / 10) / 10) z) := Iff.rfl

example (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (u v w z : Nat) :
    SameGuardProjection H P h p g growing u v w z ↔
    (SameGuardContext H P h p g growing ∧
      u = carry h (H - 3) ∧ v = carry p (P - 3) ∧
      w = carry g (P - 3) ∧ z = carry (nextColumns g P) (P - 2) ∧
      PrefixRelation growing (h 1) (h 2) u v w z) := Iff.rfl

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hctx : SameGuardContext H P h p g growing) :
    SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) :=
  Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.same_guard_projection H P h p g growing hctx

example
    (a b c H P : Nat) (d e f : Nat → Nat)
    (hd : Canonical a d H) (he : Canonical b e P) (hf : Canonical c f P)
    (hHP : SameIncomingDigits d e H P)
    (hPG : SameIncomingDigits e f P P)
    (hH3 : 3 ≤ H)
    (hmodes :
      (H = P ∧ carry (columnSum d H) H = 0 ∧
        columnSum d H 0 = 3 ∧ carry (columnSum d H) (H - 1) = 0 ∧
        e 0 = 3 ∧ e (P - 1) = 3) ∨
      (P = H + 1 ∧ carry (columnSum d H) H = 1 ∧
        columnSum d H 0 = 15 ∧ e 0 = 5 ∧ e (P - 1) = 1))
    (hpout : carry (columnSum e P) P = 0)
    (hp0 : columnSum e P 0 = 6)
    (hpback : carry (columnSum e P) (P - 1) = 1)
    (hgout : carry (columnSum f P) P = 1)
    (hg0 : columnSum f P 0 = 13)
    (hrout : carry (nextColumns (columnSum f P) P) (P + 1) = 0)
    (hsout : carry (nextColumns (nextColumns (columnSum f P) P) (P + 1))
      (P + 1) = 0)
    (hguard : Direct196History100.SourceGuard (columnSum f P) P) :
    SameIncomingDigits d e H P ∧ SameIncomingDigits e f P P ∧
      ∃ growing : Bool,
        SameGuardProjection H P (columnSum d H) (columnSum e P) (columnSum f P)
          growing (carry (columnSum d H) (H - 3))
          (carry (columnSum e P) (P - 3)) (carry (columnSum f P) (P - 3))
          (carry (nextColumns (columnSum f P) P) (P - 2)) :=
  Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.incoming_digits_projection a b c H P d e f hd he hf hHP hPG hH3 hmodes hpout hp0 hpback hgout hg0 hrout hsout hguard

example (growing : Bool) (x : Nat) :
    survivingRows growing x =
    (match growing, x with
      | false, 4 => [
          [9, 1, 1, 0, 1], [9, 1, 1, 1, 0], [9, 1, 1, 1, 1]]
      | false, 5 => [
          [2, 0, 0, 0, 1], [2, 0, 0, 1, 0], [2, 0, 0, 1, 1], [2, 0, 1, 0, 0],
          [2, 0, 1, 0, 1], [2, 0, 1, 1, 0], [2, 0, 1, 1, 1], [2, 1, 0, 0, 0],
          [2, 1, 0, 0, 1], [2, 1, 0, 1, 0], [2, 1, 0, 1, 1], [2, 1, 1, 0, 0],
          [2, 1, 1, 0, 1], [2, 1, 1, 1, 0], [2, 1, 1, 1, 1], [3, 0, 0, 0, 0],
          [3, 0, 0, 0, 1], [3, 0, 0, 1, 0], [3, 0, 0, 1, 1], [4, 0, 1, 0, 1],
          [4, 0, 1, 1, 1], [4, 1, 0, 0, 1], [4, 1, 0, 1, 0], [4, 1, 0, 1, 1]]
      | false, 6 => [
          [5, 1, 1, 0, 1], [5, 1, 1, 1, 1], [6, 0, 0, 0, 0], [6, 0, 0, 0, 1],
          [6, 0, 0, 1, 0], [6, 0, 0, 1, 1], [6, 0, 1, 0, 0], [6, 0, 1, 0, 1],
          [6, 0, 1, 1, 0], [6, 0, 1, 1, 1], [6, 1, 0, 0, 0], [6, 1, 0, 0, 1],
          [6, 1, 0, 1, 0], [6, 1, 0, 1, 1], [6, 1, 1, 0, 0], [6, 1, 1, 0, 1],
          [6, 1, 1, 1, 0], [6, 1, 1, 1, 1], [7, 0, 0, 0, 0], [7, 0, 0, 0, 1],
          [8, 0, 0, 0, 1], [8, 0, 0, 1, 1], [8, 0, 1, 0, 0], [8, 0, 1, 0, 1],
          [8, 0, 1, 1, 0], [8, 0, 1, 1, 1], [8, 1, 0, 0, 0], [8, 1, 0, 0, 1],
          [8, 1, 0, 1, 0], [8, 1, 0, 1, 1], [8, 1, 1, 0, 0], [8, 1, 1, 0, 1],
          [8, 1, 1, 1, 0], [8, 1, 1, 1, 1], [9, 0, 0, 0, 0], [9, 0, 0, 0, 1],
          [9, 0, 0, 1, 0], [9, 0, 0, 1, 1], [9, 0, 1, 0, 0], [9, 0, 1, 0, 1],
          [9, 0, 1, 1, 0], [9, 0, 1, 1, 1], [10, 1, 0, 0, 0], [10, 1, 0, 0, 1],
          [10, 1, 0, 1, 0], [10, 1, 0, 1, 1], [10, 1, 1, 0, 0], [10, 1, 1, 0, 1],
          [10, 1, 1, 1, 0], [10, 1, 1, 1, 1], [11, 0, 0, 0, 0], [11, 0, 0, 0, 1],
          [11, 0, 0, 1, 0], [11, 0, 0, 1, 1], [11, 0, 1, 0, 0], [11, 0, 1, 0, 1],
          [11, 0, 1, 1, 0], [11, 0, 1, 1, 1], [11, 1, 0, 0, 0], [11, 1, 0, 0, 1],
          [11, 1, 0, 1, 0], [11, 1, 0, 1, 1], [11, 1, 1, 0, 0], [11, 1, 1, 1, 0],
          [12, 1, 1, 0, 0], [12, 1, 1, 0, 1], [12, 1, 1, 1, 0], [12, 1, 1, 1, 1],
          [13, 0, 0, 0, 0], [13, 0, 0, 0, 1], [13, 0, 0, 1, 0], [13, 0, 0, 1, 1],
          [13, 0, 1, 0, 0], [13, 0, 1, 0, 1], [13, 0, 1, 1, 0], [13, 0, 1, 1, 1],
          [13, 1, 0, 0, 0], [13, 1, 0, 0, 1], [13, 1, 0, 1, 0], [13, 1, 0, 1, 1],
          [13, 1, 1, 0, 0], [13, 1, 1, 0, 1], [13, 1, 1, 1, 0], [13, 1, 1, 1, 1]]
      | false, 7 => [
          [3, 0, 0, 0, 0], [3, 0, 0, 0, 1], [3, 0, 0, 1, 0], [3, 0, 0, 1, 1],
          [3, 0, 1, 0, 0], [3, 0, 1, 0, 1], [3, 0, 1, 1, 0], [3, 0, 1, 1, 1],
          [3, 1, 0, 0, 0], [3, 1, 0, 1, 0], [4, 1, 1, 0, 0], [4, 1, 1, 0, 1],
          [4, 1, 1, 1, 0], [4, 1, 1, 1, 1], [5, 0, 0, 0, 0], [5, 0, 0, 0, 1],
          [5, 0, 0, 1, 0], [5, 0, 0, 1, 1], [5, 0, 1, 0, 0], [5, 0, 1, 0, 1],
          [5, 0, 1, 1, 0], [5, 0, 1, 1, 1], [5, 1, 0, 0, 0], [5, 1, 0, 0, 1],
          [5, 1, 0, 1, 0], [5, 1, 0, 1, 1], [5, 1, 1, 0, 0], [5, 1, 1, 0, 1],
          [5, 1, 1, 1, 0], [5, 1, 1, 1, 1], [7, 0, 0, 0, 1], [7, 0, 0, 1, 0],
          [7, 0, 0, 1, 1], [7, 0, 1, 0, 0], [7, 0, 1, 0, 1], [7, 0, 1, 1, 0],
          [7, 0, 1, 1, 1], [7, 1, 0, 0, 0], [7, 1, 0, 0, 1], [7, 1, 0, 1, 0],
          [7, 1, 0, 1, 1], [7, 1, 1, 0, 0], [7, 1, 1, 0, 1], [7, 1, 1, 1, 0],
          [7, 1, 1, 1, 1], [8, 0, 0, 0, 0], [8, 0, 0, 0, 1], [8, 0, 0, 1, 0],
          [8, 0, 0, 1, 1], [9, 0, 1, 0, 1], [9, 0, 1, 1, 1]]
      | false, 8 => [
          [10, 1, 1, 0, 1], [10, 1, 1, 1, 1], [11, 0, 0, 0, 0], [11, 0, 0, 0, 1],
          [11, 0, 0, 1, 0], [11, 0, 0, 1, 1], [11, 0, 1, 0, 0], [11, 0, 1, 0, 1],
          [11, 0, 1, 1, 0], [11, 0, 1, 1, 1], [11, 1, 0, 0, 0], [11, 1, 0, 0, 1],
          [11, 1, 0, 1, 0], [11, 1, 0, 1, 1], [11, 1, 1, 0, 0], [11, 1, 1, 0, 1],
          [11, 1, 1, 1, 0], [11, 1, 1, 1, 1], [13, 0, 0, 0, 1], [13, 0, 0, 1, 1],
          [13, 0, 1, 0, 0], [13, 0, 1, 0, 1], [13, 0, 1, 1, 0], [13, 0, 1, 1, 1],
          [13, 1, 0, 0, 0], [13, 1, 0, 0, 1], [13, 1, 0, 1, 0], [13, 1, 0, 1, 1],
          [13, 1, 1, 0, 0], [13, 1, 1, 0, 1], [13, 1, 1, 1, 0], [13, 1, 1, 1, 1],
          [14, 0, 0, 0, 0], [14, 0, 0, 0, 1], [14, 0, 0, 1, 0], [14, 0, 0, 1, 1],
          [14, 0, 1, 0, 0], [14, 0, 1, 0, 1], [14, 0, 1, 1, 0], [14, 0, 1, 1, 1],
          [15, 1, 0, 0, 0], [15, 1, 0, 0, 1], [15, 1, 0, 1, 0], [15, 1, 0, 1, 1],
          [15, 1, 1, 0, 0], [15, 1, 1, 0, 1], [15, 1, 1, 1, 0], [15, 1, 1, 1, 1]]
      | false, 9 => [
          [0, 0, 1, 0, 0], [0, 0, 1, 0, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 1],
          [0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [0, 1, 0, 1, 0], [0, 1, 0, 1, 1],
          [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 1],
          [1, 0, 0, 0, 0], [1, 0, 0, 0, 1], [1, 0, 0, 1, 0], [1, 0, 0, 1, 1],
          [1, 0, 1, 0, 0], [1, 0, 1, 0, 1], [1, 0, 1, 1, 0], [1, 0, 1, 1, 1],
          [1, 1, 0, 0, 0], [1, 1, 0, 1, 0], [2, 1, 0, 0, 0], [2, 1, 0, 0, 1],
          [2, 1, 0, 1, 0], [2, 1, 0, 1, 1], [2, 1, 1, 0, 0], [2, 1, 1, 0, 1],
          [2, 1, 1, 1, 0], [2, 1, 1, 1, 1], [3, 0, 0, 0, 0], [3, 0, 0, 0, 1],
          [3, 0, 0, 1, 0], [3, 0, 0, 1, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 1],
          [3, 0, 1, 1, 0], [3, 0, 1, 1, 1], [3, 1, 0, 0, 0], [3, 1, 0, 0, 1],
          [3, 1, 0, 1, 0], [3, 1, 0, 1, 1], [3, 1, 1, 0, 0], [3, 1, 1, 1, 0],
          [5, 0, 0, 0, 0], [5, 0, 0, 0, 1], [5, 0, 0, 1, 0], [5, 0, 0, 1, 1],
          [5, 0, 1, 0, 0], [5, 0, 1, 0, 1], [5, 0, 1, 1, 0], [5, 0, 1, 1, 1],
          [5, 1, 0, 0, 0], [5, 1, 0, 0, 1], [5, 1, 0, 1, 0], [5, 1, 0, 1, 1],
          [5, 1, 1, 0, 0], [5, 1, 1, 0, 1], [5, 1, 1, 1, 0], [5, 1, 1, 1, 1],
          [6, 0, 0, 0, 0], [6, 0, 0, 0, 1], [6, 0, 0, 1, 0], [6, 0, 0, 1, 1],
          [6, 0, 1, 0, 0], [6, 0, 1, 1, 0], [7, 0, 1, 0, 0], [7, 0, 1, 0, 1],
          [7, 0, 1, 1, 0], [7, 0, 1, 1, 1], [7, 1, 0, 0, 0], [7, 1, 0, 0, 1],
          [7, 1, 0, 1, 0], [7, 1, 0, 1, 1], [7, 1, 1, 0, 0], [7, 1, 1, 0, 1],
          [7, 1, 1, 1, 0], [7, 1, 1, 1, 1], [8, 0, 0, 0, 0], [8, 0, 0, 0, 1],
          [8, 0, 0, 1, 0], [8, 0, 0, 1, 1], [8, 0, 1, 0, 0], [8, 0, 1, 0, 1],
          [8, 0, 1, 1, 0], [8, 0, 1, 1, 1], [8, 1, 0, 0, 0], [8, 1, 0, 1, 0]]
      | true, 3 => [
          [6, 0, 1, 0, 1], [6, 0, 1, 1, 0], [6, 0, 1, 1, 1], [6, 1, 1, 0, 1],
          [6, 1, 1, 1, 0], [6, 1, 1, 1, 1]]
      | true, 4 => [
          [10, 0, 0, 0, 0], [10, 0, 0, 0, 1], [10, 0, 0, 1, 0], [10, 0, 0, 1, 1],
          [10, 0, 1, 0, 0], [10, 0, 1, 0, 1], [10, 0, 1, 1, 0], [10, 0, 1, 1, 1],
          [10, 1, 0, 0, 0], [10, 1, 0, 0, 1], [10, 1, 0, 1, 0], [10, 1, 0, 1, 1],
          [10, 1, 1, 0, 0], [10, 1, 1, 0, 1], [10, 1, 1, 1, 0], [10, 1, 1, 1, 1],
          [11, 0, 0, 0, 0], [11, 0, 0, 0, 1], [11, 0, 0, 1, 0], [11, 0, 0, 1, 1],
          [11, 1, 0, 0, 0], [11, 1, 0, 0, 1], [11, 1, 0, 1, 0], [11, 1, 0, 1, 1],
          [13, 0, 1, 0, 1], [13, 0, 1, 1, 1], [13, 1, 1, 0, 1], [13, 1, 1, 1, 1],
          [14, 0, 0, 0, 1], [14, 0, 0, 1, 0], [14, 0, 0, 1, 1], [14, 1, 0, 0, 1],
          [14, 1, 0, 1, 0], [14, 1, 0, 1, 1]]
      | true, 6 => [
          [9, 1, 0, 0, 1], [9, 1, 0, 1, 1], [9, 1, 1, 0, 0], [9, 1, 1, 0, 1],
          [9, 1, 1, 1, 0], [9, 1, 1, 1, 1], [14, 0, 1, 0, 1], [14, 0, 1, 1, 1],
          [14, 1, 1, 0, 1], [14, 1, 1, 1, 1], [15, 0, 0, 0, 0], [15, 0, 0, 0, 1],
          [15, 0, 0, 1, 0], [15, 0, 0, 1, 1], [15, 0, 1, 0, 0], [15, 0, 1, 0, 1],
          [15, 0, 1, 1, 0], [15, 0, 1, 1, 1], [15, 1, 0, 0, 0], [15, 1, 0, 0, 1],
          [15, 1, 0, 1, 0], [15, 1, 0, 1, 1], [15, 1, 1, 0, 0], [15, 1, 1, 0, 1],
          [15, 1, 1, 1, 0], [15, 1, 1, 1, 1], [16, 0, 0, 0, 0], [16, 0, 0, 0, 1],
          [16, 0, 0, 1, 0], [16, 0, 0, 1, 1], [16, 0, 1, 0, 0], [16, 0, 1, 0, 1],
          [16, 0, 1, 1, 0], [16, 0, 1, 1, 1], [16, 1, 0, 0, 0], [16, 1, 0, 0, 1],
          [16, 1, 0, 1, 0], [16, 1, 0, 1, 1], [16, 1, 1, 0, 0], [16, 1, 1, 0, 1],
          [16, 1, 1, 1, 0], [16, 1, 1, 1, 1], [17, 0, 0, 0, 0], [17, 0, 0, 0, 1],
          [17, 1, 0, 0, 0], [17, 1, 0, 0, 1]]
      | true, 7 => [
          [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 0, 1, 1],
          [0, 0, 1, 0, 0], [0, 0, 1, 0, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 1],
          [0, 1, 0, 0, 0], [0, 1, 0, 0, 1], [0, 1, 0, 1, 0], [0, 1, 0, 1, 1],
          [0, 1, 1, 0, 0], [0, 1, 1, 0, 1], [0, 1, 1, 1, 0], [0, 1, 1, 1, 1],
          [1, 0, 0, 0, 0], [1, 0, 0, 1, 0], [1, 1, 0, 0, 0], [1, 1, 0, 1, 0],
          [3, 0, 1, 0, 0], [3, 0, 1, 0, 1], [3, 0, 1, 1, 0], [3, 0, 1, 1, 1],
          [3, 1, 1, 0, 0], [3, 1, 1, 0, 1], [3, 1, 1, 1, 0], [3, 1, 1, 1, 1],
          [4, 0, 0, 0, 0], [4, 0, 0, 0, 1], [4, 0, 0, 1, 0], [4, 0, 0, 1, 1],
          [4, 0, 1, 0, 0], [4, 0, 1, 0, 1], [4, 0, 1, 1, 0], [4, 0, 1, 1, 1],
          [4, 1, 0, 0, 0], [4, 1, 0, 0, 1], [4, 1, 0, 1, 0], [4, 1, 0, 1, 1],
          [4, 1, 1, 0, 0], [4, 1, 1, 0, 1], [4, 1, 1, 1, 0], [4, 1, 1, 1, 1],
          [5, 0, 0, 0, 0], [5, 0, 0, 0, 1], [5, 0, 0, 1, 0], [5, 0, 0, 1, 1],
          [5, 0, 1, 0, 0], [5, 0, 1, 0, 1], [5, 0, 1, 1, 0], [5, 0, 1, 1, 1],
          [5, 1, 0, 0, 0], [5, 1, 0, 0, 1], [5, 1, 0, 1, 0], [5, 1, 0, 1, 1],
          [5, 1, 1, 0, 0], [5, 1, 1, 0, 1], [5, 1, 1, 1, 0], [5, 1, 1, 1, 1],
          [6, 0, 0, 0, 0], [6, 0, 0, 1, 0], [6, 1, 0, 0, 0], [6, 1, 0, 1, 0],
          [8, 0, 0, 0, 0], [8, 0, 0, 0, 1], [8, 0, 0, 1, 0], [8, 0, 0, 1, 1],
          [8, 0, 1, 0, 0], [8, 0, 1, 0, 1], [8, 0, 1, 1, 0], [8, 0, 1, 1, 1],
          [8, 1, 0, 0, 0], [8, 1, 0, 0, 1], [8, 1, 0, 1, 0], [8, 1, 0, 1, 1],
          [8, 1, 1, 0, 0], [8, 1, 1, 0, 1], [8, 1, 1, 1, 0], [8, 1, 1, 1, 1],
          [9, 0, 0, 0, 0], [9, 0, 0, 0, 1], [9, 0, 0, 1, 0], [9, 0, 0, 1, 1],
          [9, 0, 1, 0, 0], [9, 0, 1, 0, 1], [9, 0, 1, 1, 0], [9, 0, 1, 1, 1],
          [9, 1, 0, 0, 0], [9, 1, 0, 0, 1], [9, 1, 0, 1, 0], [9, 1, 0, 1, 1],
          [9, 1, 1, 0, 0], [9, 1, 1, 1, 0], [10, 0, 0, 0, 0], [10, 0, 0, 1, 0],
          [10, 1, 0, 0, 0], [10, 1, 0, 1, 0]]
      | true, 8 => [
          [9, 1, 1, 0, 1], [9, 1, 1, 1, 1], [15, 0, 0, 0, 1], [15, 0, 0, 1, 0],
          [15, 0, 0, 1, 1], [15, 0, 1, 0, 0], [15, 0, 1, 0, 1], [15, 0, 1, 1, 0],
          [15, 0, 1, 1, 1], [15, 1, 0, 0, 1], [15, 1, 0, 1, 0], [15, 1, 0, 1, 1],
          [15, 1, 1, 0, 0], [15, 1, 1, 0, 1], [15, 1, 1, 1, 0], [15, 1, 1, 1, 1],
          [16, 0, 0, 0, 0], [16, 0, 0, 0, 1], [16, 0, 0, 1, 0], [16, 0, 0, 1, 1],
          [16, 0, 1, 0, 0], [16, 0, 1, 0, 1], [16, 0, 1, 1, 0], [16, 0, 1, 1, 1],
          [16, 1, 0, 0, 0], [16, 1, 0, 0, 1], [16, 1, 0, 1, 0], [16, 1, 0, 1, 1],
          [16, 1, 1, 0, 0], [16, 1, 1, 0, 1], [16, 1, 1, 1, 0], [16, 1, 1, 1, 1],
          [17, 0, 0, 0, 0], [17, 0, 0, 0, 1], [17, 0, 0, 1, 0], [17, 0, 0, 1, 1],
          [17, 1, 0, 0, 0], [17, 1, 0, 0, 1], [17, 1, 0, 1, 0], [17, 1, 0, 1, 1]]
      | true, 12 => [
          [17, 0, 0, 0, 0], [17, 0, 0, 0, 1], [17, 0, 0, 1, 0], [17, 0, 0, 1, 1],
          [17, 0, 1, 0, 0], [17, 0, 1, 0, 1], [17, 0, 1, 1, 0], [17, 0, 1, 1, 1],
          [17, 1, 0, 0, 0], [17, 1, 0, 0, 1], [17, 1, 0, 1, 0], [17, 1, 0, 1, 1],
          [17, 1, 1, 0, 0], [17, 1, 1, 0, 1], [17, 1, 1, 1, 0], [17, 1, 1, 1, 1],
          [18, 0, 0, 0, 0], [18, 0, 0, 0, 1], [18, 0, 0, 1, 0], [18, 0, 0, 1, 1],
          [18, 1, 0, 0, 0], [18, 1, 0, 0, 1], [18, 1, 0, 1, 0], [18, 1, 0, 1, 1]]
      | true, 13 => [
          [0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 0, 1, 1], [0, 0, 1, 0, 0],
          [0, 0, 1, 0, 1], [0, 0, 1, 1, 0], [0, 0, 1, 1, 1], [0, 1, 0, 0, 1],
          [0, 1, 0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 1, 0, 0], [0, 1, 1, 0, 1],
          [0, 1, 1, 1, 0], [0, 1, 1, 1, 1], [1, 0, 0, 0, 0], [1, 0, 0, 0, 1],
          [1, 0, 0, 1, 0], [1, 0, 0, 1, 1], [1, 0, 1, 0, 0], [1, 0, 1, 0, 1],
          [1, 0, 1, 1, 0], [1, 0, 1, 1, 1], [1, 1, 0, 0, 0], [1, 1, 0, 0, 1],
          [1, 1, 0, 1, 0], [1, 1, 0, 1, 1], [1, 1, 1, 0, 0], [1, 1, 1, 0, 1],
          [1, 1, 1, 1, 0], [1, 1, 1, 1, 1], [2, 0, 0, 0, 0], [2, 0, 0, 0, 1],
          [2, 0, 0, 1, 0], [2, 0, 0, 1, 1], [2, 1, 0, 0, 0], [2, 1, 0, 0, 1],
          [2, 1, 0, 1, 0], [2, 1, 0, 1, 1], [4, 0, 1, 0, 1], [4, 0, 1, 1, 1],
          [4, 1, 1, 0, 1], [4, 1, 1, 1, 1], [5, 0, 0, 0, 1], [5, 0, 0, 1, 0],
          [5, 0, 0, 1, 1], [5, 1, 0, 0, 1], [5, 1, 0, 1, 0], [5, 1, 0, 1, 1],
          [9, 1, 0, 0, 1], [9, 1, 0, 1, 0], [9, 1, 0, 1, 1], [9, 1, 1, 0, 0],
          [9, 1, 1, 0, 1], [9, 1, 1, 1, 0], [9, 1, 1, 1, 1], [10, 0, 0, 0, 0],
          [10, 0, 0, 0, 1], [10, 0, 0, 1, 0], [10, 0, 0, 1, 1], [10, 0, 1, 0, 0],
          [10, 0, 1, 0, 1], [10, 0, 1, 1, 0], [10, 0, 1, 1, 1], [10, 1, 0, 0, 0],
          [10, 1, 0, 0, 1], [10, 1, 0, 1, 0], [10, 1, 0, 1, 1], [10, 1, 1, 0, 0],
          [10, 1, 1, 0, 1], [10, 1, 1, 1, 0], [10, 1, 1, 1, 1], [11, 0, 0, 0, 0],
          [11, 0, 0, 0, 1], [11, 0, 0, 1, 0], [11, 0, 0, 1, 1], [11, 1, 0, 0, 0],
          [11, 1, 0, 0, 1], [11, 1, 0, 1, 0], [11, 1, 0, 1, 1], [13, 0, 1, 0, 1],
          [13, 0, 1, 1, 1], [13, 1, 1, 0, 1], [13, 1, 1, 1, 1], [14, 0, 0, 0, 1],
          [14, 0, 0, 1, 0], [14, 0, 0, 1, 1], [14, 1, 0, 0, 1], [14, 1, 0, 1, 0],
          [14, 1, 0, 1, 1]]
      | _, _ => []) := rfl

example (growing : Bool) (x y u v w z : Nat) :
    Survives growing x y u v w z ↔
    ([y, u, v, w, z] ∈ survivingRows growing x) := Iff.rfl

example
    (growing : Bool) (x y u v w z : Nat)
    (hrel : PrefixRelation growing x y u v w z)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset
      [(if growing then 15 else 3), x, y]) :
    Survives growing x y u v w z :=
  Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.necessary_survives growing x y u v w z hrel hmem

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hctx : SameGuardContext H P h p g growing)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix h 3)) :
    SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) ∧
    Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) :=
  Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.same_guard_survives H P h p g growing hctx hmem

example
    (t H P : Nat) (d p g : Nat → Nat) (growing : Bool)
    (ht : 100 ≤ t) (hcan : Canonical (orbit 196 t) d H)
    (hctx : SameGuardContext H P (columnSum d H) p g growing) :
    SameGuardProjection H P (columnSum d H) p g growing
      (carry (columnSum d H) (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) ∧
    Survives growing (columnSum d H 1) (columnSum d H 2)
      (carry (columnSum d H) (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) :=
  Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.actual_guard_survives t H P d p g growing ht hcan hctx

example :
    PrefixRelation false 4 9 1 1 0 1 ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [3, 4, 9] ∧
    Survives false 4 9 1 1 0 1 :=
  Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.nongrowing_partial_survivor

example :
    PrefixRelation true 3 6 0 1 0 1 ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [15, 3, 6] ∧
    Survives true 3 6 0 1 0 1 :=
  Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.growing_partial_survivor

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardContext
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.PrefixRelation
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardProjection
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.same_guard_projection
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.incoming_digits_projection
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.survivingRows
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.Survives
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.necessary_survives
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.same_guard_survives
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.actual_guard_survives
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.nongrowing_partial_survivor
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.growing_partial_survivor
