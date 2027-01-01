import P196.Direct196Nongrowth.TwoEntryOriginalStartSelectorImages
import P196.Direct196Nongrowth.TwoEntryFirstReturnActual

namespace Direct196Nongrowth.TwoEntryFirstReturnActualFullAudit

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryUniformNineBandStart
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineContext
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryFirstReturnActual

set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (j r : Nat) :
    FullReturnAt W P q h p g j r ↔
      ((FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
            (∀ i, j < i → i < r →
              ZeroCarryCorridorCell P g i ∧ AllIncomingBalance W P q h p g i) ∧
            ((r < W ∧ AllIncomingBalance W P q h p g r) ∨
              (r = W ∧ h r = h 0 ∧ p r = p 0 ∧ g r = g 0 ∧
                h r + 10 * carry q 1 = q 0 + 1))) ∧
        (FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
          (r = W ∨
            (r + 1 < P ∧ NextReturnCell P g r ∧
              (15 ≤ g r → g (r + 1) = 9 →
                g r = 18 ∧ UpperNineAt P g (r + 1) ∧
                nextColumns g P (r + 1) = 9 ∧ EighteenNinePFamily P p r) ∧
              ((r + 1 < W ∧ AdjacentQJoin W P q h p g r ∧
                  AllIncomingBalance W P q h p g r ∧
                  AllIncomingBalance W P q h p g (r + 1)) ∨
                (r + 1 = W ∧ h (r + 1) = h 0 ∧ p (r + 1) = p 0 ∧
                  g (r + 1) = g 0 ∧ h (r + 1) + 10 * carry q 1 = q 0 + 1)))))) := Iff.rfl

example (tau H P W : Nat) (h p g : Nat → Nat) :
    SameActualReturnPacket tau H P W h p g ↔
      (H = P ∧ P = W ∧
        NineBandAt W (columnSum g W) 3 ∧
        SameCoupledContext W (columnSum h H) (columnSum p P) (columnSum g W) ∧
        ∃ offset, 1 ≤ offset ∧ 3 + offset ≤ (W - 1) / 2 ∧
          CoupledLowExit W (columnSum h H) (columnSum p P) (columnSum g W) (3 + offset) ∧
          (∀ i, i < offset →
            CoupledNineAt W (columnSum h H) (columnSum p P) (columnSum g W) (3 + i)) ∧
          ∃ w K, Canonical (orbit 196 (tau - 3)) w K ∧
            step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) ∧
            SameIncomingDigits w h K H ∧
            Surviving349 (columnSum w K) K H ∧
            Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
            Output349Digits h H ∧
            SameGrowingCoupledContext K W (columnSum w K) (columnSum h H)
              (columnSum p P) (columnSum g W) ∧
            GrowingCoupledLowExit K W (columnSum w K) (columnSum h H)
              (columnSum p P) (columnSum g W) (3 + offset) ∧
            (∀ i, i < offset →
              GrowingCoupledNineAt K W (columnSum w K) (columnSum h H)
                (columnSum p P) (columnSum g W) (3 + i)) ∧
            ∃ r, FullReturnAt K W (columnSum w K) (columnSum h H)
              (columnSum p P) (columnSum g W) (3 + offset) r) := Iff.rfl

example (tau W : Nat) (g : Nat → Nat) :
    HeadThirteen349ReturnAncestry tau W g ↔
      (∃ p P h H,
            Canonical (orbit 196 (tau - 1)) p P ∧
            Canonical (orbit 196 (tau - 2)) h H ∧
            P = W ∧ carry (columnSum p P) P = 0 ∧
            columnSum p P 0 = 6 ∧ carry (columnSum p P) (P - 1) = 1 ∧
            SameIncomingDigits h p H P ∧ SameIncomingDigits p g P W ∧
            ((H = P ∧ carry (columnSum h H) H = 0 ∧
            columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
            p 0 = 3 ∧ p (P - 1) = 3) ∨
          (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
            columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1))
            ∧ 100 ≤ tau - 2 ∧ 3 ≤ H ∧
            ∃ growing : Bool,
              SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
                growing (carry (columnSum h H) (H - 3))
                (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
                (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
              Survives growing (columnSum h H 1) (columnSum h H 2)
                (carry (columnSum h H) (H - 3))
                (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
                (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
              (wordPrefix (columnSum h H) 3 = [3,4,9] →
                Actual349Ancestry (tau - 2) H h)
              ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
                Actual349FurtherAncestry (tau - 2) H h)
              ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
                Next349GuardPorts H P (columnSum h H) (columnSum p P) (columnSum g W))
              ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
                Next349FourthData H P (columnSum h H) (columnSum p P) (columnSum g W))
              ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
                carry (columnSum g W) (W - 3) = 0 →
                columnSum g W 3 = 9 →
                SameActualReturnPacket tau H P W h p g)) := Iff.rfl

example (t L : Nat) (d : Nat → Nat) :
    Compatible349ReturnEntryCases t L d ↔
      ((carry (columnSum d L) L = 1 ∧
          (FirstHitReduction.NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
        (carry (columnSum d L) L = 0 ∧
          (∀ i, i < L → columnSum d L i ≤ 9) ∧
          ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
            1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
            carry (columnSum g W) W = 1 ∧
            (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
              Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
            IncomingEntryProfiledRun t L k W d e g ∧
            (k = 2 → TwoSourceResidual L W e g) ∧
            (k = 2 → columnSum g W 0 = 13 →
              HeadThirteen349ReturnAncestry (t - 2) W g))) := Iff.rfl

example
    (W P : Nat) (q h p g : Nat → Nat) (j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hj : j < P) (exited : GrowingCoupledLowExit W P q h p g j) :
    GrowingCoupledLowExit W P q h p g j ∧
      ∃ r, FullReturnAt W P q h p g j r := by
  exact Direct196Nongrowth.TwoEntryFirstReturnActual.attach_same_return W P q h p g j ctx hj exited

example
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteen349FourthAncestry tau W g) :
    HeadThirteen349FourthAncestry tau W g ∧ HeadThirteen349ReturnAncestry tau W g := by
  exact Direct196Nongrowth.TwoEntryFirstReturnActual.same_head13_returns tau W g ht hOld

example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ((
    (
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d
    ) ∧ Compatible349GuardEntryCases t L d
    ) ∧ Compatible349FourthEntryCases t L d) ∧ Compatible349ReturnEntryCases t L d := by
  exact Direct196Nongrowth.TwoEntryFirstReturnActual.first_hit_two_source_returns t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.FullReturnAt
#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.SameActualReturnPacket
#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.HeadThirteen349ReturnAncestry
#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.Compatible349ReturnEntryCases
#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.attach_same_return
#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.same_head13_returns
#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.first_hit_two_source_returns
/-- Literal original seven-input result, separately bound without changing its owner. -/
example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (
    (
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d
    ) ∧ Compatible349GuardEntryCases t L d
    ) ∧ Compatible349FourthEntryCases t L d := by
  exact Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.first_hit_two_source_fourth_guard t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.first_hit_two_source_fourth_guard

end Direct196Nongrowth.TwoEntryFirstReturnActualFullAudit

namespace Direct196Nongrowth.TwoEntryOriginalStartSelectorImagesFullAudit

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryUniformNineBandStart
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineContext
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryFirstReturnActual
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

set_option autoImplicit false
set_option Elab.async false

-- Exact retained dependency interfaces.
example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := by
  exact Iff.rfl

example (q : Nat → Nat) (i : Nat) :
    carry q i = (match i with
      | 0 => 0
      | n + 1 => (q n + carry q n) / 10) := by
  cases i <;> rfl

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := by
  exact rfl

example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
    (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := by
  exact Iff.rfl

example (n : Nat) :
    Lychrel196.Palindrome n ↔
    (reverse10 n = n) := by
  exact Iff.rfl

example (n i : Nat) :
    orbit n i = (match i with
      | 0 => n
      | k + 1 => step (orbit n k)) := by
  cases i <;> rfl

example (q : Nat → Nat) (L : Nat) :
    FoldedDecimal.nextWidth q L =
    (if carry q L = 0 then L else L + 1) := by
  exact rfl

example (q : Nat → Nat) (L : Nat) (i : Nat) :
    FoldedDecimal.nextColumns q L i =
    (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := by
  exact rfl

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    Admissible (nextWidth q L) (nextColumns q L) := by
  exact NormalizationBridge.admissible_next q L ha

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact DecimalDigits.carry_bounded q L hq

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact FoldedDecimal.folded_carry_transition q L i hi hs

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =
      2 * q i + carry q i + carry q (L - 1 - i) := by
  exact FoldedDecimal.next_column_no_overflow q L i hi hs hc

example (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =
      q i + q (i - 1) + carry q i + carry q (L - i) := by
  exact FoldedDecimal.next_column_overflow_interior q L i hi0 hi hs hc

example (q : Nat → Nat) (k : Nat) :
    SevenColumnProjection.wordPrefix q k =
    (segment q 0 k) := by
  exact rfl

example (s : List Nat) (e : Nat) :
    SevenColumnProjection.forwardPrefix s e =
    (let lo := lowDigits s 0
  let hi := highDigits s e
  if hi.1 = 0 then List.zipWith (· + ·) lo hi.2
  else List.zipWith (· + ·) lo (1 :: hi.2)) := by
  exact rfl

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk : k ≤ L) :
    forwardPrefix (wordPrefix q k) (DecimalDigits.carry q (L - k)) =
      wordPrefix (nextColumns q L) k := by
  exact SevenColumnProjection.actual_forwardPrefix q L k ha hk

example (w z : Nat → Nat) (K R : Nat)
    (width : nextWidth (columnSum w K) K = R)
    (columns : ∀ i, i < R →
      nextColumns (columnSum w K) K i = columnSum z R i)
    (carry_bounds : ∀ i, i ≤ K → carry (columnSum w K) i ≤ 1)
    (digits :
      (carry (columnSum w K) K = 0 ∧ R = K ∧
        ∀ i, i < K → output (columnSum w K) i = z i) ∨
      (carry (columnSum w K) K = 1 ∧ R = K + 1 ∧
        ∀ i, i < K + 1 → extended (columnSum w K) K i = z i)) :
    SameIncomingDigits w z K R := by
  exact ⟨width, columns, carry_bounds, digits⟩

example (H P : Nat) (h p g : Nat → Nat) (growing : Bool) :
    Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardContext H P h p g growing ↔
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
  Direct196History100.SourceGuard g P) := by
  exact Iff.rfl

example (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (u v w z : Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardProjection H P h p g growing u v w z ↔
    (SameGuardContext H P h p g growing ∧
  u = carry h (H - 3) ∧ v = carry p (P - 3) ∧
  w = carry g (P - 3) ∧ z = carry (nextColumns g P) (P - 2) ∧
  PrefixRelation growing (h 1) (h 2) u v w z) := by
  exact Iff.rfl

example (growing : Bool) (x y u v w z : Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.PrefixRelation growing x y u v w z ↔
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
    ((r.getD 1 0 + r.getD 0 0 / 10) / 10) z) := by
  exact Iff.rfl

example (growing : Bool) (x y u v w z : Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.Survives growing x y u v w z ↔
    ([y, u, v, w, z] ∈ survivingRows growing x) := by
  exact Iff.rfl

example (growing : Bool) (x : Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.survivingRows growing x =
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
  | _, _ => []) := by
  exact rfl

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.Next349GuardPorts H P h p g ↔
    (P = H ∧ h 3 ≤ 17 ∧ p 3 ≤ 15 ∧ g 3 ≤ 11 ∧
  ((carry g (P - 3) = 0 ∧
      carry (nextColumns g P) (P - 2) = 1 ∧ (g 3 ≤ 4 ∨ g 3 = 9)) ∨
    (carry g (P - 3) = 1 ∧
      carry (nextColumns g P) (P - 2) = 0 ∧ 9 ≤ g 3 ∧ g 3 ≤ 11))) := by
  exact Iff.rfl

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hpr : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hH4 : 4 ≤ H)
    (hprefix : wordPrefix h 3 = [3,4,9])
    (hmax : h 3 ≤ 17)
    (hsurv : Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2))) :
    Next349GuardPorts H P h p g := by
  exact Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.next_guard_ports H P h p g growing hpr hH4 hprefix hmax hsurv

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Third349CarryCases H P h p g ↔
    (((h 3 = 9 ∨ h 3 = 14) ∧
    carry h (H - 4) = 1 ∧ carry p (P - 4) = 1 ∧ p 3 = 9 ∧ g 3 = 9) ∨
  (h 3 = 15 ∧ p 3 = 10 + carry h (H - 4) ∧
    g 3 = 2 * carry h (H - 4) + carry p (P - 4)) ∨
  (h 3 = 16 ∧ carry h (H - 4) = 0 ∧ carry p (P - 4) = 0 ∧
    p 3 = 12 ∧ g 3 = 4) ∨
  (h 3 = 17 ∧
    ((carry h (H - 4) = 0 ∧ carry p (P - 4) = 1 ∧ p 3 = 14 ∧ g 3 = 9) ∨
     (carry h (H - 4) = 1 ∧ p 3 = 15 ∧ g 3 = 10 + carry p (P - 4))))) := by
  exact Iff.rfl

example (P : Nat) (g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.FourthGuardCases P g ↔
    ((carry g (P - 3) = 0 ∧
    carry (nextColumns g P) (P - 2) = 1 ∧
    ((g 3 ≤ 4 ∧
      LowSource (g 4 % 10 + g 3 + carry g (P - 4)) ∧
      ((g 4 % 10 + g 3 + carry g (P - 4) = 4 ∨
        g 4 % 10 + g 3 + carry g (P - 4) = 14) →
        carry (nextColumns g P) (P - 4) = 0)) ∨
    (g 3 = 9 ∧ carry g (P - 4) = 0 ∧
      carry (nextColumns g P) (P - 3) = 1 ∧
      (g 4 ≤ 4 ∨
        (g 4 = 9 ∧ carry g (P - 5) = 0 ∧
          carry (nextColumns g P) (P - 4) = 1))))) ∨
  (carry g (P - 3) = 1 ∧
    carry (nextColumns g P) (P - 2) = 0 ∧
    9 ≤ g 3 ∧ g 3 ≤ 11 ∧
    ((carry g (P - 4) = 0 ∧ 10 ≤ g 3 ∧ g 4 ≤ 9 ∧
      (g 4 + g 3 ≤ 13 ∨ 18 ≤ g 4 + g 3)) ∨
     (carry g (P - 4) = 1 ∧ 9 ≤ g 4 ∧ g 4 ≤ 18 ∧
      (g 4 + g 3 ≤ 22 ∨ 27 ≤ g 4 + g 3))))) := by
  exact Iff.rfl

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData H P h p g ↔
    (Next349GuardPorts H P h p g ∧
  Third349CarryCases H P h p g ∧
  5 ≤ H ∧
  carry h 4 = h 3 / 10 ∧
  carry p 4 = p 3 / 10 ∧
  carry g 4 = (g 3 + 1) / 10 ∧
  carry (nextColumns g P) 4 = nextColumns g P 3 / 10 ∧
  p 4 + 10 * (carry h 5 + carry h (H - 4)) =
    2 * h 4 + carry h 4 + carry h (H - 5) ∧
  g 4 + 10 * (carry p 5 + carry p (P - 4)) =
    2 * p 4 + carry p 4 + carry p (P - 5) ∧
  nextColumns g P 4 + 10 * (carry g 5 + carry g (P - 3)) =
    g 4 + g 3 + carry g 4 + carry g (P - 4) ∧
  carry h (H - 4) = (h 4 + carry h (H - 5)) / 10 ∧
  carry p (P - 4) = (p 4 + carry p (P - 5)) / 10 ∧
  carry g (P - 4) = (g 4 + carry g (P - 5)) / 10 ∧
  carry (nextColumns g P) (P - 3) =
    (nextColumns g P 4 + carry (nextColumns g P) (P - 4)) / 10 ∧
  LowGuard (nextColumns g P 4) (carry (nextColumns g P) 4)
    (carry (nextColumns g P) (P - 4)) ∧
  FourthGuardCases P g) := by
  exact Iff.rfl

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hpr : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hH5 : 5 ≤ H)
    (hprefix : wordPrefix h 3 = [3,4,9])
    (hsurv : Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hports : Next349GuardPorts H P h p g) :
    Next349FourthData H P h p g := by
  exact Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.next_guard_fourth H P h p g growing hpr hH5 hprefix hsurv hports

example
    (tau H P W : Nat) (h p g : Nat → Nat) (growing : Bool)
    (ht : 108 ≤ tau)
    (hcan : Canonical (orbit 196 (tau - 2)) h H)
    (hPW : P = W)
    (hpr : SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
      growing (carry (columnSum h H) (H - 3)) (carry (columnSum p P) (P - 3))
      (carry (columnSum g W) (W - 3))
      (carry (nextColumns (columnSum g W) W) (W - 2)))
    (hprefix : wordPrefix (columnSum h H) 3 = [3,4,9])
    (hsurv : Survives growing (columnSum h H 1) (columnSum h H 2)
      (carry (columnSum h H) (H - 3)) (carry (columnSum p P) (P - 3))
      (carry (columnSum g W) (W - 3))
      (carry (nextColumns (columnSum g W) W) (W - 2)))
    (hdata : Next349FourthData H P (columnSum h H) (columnSum p P) (columnSum g W))
    (hw0 : carry (columnSum g W) (W - 3) = 0)
    (hnine : columnSum g W 3 = 9) :
    NineBandAt W (columnSum g W) 3 ∧
      ∃ offset, 1 ≤ offset ∧ 3 + offset ≤ (W - 1) / 2 ∧
        NineLowExit W (columnSum g W) (3 + offset) ∧
        ∀ j, j < offset → NineBandAt W (columnSum g W) (3 + j) := by
  exact Direct196Nongrowth.TwoEntryUniformNineBandStart.selected_original_nine_run tau H P W h p g growing ht hcan hPW hpr hprefix hsurv hdata hw0 hnine

example (tau W : Nat) (g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.HeadThirteen349FourthAncestry tau W g ↔
    (∃ p P h H,
      Canonical (orbit 196 (tau - 1)) p P ∧
      Canonical (orbit 196 (tau - 2)) h H ∧
      P = W ∧ carry (columnSum p P) P = 0 ∧
      columnSum p P 0 = 6 ∧ carry (columnSum p P) (P - 1) = 1 ∧
      SameIncomingDigits h p H P ∧ SameIncomingDigits p g P W ∧
      ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1))
      ∧ 100 ≤ tau - 2 ∧ 3 ≤ H ∧
      ∃ growing : Bool,
        SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
          growing (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        Survives growing (columnSum h H 1) (columnSum h H 2)
          (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349Ancestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349FurtherAncestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349GuardPorts H P (columnSum h H) (columnSum p P) (columnSum g W))
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349FourthData H P (columnSum h H) (columnSum p P) (columnSum g W))) := by
  exact Iff.rfl

example (t L : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.Compatible349FourthEntryCases t L d ↔
    ((carry (columnSum d L) L = 1 ∧
    (FirstHitReduction.NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingEntryProfiledRun t L k W d e g ∧
      (k = 2 → TwoSourceResidual L W e g) ∧
      (k = 2 → columnSum g W 0 = 13 →
        HeadThirteen349FourthAncestry (t - 2) W g))) := by
  exact Iff.rfl

#print axioms FoldedDecimal.Admissible
#print axioms DecimalDigits.carry
#print axioms DecimalDigits.columnSum
#print axioms DecimalDigits.Canonical
#print axioms Lychrel196.Palindrome
#print axioms Lychrel196.orbit
#print axioms FoldedDecimal.nextWidth
#print axioms FoldedDecimal.nextColumns
#print axioms NormalizationBridge.admissible_next
#print axioms DecimalDigits.carry_bounded
#print axioms FoldedDecimal.folded_carry_transition
#print axioms FoldedDecimal.next_column_no_overflow
#print axioms FoldedDecimal.next_column_overflow_interior
#print axioms SevenColumnProjection.wordPrefix
#print axioms SevenColumnProjection.forwardPrefix
#print axioms SevenColumnProjection.actual_forwardPrefix
#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardContext
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardProjection
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.PrefixRelation
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.Survives
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.survivingRows
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.Next349GuardPorts
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.next_guard_ports
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Third349CarryCases
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.FourthGuardCases
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.next_guard_fourth
#print axioms Direct196Nongrowth.TwoEntryUniformNineBandStart.selected_original_nine_run
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.HeadThirteen349FourthAncestry
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual.Compatible349FourthEntryCases

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.StartSelectorImages H P h p g ↔
    (Next349FourthData H P h p g ∧ P = H ∧
  wordPrefix p 3 = [6,9,9] ∧ wordPrefix g 3 = [13,9,9] ∧
  let r := nextColumns g P
  let z := nextColumns r (P + 1)
  carry r 3 = 0 ∧ carry r (P - 3) ≤ 1 ∧
  (carry g (P - 3) = 0 →
    wordPrefix r 3 = [4,3,9] ∧ wordPrefix z 3 = [8,7,9] ∧
    carry r (P - 2) = 1 ∧
    ((g 3 ≤ 4 ∧ r 3 = 10 + g 3 ∧ carry r 4 = 1 ∧
        z 3 = 2 * g 3 + carry r (P - 3) ∧ z 3 ≤ 9) ∨
     (g 3 = 9 ∧ r 3 = 9 ∧ carry r 4 = 0 ∧
        carry r (P - 3) = 1 ∧ z 3 = 9))) ∧
  (carry g (P - 3) = 1 →
    wordPrefix r 3 = [4,4,0] ∧ wordPrefix z 3 = [8,8,0] ∧
    carry r (P - 2) = 0 ∧ 9 ≤ g 3 ∧ g 3 ≤ 11 ∧
    r 3 + 9 = g 3 ∧ carry r 4 = 0 ∧
    z 3 + 18 = 2 * g 3 + carry r (P - 3) ∧ z 3 ≤ 5)) := by
  exact Iff.rfl

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (projection : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (prefix : wordPrefix h 3 = [3,4,9])
    (survivors : Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (fourth : Next349FourthData H P h p g) :
    StartSelectorImages H P h p g := by
  exact Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.actual_start_selector_images H P h p g growing projection prefix survivors fourth

example (tau W : Nat) (g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.HeadThirteen349SelectorAncestry tau W g ↔
    (∃ p P h H,
      Canonical (orbit 196 (tau - 1)) p P ∧
      Canonical (orbit 196 (tau - 2)) h H ∧
      P = W ∧ carry (columnSum p P) P = 0 ∧
      columnSum p P 0 = 6 ∧ carry (columnSum p P) (P - 1) = 1 ∧
      SameIncomingDigits h p H P ∧ SameIncomingDigits p g P W ∧
      ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1))
      ∧ 100 ≤ tau - 2 ∧ 3 ≤ H ∧
      ∃ growing : Bool,
        SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
          growing (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        Survives growing (columnSum h H 1) (columnSum h H 2)
          (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349Ancestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349FurtherAncestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349GuardPorts H P (columnSum h H) (columnSum p P) (columnSum g W))
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349FourthData H P (columnSum h H) (columnSum p P) (columnSum g W))
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          carry (columnSum g W) (W - 3) = 0 →
          columnSum g W 3 = 9 →
          SameActualReturnPacket tau H P W h p g)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          StartSelectorImages H P (columnSum h H) (columnSum p P) (columnSum g W))) := by
  exact Iff.rfl

example
    (tau W : Nat) (g : Nat → Nat)
    (old : HeadThirteen349ReturnAncestry tau W g) :
    HeadThirteen349ReturnAncestry tau W g ∧ HeadThirteen349SelectorAncestry tau W g := by
  exact Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.same_head13_selector_images tau W g old

example (t L : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.Compatible349SelectorEntryCases t L d ↔
    ((carry (columnSum d L) L = 1 ∧
    (FirstHitReduction.NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingEntryProfiledRun t L k W d e g ∧
      (k = 2 → TwoSourceResidual L W e g) ∧
      (k = 2 → columnSum g W 0 = 13 →
        HeadThirteen349SelectorAncestry (t - 2) W g))) := by
  exact Iff.rfl

example
(t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (((
    (
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d
    ) ∧ Compatible349GuardEntryCases t L d
    ) ∧ Compatible349FourthEntryCases t L d) ∧ Compatible349ReturnEntryCases t L d) ∧ Compatible349SelectorEntryCases t L d := by
  exact Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.first_hit_start_selector_images t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.StartSelectorImages
#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.actual_start_selector_images
#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.HeadThirteen349SelectorAncestry
#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.same_head13_selector_images
#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.Compatible349SelectorEntryCases
#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.first_hit_start_selector_images

end Direct196Nongrowth.TwoEntryOriginalStartSelectorImagesFullAudit
