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
