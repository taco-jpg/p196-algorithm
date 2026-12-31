import P196.Direct196Nongrowth.TwoEntryUniformNineBandStart
import P196.Direct196Nongrowth.TwoEntryCoupledNineContext
import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
import P196.Direct196Nongrowth.TwoEntryPostReturnCarryCore

/-!
SOURCE_ONLY_UNCOMPILED. Formal additive Original7 attachment.
The entire old result is first, and every selected canonical row is reused.
One actual first exit feeds unchanged63f18, then one least return feeds
the complete first-return and post-return results. No mode or head is
excluded; the physical endpoint r=W remains possible.
-/
namespace Direct196Nongrowth.TwoEntryFirstReturnActual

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

set_option autoImplicit false
set_option Elab.async false

def FullReturnAt (W P : Nat) (q h p g : Nat → Nat) (j r : Nat) : Prop :=
  (FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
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
            g (r + 1) = g 0 ∧ h (r + 1) + 10 * carry q 1 = q 0 + 1)))))

def SameActualReturnPacket
    (tau H P W : Nat) (h p g : Nat → Nat) : Prop :=
  H = P ∧ P = W ∧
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
        (columnSum p P) (columnSum g W) (3 + offset) r

def HeadThirteen349ReturnAncestry (tau W : Nat) (g : Nat → Nat) : Prop :=
  ∃ p P h H,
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

def Compatible349ReturnEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧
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
        HeadThirteen349ReturnAncestry (t - 2) W g))

/-- The old exit, its selected least return, and the complete post-return
result use the same r. The physical endpoint alternative is retained. -/
theorem attach_same_return
    (W P : Nat) (q h p g : Nat → Nat) (j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hj : j < P) (exited : GrowingCoupledLowExit W P q h p g j) :
    GrowingCoupledLowExit W P q h p g j ∧
      ∃ r, FullReturnAt W P q h p g j r := by
  have joined := same_first_return W P q h p g j ctx hj exited
  rcases joined with ⟨oldexit, r, first, column, corridor, boundary⟩
  have post := same_post_return W P q h p g j r ctx first
  exact ⟨oldexit, r, ⟨first, column, corridor, boundary⟩, post⟩

/-- This reuses the existing h,p,g and the unchanged63f18 predecessor
extractor. All three conditional tests stay inside the old head13 branch.
The before-run field retains firstness of the selected low exit. -/
theorem same_head13_returns
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteen349FourthAncestry tau W g) :
    HeadThirteen349FourthAncestry tau W g ∧ HeadThirteen349ReturnAncestry tau W g := by
  refine ⟨hOld, ?_⟩
  obtain ⟨p, P, h, H, hp, hh, hPW, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ancestry, further, guard, fourth⟩ := hOld
  refine ⟨p, P, h, H, hp, hh, hPW, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ancestry, further, guard, fourth, ?_⟩
  intro hprefix hw0 hnine
  have data := fourth hprefix
  have selected := selected_original_nine_run tau H P W h p g growing
    ht hh hPW projection hprefix survivors data hw0 hnine
  subst W
  have pair := same_context_from_original_fields H P
    (columnSum h H) (columnSum p P) (columnSum g P)
    growing projection data.1
  have sameWidth : H = P := pair.1
  have ctx := pair.2
  subst P
  refine ⟨rfl, rfl, selected.1, ctx, ?_⟩
  obtain ⟨offset, hpos, hcenter, rawExit, before⟩ := selected.2
  have hbound : 3 + offset < H := by
    have positive := ctx.1.1
    omega
  have coupledExit := low_exit_coupled H (columnSum h H) (columnSum p H)
    (columnSum g H) (3 + offset) ctx hbound rawExit
  have coupledBefore : ∀ i, i < offset →
      CoupledNineAt H (columnSum h H) (columnSum p H) (columnSum g H) (3 + i) := by
    intro i hi
    exact nine_coupled_at H (columnSum h H) (columnSum p H) (columnSum g H)
      (3 + i) ctx (by omega) (before i hi)
  have clockH : (tau + 2) - 4 = tau - 2 := by omega
  have sameAncestry : Actual349Ancestry ((tau + 2) - 4) H h := by
    simpa only [clockH] using (ancestry hprefix)
  have enriched := enrich_same_actual_first_exit (tau + 2) H h
    (columnSum p H) (columnSum g H) 3 offset sameAncestry ctx
    (by decide) hcenter coupledExit coupledBefore
  rcases enriched with
    ⟨_ancestry, _ctx, _exit, _before, w, K, hw, stepw, map, surviving,
      membership, digits, growingCtx, growingExit, growingBefore⟩
  have clockQ : (tau + 2) - 5 = tau - 3 := by omega
  have sameCanonical : Canonical (orbit 196 (tau - 3)) w K := by
    simpa only [clockQ] using hw
  have sameStep : step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) := by
    simpa only [clockQ, clockH] using stepw
  have returned := attach_same_return K H (columnSum w K) (columnSum h H)
    (columnSum p H) (columnSum g H) (3 + offset) growingCtx hbound growingExit
  rcases returned with ⟨_sameExit, r, fullReturn⟩
  exact ⟨offset, hpos, hcenter, coupledExit, coupledBefore, w, K,
    sameCanonical, sameStep, map, surviving, membership, digits, growingCtx,
    growingExit, growingBefore, r, fullReturn⟩

/-- The original seven caller inputs and entire original conclusion are
retained. All additional guards occur only under the same selected k=2,
head13, oldest349, lower-port, and g3=9 branch; no caller assumption is added. -/
theorem first_hit_two_source_returns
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
  have hOld := first_hit_two_source_fourth_guard t L d ht hcan hfirst hpal
  refine ⟨hOld, ?_⟩
  rcases hOld.2 with hover | hnongrowth
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, hHead13⟩ := hnongrowth
    refine Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, ?_⟩
    intro hk2 h13
    exact (same_head13_returns (t - 2) W g (by omega) (hHead13 hk2 h13)).2

#print axioms FullReturnAt
#print axioms SameActualReturnPacket
#print axioms HeadThirteen349ReturnAncestry
#print axioms Compatible349ReturnEntryCases
#print axioms attach_same_return
#print axioms same_head13_returns
#print axioms first_hit_two_source_returns

end Direct196Nongrowth.TwoEntryFirstReturnActual
