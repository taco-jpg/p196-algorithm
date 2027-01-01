import P196.Direct196Nongrowth.TwoEntryFirstReturnActual

/-!
SOURCE_ONLY_UNCOMPILED. Additive selector-image analysis on the same
actual first-hit witnesses. The complete original7 endpoint is first.
The existing Next349GuardPorts classifier is consumed without replacement.
Neither complementary selector arm is excluded. Actual inner carry mu
remains bounded, and all three image alternatives remain conditional.
The private three_map declaration is literal from b67051076e864d7c43cdc921d8c0bec1082f2bcf.
-/
namespace Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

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

private theorem three_map (L : Nat) (q r : Nat → Nat)
    (ha : Admissible L q) (h3 : 3 ≤ L)
    (hmap : ∀ i, i < 3 → nextColumns q L i = r i) :
    forwardPrefix [q 0, q 1, q 2] (carry q (L - 3)) =
      [r 0, r 1, r 2] := by
  have h := actual_forwardPrefix q L 3 ha h3
  change forwardPrefix [q 0, q 1, q 2] (carry q (L - 3)) =
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2] at h
  rw [hmap 0 (by decide), hmap 1 (by decide), hmap 2 (by decide)] at h
  exact h

def StartSelectorImages (H P : Nat) (h p g : Nat → Nat) : Prop :=
  Next349FourthData H P h p g ∧ P = H ∧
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
    z 3 + 18 = 2 * g 3 + carry r (P - 3) ∧ z 3 ≤ 5)

theorem actual_start_selector_images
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
  have original := fourth
  have width : P = H := fourth.1.1
  subst P
  have hvals : h 0 = 3 ∧ h 1 = 4 ∧ h 2 = 9 := by
    change [h 0, h 1, h 2] = [3,4,9] at prefix
    simpa using prefix
  rcases projection.1 with
    ⟨_hH3, hAdm, pAdm, gAdm, _width, hEnd, hHead, _hBack, hp,
      _pEnd, _pHead, _pBack, pg, gEnd, _gHead, rEnd, _zEnd, _guard⟩
  cases growing with
  | true =>
      have hFifteen : h 0 = 15 := hHead
      omega
  | false =>
      change carry h H = 0 at hEnd
      rcases fourth with
        ⟨ports, _third, room, _hCut4, _pCut4, gCut4, rCut4,
          _hEq4, _pEq4, _gEq4, _hBack4, _pBack4, _gBack4,
          _rBack4, _guard4, _fourthCases⟩
      have modes := ports.2.2.2.2
      let r := nextColumns g H
      let z := nextColumns r (H + 1)
      have rAdm : Admissible (H + 1) r := by
        have ar := NormalizationBridge.admissible_next g H gAdm
        simpa only [nextWidth, gEnd, Nat.one_ne_zero, if_false] using ar
      have muBound : carry r (H - 3) ≤ 1 :=
        carry_bounded r (H + 1) rAdm.2.2.1 (H - 3) (by omega)
      rw [hvals.2.1, hvals.2.2] at survivors
      have rows :
          (carry h (H - 3) = 1 ∧ carry p (H - 3) = 1 ∧
            carry g (H - 3) = 0 ∧ carry r (H - 2) = 1) ∨
          (carry h (H - 3) = 1 ∧ carry p (H - 3) = 1 ∧
            carry g (H - 3) = 1 ∧ carry r (H - 2) = 0) ∨
          (carry h (H - 3) = 1 ∧ carry p (H - 3) = 1 ∧
            carry g (H - 3) = 1 ∧ carry r (H - 2) = 1) := by
        simpa [Survives, survivingRows, r] using survivors
      have hBack : carry h (H - 3) = 1 := by
        rcases rows with a | a | a <;> exact a.1
      have pBack : carry p (H - 3) = 1 := by
        rcases rows with a | a | a <;> exact a.2.1
      have pfx := three_map H h p hAdm (by omega) (fun i hi => hp i (by omega))
      rw [hvals.1, hvals.2.1, hvals.2.2, hBack] at pfx
      change [6,9,9] = [p 0,p 1,p 2] at pfx
      have pvals : p 0 = 6 ∧ p 1 = 9 ∧ p 2 = 9 := by simpa using pfx.symm
      have pPrefix : wordPrefix p 3 = [6,9,9] := by
        change [p 0,p 1,p 2] = [6,9,9]
        exact pfx.symm
      have gfx := three_map H p g pAdm (by omega) (fun i hi => pg i (by omega))
      rw [pvals.1, pvals.2.1, pvals.2.2, pBack] at gfx
      change [13,9,9] = [g 0,g 1,g 2] at gfx
      have gvals : g 0 = 13 ∧ g 1 = 9 ∧ g 2 = 9 := by simpa using gfx.symm
      have gPrefix : wordPrefix g 3 = [13,9,9] := by
        change [g 0,g 1,g 2] = [13,9,9]
        exact gfx.symm
      have gLow : carry g 3 = 1 := by
        change (g 2 + (g 1 + (g 0 + 0) / 10) / 10) / 10 = 1
        rw [gvals.1, gvals.2.1, gvals.2.2]
        rfl
      have rfx := three_map H g r gAdm (by omega) (fun _ _ => rfl)
      rw [gvals.1, gvals.2.1, gvals.2.2] at rfx
      have rLow : carry r 3 = 0 := by
        have bits : carry g (H - 3) = 0 ∨ carry g (H - 3) = 1 := by
          rcases modes with low | high
          · exact Or.inl low.1
          · exact Or.inr high.1
        rcases bits with low | high
        · have rf := rfx
          rw [low] at rf
          change [4,3,9] = [r 0,r 1,r 2] at rf
          have rv : r 0 = 4 ∧ r 1 = 3 ∧ r 2 = 9 := by simpa using rf.symm
          change (r 2 + (r 1 + (r 0 + 0) / 10) / 10) / 10 = 0
          rw [rv.1, rv.2.1, rv.2.2]
          rfl
        · have rf := rfx
          rw [high] at rf
          change [4,4,0] = [r 0,r 1,r 2] at rf
          have rv : r 0 = 4 ∧ r 1 = 4 ∧ r 2 = 0 := by simpa using rf.symm
          change (r 2 + (r 1 + (r 0 + 0) / 10) / 10) / 10 = 0
          rw [rv.1, rv.2.1, rv.2.2]
          rfl
      have idxG : H - 1 - 2 = H - 3 := by omega
      have gBack := (folded_carry_transition g H 2 (by omega) gAdm.2.2.2.1).2
      rw [idxG, gvals.2.2] at gBack
      have rEq := next_column_overflow_interior g H 3 (by decide) (by omega)
        gAdm.2.2.2.1 gEnd
      have idxOuter : H - 3 + 1 = H - 2 := by omega
      change r 3 + 10 * (carry g 4 + carry g (H - 3 + 1)) =
        g 3 + g 2 + carry g 3 + carry g (H - 3) at rEq
      rw [idxOuter, gCut4, gBack, gvals.2.2, gLow] at rEq
      have idxR : (H + 1) - 3 = H - 2 := by omega
      have idxRInner : (H + 1) - 1 - 3 = H - 3 := by omega
      have rBack := (folded_carry_transition r (H + 1) 3
        (by omega) rAdm.2.2.2.1).2
      rw [idxR, idxRInner] at rBack
      have zEq := next_column_no_overflow r (H + 1) 3 (by omega)
        rAdm.2.2.2.1 rEnd
      change z 3 + 10 * (carry r 4 + carry r ((H + 1) - 3)) =
        2 * r 3 + carry r 3 + carry r ((H + 1) - 1 - 3) at zEq
      change carry r 4 = r 3 / 10 at rCut4
      rw [rCut4, idxR, idxRInner, rLow, Nat.add_zero] at zEq
      have zfx := three_map (H + 1) r z rAdm (by omega) (fun _ _ => rfl)
      rw [idxR] at zfx
      change Next349FourthData H H h p g ∧ H = H ∧
        wordPrefix p 3 = [6,9,9] ∧ wordPrefix g 3 = [13,9,9] ∧
        carry r 3 = 0 ∧ carry r (H - 3) ≤ 1 ∧
        (carry g (H - 3) = 0 →
          wordPrefix r 3 = [4,3,9] ∧ wordPrefix z 3 = [8,7,9] ∧
          carry r (H - 2) = 1 ∧
          ((g 3 ≤ 4 ∧ r 3 = 10 + g 3 ∧ carry r 4 = 1 ∧
              z 3 = 2 * g 3 + carry r (H - 3) ∧ z 3 ≤ 9) ∨
           (g 3 = 9 ∧ r 3 = 9 ∧ carry r 4 = 0 ∧
              carry r (H - 3) = 1 ∧ z 3 = 9))) ∧
        (carry g (H - 3) = 1 →
          wordPrefix r 3 = [4,4,0] ∧ wordPrefix z 3 = [8,8,0] ∧
          carry r (H - 2) = 0 ∧ 9 ≤ g 3 ∧ g 3 ≤ 11 ∧
          r 3 + 9 = g 3 ∧ carry r 4 = 0 ∧
          z 3 + 18 = 2 * g 3 + carry r (H - 3) ∧ z 3 ≤ 5)
      refine ⟨original, rfl, pPrefix, gPrefix, rLow, muBound, ?_, ?_⟩
      · intro lower
        have lowerData : carry r (H - 2) = 1 ∧ (g 3 ≤ 4 ∨ g 3 = 9) := by
          rcases modes with low | high
          · exact low.2
          · omega
        have rOuter : carry r (H - 2) = 1 := lowerData.1
        have rf := rfx
        rw [lower] at rf
        change [4,3,9] = [r 0,r 1,r 2] at rf
        have rv : r 0 = 4 ∧ r 1 = 3 ∧ r 2 = 9 := by simpa using rf.symm
        have rPrefix : wordPrefix r 3 = [4,3,9] := by
          change [r 0,r 1,r 2] = [4,3,9]
          exact rf.symm
        have zf := zfx
        rw [rv.1, rv.2.1, rv.2.2, rOuter] at zf
        change [8,7,9] = [z 0,z 1,z 2] at zf
        have zPrefix : wordPrefix z 3 = [8,7,9] := by
          change [z 0,z 1,z 2] = [8,7,9]
          exact zf.symm
        refine ⟨rPrefix, zPrefix, rOuter, ?_⟩
        rcases lowerData.2 with small | nine
        · left
          refine ⟨small, ?_, ?_, ?_, ?_⟩ <;> omega
        · right
          refine ⟨nine, ?_, ?_, ?_, ?_⟩ <;> omega
      · intro upper
        have upperData : carry r (H - 2) = 0 ∧ 9 ≤ g 3 ∧ g 3 ≤ 11 := by
          rcases modes with low | high
          · omega
          · exact high.2
        have rOuter : carry r (H - 2) = 0 := upperData.1
        have gLower : 9 ≤ g 3 := upperData.2.1
        have gUpper : g 3 ≤ 11 := upperData.2.2
        have rf := rfx
        rw [upper] at rf
        change [4,4,0] = [r 0,r 1,r 2] at rf
        have rv : r 0 = 4 ∧ r 1 = 4 ∧ r 2 = 0 := by simpa using rf.symm
        have rPrefix : wordPrefix r 3 = [4,4,0] := by
          change [r 0,r 1,r 2] = [4,4,0]
          exact rf.symm
        have zf := zfx
        rw [rv.1, rv.2.1, rv.2.2, rOuter] at zf
        change [8,8,0] = [z 0,z 1,z 2] at zf
        have zPrefix : wordPrefix z 3 = [8,8,0] := by
          change [z 0,z 1,z 2] = [8,8,0]
          exact zf.symm
        refine ⟨rPrefix, zPrefix, rOuter, gLower, gUpper, ?_, ?_, ?_, ?_⟩ <;> omega

def HeadThirteen349SelectorAncestry (tau W : Nat) (g : Nat → Nat) : Prop :=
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
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          StartSelectorImages H P (columnSum h H) (columnSum p P) (columnSum g W))

theorem same_head13_selector_images
    (tau W : Nat) (g : Nat → Nat)
    (old : HeadThirteen349ReturnAncestry tau W g) :
    HeadThirteen349ReturnAncestry tau W g ∧ HeadThirteen349SelectorAncestry tau W g := by
  refine ⟨old, ?_⟩
  obtain ⟨p, P, h, H, hp, hh, width, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ancestry, further,
    guard, fourth, returned⟩ := old
  refine ⟨p, P, h, H, hp, hh, width, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ancestry, further,
    guard, fourth, returned, ?_⟩
  intro prefix
  have projection' : SameGuardProjection H P
      (columnSum h H) (columnSum p P) (columnSum g W) growing
      (carry (columnSum h H) (H - 3))
      (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (P - 3))
      (carry (nextColumns (columnSum g W) P) (P - 2)) := by
    simpa only [width] using projection
  have survivors' : Survives growing (columnSum h H 1) (columnSum h H 2)
      (carry (columnSum h H) (H - 3))
      (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (P - 3))
      (carry (nextColumns (columnSum g W) P) (P - 2)) := by
    simpa only [width] using survivors
  exact actual_start_selector_images H P
    (columnSum h H) (columnSum p P) (columnSum g W) growing
    projection' prefix survivors' (fourth prefix)

def Compatible349SelectorEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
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
        HeadThirteen349SelectorAncestry (t - 2) W g))

theorem first_hit_start_selector_images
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
  have old := first_hit_two_source_returns t L d ht hcan hfirst hpal
  refine ⟨old, ?_⟩
  rcases old.2 with overflow | nongrowth
  · exact Or.inl overflow
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, head⟩ := nongrowth
    refine Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, ?_⟩
    intro two thirteen
    exact (same_head13_selector_images (t - 2) W g (head two thirteen)).2

#print axioms StartSelectorImages
#print axioms actual_start_selector_images
#print axioms HeadThirteen349SelectorAncestry
#print axioms same_head13_selector_images
#print axioms Compatible349SelectorEntryCases
#print axioms first_hit_start_selector_images

end Direct196Nongrowth.TwoEntryOriginalStartSelectorImages
