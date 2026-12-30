import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
import P196.Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

/-!
SOURCE_ONLY_UNCOMPILED. The next physical column of the complete SourceGuard
removes the simultaneous reflected ports1/1 in the oldest3/4/9 branch.
Both remaining ports0/1 and1/0 stay present. No prefix lookup, finite
enumeration, new invariant, or head13 exclusion is added.
-/
namespace Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

set_option autoImplicit false
set_option Elab.async false

def Next349GuardPorts (H P : Nat) (h p g : Nat → Nat) : Prop :=
  P = H ∧ h 3 ≤ 17 ∧ p 3 ≤ 15 ∧ g 3 ≤ 11 ∧
  ((carry g (P - 3) = 0 ∧
      carry (nextColumns g P) (P - 2) = 1 ∧ (g 3 ≤ 4 ∨ g 3 = 9)) ∨
    (carry g (P - 3) = 1 ∧
      carry (nextColumns g P) (P - 2) = 0 ∧ 9 ≤ g 3 ∧ g 3 ≤ 11))

private theorem first_image_bound (x y b : Nat)
    (hx : x ≤ 17) (hb : b ≤ 1)
    (heq : y + 10 * (x / 10 + 1) = 2 * x + b) : y ≤ 15 := by
  omega

private theorem second_image_bound (x y b : Nat)
    (hx : x ≤ 15) (hb : b ≤ 1)
    (heq : y + 10 * (x / 10 + 1) = 2 * x + b) : y ≤ 11 := by
  omega

private theorem scalar_guard (x w z gamma eta r : Nat)
    (hx : x ≤ 11) (hw : w ≤ 1) (hgamma : gamma ≤ 1) (heta : eta ≤ 1)
    (hback : w = (x + gamma) / 10)
    (hout : r + 10 * ((x + 1) / 10 + (9 + w) / 10) = x + 10 + w)
    (hport : z = (r + eta) / 10)
    (hguard : Direct196Nongrowth.LowGuard r 0 eta)
    (hnot00 : w = 0 → z = 1) :
    (w = 0 ∧ z = 1 ∧ (x ≤ 4 ∨ x = 9)) ∨
      (w = 1 ∧ z = 0 ∧ 9 ≤ x ∧ x ≤ 11) := by
  have modes : w = 0 ∨ w = 1 := by omega
  rcases modes with hw0 | hw1
  · refine Or.inl ⟨hw0, hnot00 hw0, ?_⟩
    unfold Direct196Nongrowth.LowGuard at hguard
    rcases hguard with ⟨hr, _hpositive⟩ | ⟨hr, hsmall⟩ <;> omega
  · exact Or.inr ⟨hw1, by omega, by omega, hx⟩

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

/-- The earlier growing12/1/17 witness fixes the reflected fourth output digit
to7 or8. Canonicality bounds its paired low digit by9. -/
theorem actual_349_fourth_bound
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hOld : Actual349Ancestry tau H d) :
    4 ≤ H ∧ columnSum d H 3 ≤ 17 := by
  obtain ⟨hd, w, K, hw, _hstep, hm, hS, _hmem, _hdigits⟩ := hOld
  obtain ⟨e, J, he, hlower, _hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (tau - 1)
  have sameWidth : J = K :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique he hw).1
  have hK : 4 ≤ K := by omega
  rcases hS with ⟨hH, _hz, hend, _q0, _c1, _q1, _c2, _b1, q2, _c3, _b2, inner⟩
  subst H
  have digits := hm.digits
  rcases digits with ⟨hc0, _hW, _out⟩ | ⟨_hc, _hW, out⟩
  · have h0 : carry (columnSum w K) K = 0 := hc0
    have h1 : carry (columnSum w K) K = 1 := hend
    omega
  · have hi : K - 3 < K := by omega
    have top := out (K - 3) (by omega)
    have top' : output (columnSum w K) (K - 3) = d (K - 3) := by
      simpa only [extended, hi, if_true] using top
    have sym2 : columnSum w K (K - 3) = columnSum w K 2 := by
      have hs := columnSum_symmetric w K 2 (by omega)
      have idx : K - 1 - 2 = K - 3 := by omega
      simpa only [idx] using hs.symm
    change (columnSum w K (K - 3) + carry (columnSum w K) (K - 3)) % 10 =
      d (K - 3) at top'
    rw [sym2, q2] at top'
    have highBound : d (K - 3) ≤ 8 := by
      rcases inner with hzero | hone
      · rw [hzero] at top'
        have exactDigit : 7 = d (K - 3) := top'
        omega
      · rw [hone] at top'
        have exactDigit : 8 = d (K - 3) := top'
        omega
    have lowBound : d 3 ≤ 9 := hd.2.1 3 (by omega)
    refine ⟨by omega, ?_⟩
    change d 3 + d (K + 1 - 1 - 3) ≤ 17
    have idx : K + 1 - 1 - 3 = K - 3 := by omega
    rw [idx]
    omega

/-- The complete prior context and its stored scalar rows supply the old cuts.
The new condition uses the actual fourth-column equations and SourceGuard at3.
No new table evaluation or independent carry choice occurs. -/
theorem next_guard_ports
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
  have hvals : h 0 = 3 ∧ h 1 = 4 ∧ h 2 = 9 := by
    change [h 0, h 1, h 2] = [3,4,9] at hprefix
    simpa using hprefix
  have hc := hpr.1
  rcases hc with
    ⟨_hH3, hah, hap, hag, hwidth, hhout, hh0, _hhback, hhp,
      hpout, _hp0, _hpback, hpg, hgout, _hg0, _hrout, _hsout, hguard⟩
  cases growing with
  | true =>
      have hh15 : h 0 = 15 := hh0
      have hh3 : h 0 = 3 := hvals.1
      omega
  | false =>
      have hPH : P = H := by
        change P = H + 0 at hwidth
        omega
      subst P
      change carry h H = 0 at hhout
      let r := nextColumns g H
      have har : Admissible (H + 1) r := by
        have ar := NormalizationBridge.admissible_next g H hag
        simpa only [nextWidth, hgout, Nat.one_ne_zero, if_false] using ar
      rw [hvals.2.1, hvals.2.2] at hsurv
      have rows :
          (carry h (H - 3) = 1 ∧ carry p (H - 3) = 1 ∧
            carry g (H - 3) = 0 ∧ carry r (H - 2) = 1) ∨
          (carry h (H - 3) = 1 ∧ carry p (H - 3) = 1 ∧
            carry g (H - 3) = 1 ∧ carry r (H - 2) = 0) ∨
          (carry h (H - 3) = 1 ∧ carry p (H - 3) = 1 ∧
            carry g (H - 3) = 1 ∧ carry r (H - 2) = 1) := by
        simpa [Survives, survivingRows, r] using hsurv
      have hu : carry h (H - 3) = 1 := by
        rcases rows with a | a | a <;> exact a.1
      have hv : carry p (H - 3) = 1 := by
        rcases rows with a | a | a <;> exact a.2.1
      have hnot00 : carry g (H - 3) = 0 → carry r (H - 2) = 1 := by
        intro hz
        rcases rows with a | a | a
        · exact a.2.2.2
        · have h := a.2.2.1
          omega
        · have h := a.2.2.1
          omega
      have pfx := three_map H h p hah (by omega) (fun i hi => hhp i (by omega))
      rw [hvals.1, hvals.2.1, hvals.2.2, hu] at pfx
      change [6,9,9] = [p 0,p 1,p 2] at pfx
      have pvals : p 0 = 6 ∧ p 1 = 9 ∧ p 2 = 9 := by simpa using pfx.symm
      have gfx := three_map H p g hap (by omega) (fun i hi => hpg i (by omega))
      rw [pvals.1, pvals.2.1, pvals.2.2, hv] at gfx
      change [13,9,9] = [g 0,g 1,g 2] at gfx
      have gvals : g 0 = 13 ∧ g 1 = 9 ∧ g 2 = 9 := by simpa using gfx.symm
      have hlow : carry h 3 = 0 := by
        change (h 2 + (h 1 + (h 0 + 0) / 10) / 10) / 10 = 0
        rw [hvals.1, hvals.2.1, hvals.2.2]
        rfl
      have plow : carry p 3 = 0 := by
        change (p 2 + (p 1 + (p 0 + 0) / 10) / 10) / 10 = 0
        rw [pvals.1, pvals.2.1, pvals.2.2]
        rfl
      have glow : carry g 3 = 1 := by
        change (g 2 + (g 1 + (g 0 + 0) / 10) / 10) / 10 = 1
        rw [gvals.1, gvals.2.1, gvals.2.2]
        rfl
      have hcut4 : carry h 4 = h 3 / 10 := by
        change (h 3 + carry h 3) / 10 = h 3 / 10
        rw [hlow, Nat.add_zero]
      have pcut4 : carry p 4 = p 3 / 10 := by
        change (p 3 + carry p 3) / 10 = p 3 / 10
        rw [plow, Nat.add_zero]
      have gcut4 : carry g 4 = (g 3 + 1) / 10 := by
        change (g 3 + carry g 3) / 10 = (g 3 + 1) / 10
        rw [glow]
      have idx4 : H - 1 - 3 = H - 4 := by omega
      have heq := next_column_no_overflow h H 3 (by omega) hah.2.2.2.1 hhout
      rw [hhp 3 (by omega), idx4, hlow, hcut4, hu] at heq
      have hb4 := carry_bounded h H hah.2.2.1 (H - 4) (by omega)
      have pmax : p 3 ≤ 15 := first_image_bound (h 3) (p 3) (carry h (H - 4)) hmax hb4 heq
      have peq := next_column_no_overflow p H 3 (by omega) hap.2.2.2.1 hpout
      rw [hpg 3 (by omega), idx4, plow, pcut4, hv] at peq
      have pb4 := carry_bounded p H hap.2.2.1 (H - 4) (by omega)
      have gmax : g 3 ≤ 11 := second_image_bound (p 3) (g 3) (carry p (H - 4)) pmax pb4 peq
      have gtransition := folded_carry_transition g H 3 (by omega) hag.2.2.2.1
      have gback : carry g (H - 3) =
          (g 3 + carry g (H - 4)) / 10 := by
        simpa only [idx4] using gtransition.2
      have idx3 : H - 1 - 2 = H - 3 := by omega
      have gtransition2 := folded_carry_transition g H 2 (by omega) hag.2.2.2.1
      have gback2 : carry g (H - 2) =
          (9 + carry g (H - 3)) / 10 := by
        simpa only [idx3, gvals.2.2] using gtransition2.2
      have re := next_column_overflow_interior g H 3 (by decide) (by omega)
        hag.2.2.2.1 hgout
      have idxUp : H - 3 + 1 = H - 2 := by omega
      change r 3 + 10 * (carry g 4 + carry g (H - 3 + 1)) =
        g 3 + g 2 + carry g 3 + carry g (H - 3) at re
      rw [idxUp, gvals.2.2, glow, gcut4, gback2] at re
      have rEquation :
          r 3 + 10 * ((g 3 + 1) / 10 + (9 + carry g (H - 3)) / 10) =
            g 3 + 10 + carry g (H - 3) := by
        simpa only [Nat.add_assoc] using re
      have idxR3 : H + 1 - 3 = H - 2 := by omega
      have idxR4 : H + 1 - 1 - 3 = H - 3 := by omega
      have rtransition := folded_carry_transition r (H + 1) 3 (by omega) har.2.2.2.1
      have rback : carry r (H - 2) = (r 3 + carry r (H - 3)) / 10 := by
        simpa only [idxR3, idxR4] using rtransition.2
      have wbound := carry_bounded g H hag.2.2.1 (H - 3) (by omega)
      have gammabound := carry_bounded g H hag.2.2.1 (H - 4) (by omega)
      have etabound := carry_bounded r (H + 1) har.2.2.1 (H - 3) (by omega)
      have rfx := three_map H g r hag (by omega) (fun _ _ => rfl)
      rw [gvals.1, gvals.2.1, gvals.2.2] at rfx
      have rlow : carry r 3 = 0 := by
        have bits : carry g (H - 3) = 0 ∨ carry g (H - 3) = 1 := by omega
        rcases bits with hw0 | hw1
        · have rf := rfx
          rw [hw0] at rf
          change [4,3,9] = [r 0,r 1,r 2] at rf
          have rv : r 0 = 4 ∧ r 1 = 3 ∧ r 2 = 9 := by simpa using rf.symm
          change (r 2 + (r 1 + (r 0 + 0) / 10) / 10) / 10 = 0
          rw [rv.1, rv.2.1, rv.2.2]
          rfl
        · have rf := rfx
          rw [hw1] at rf
          change [4,4,0] = [r 0,r 1,r 2] at rf
          have rv : r 0 = 4 ∧ r 1 = 4 ∧ r 2 = 0 := by simpa using rf.symm
          change (r 2 + (r 1 + (r 0 + 0) / 10) / 10) / 10 = 0
          rw [rv.1, rv.2.1, rv.2.2]
          rfl
      have guard3 := hguard 3 (by omega)
      rw [Direct196History100.sourceCoefficient_eq_next g H 3 hag.1
        (by omega) hag.2.2.2.1 hgout] at guard3
      change Direct196Nongrowth.LowGuard (r 3) (carry r 3) (carry r (H - 3)) at guard3
      rw [rlow] at guard3
      have refined := scalar_guard (g 3) (carry g (H - 3)) (carry r (H - 2))
        (carry g (H - 4)) (carry r (H - 3)) (r 3)
        gmax wbound gammabound etabound gback rEquation rback guard3 hnot00
      exact ⟨rfl, hmax, pmax, gmax, refined⟩

#print axioms Next349GuardPorts
#print axioms actual_349_fourth_bound
#print axioms next_guard_ports

end Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
