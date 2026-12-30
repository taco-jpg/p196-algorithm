import P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

/-!
SOURCE_ONLY_UNCOMPILED. Column4 of the complete original SourceGuard.
Both surviving column3 port cases remain present. All four next inner
ports are carries of the SAME retained rows; no port is selected freely.
The result excludes five fourth coefficients only inside the upper-port
case, and records the exact nine-band continuation in the lower-port case.
No lookup, enumeration, new ancestry layer, or head13 exclusion is used.
-/
namespace Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

set_option autoImplicit false
set_option Elab.async false

def FourthGuardCases (P : Nat) (g : Nat → Nat) : Prop :=
  (carry g (P - 3) = 0 ∧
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
      (g 4 + g 3 ≤ 22 ∨ 27 ≤ g 4 + g 3))))

def Third349CarryCases (H P : Nat) (h p g : Nat → Nat) : Prop :=
  ((h 3 = 9 ∨ h 3 = 14) ∧
    carry h (H - 4) = 1 ∧ carry p (P - 4) = 1 ∧ p 3 = 9 ∧ g 3 = 9) ∨
  (h 3 = 15 ∧ p 3 = 10 + carry h (H - 4) ∧
    g 3 = 2 * carry h (H - 4) + carry p (P - 4)) ∨
  (h 3 = 16 ∧ carry h (H - 4) = 0 ∧ carry p (P - 4) = 0 ∧
    p 3 = 12 ∧ g 3 = 4) ∨
  (h 3 = 17 ∧
    ((carry h (H - 4) = 0 ∧ carry p (P - 4) = 1 ∧ p 3 = 14 ∧ g 3 = 9) ∨
     (carry h (H - 4) = 1 ∧ p 3 = 15 ∧ g 3 = 10 + carry p (P - 4))))

def Next349FourthData (H P : Nat) (h p g : Nat → Nat) : Prop :=
  Next349GuardPorts H P h p g ∧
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
  FourthGuardCases P g

private theorem scalar_backward_third
    (a b c alpha beta : Nat)
    (ha : a ≤ 17) (halpha : alpha ≤ 1) (hbeta : beta ≤ 1)
    (heq : b + 10 * (a / 10 + 1) = 2 * a + alpha)
    (peq : c + 10 * (b / 10 + 1) = 2 * b + beta)
    (hback : 1 = (a + alpha) / 10)
    (pback : 1 = (b + beta) / 10)
    (hgap : c ≤ 4 ∨ 9 ≤ c) :
    ((a = 9 ∨ a = 14) ∧ alpha = 1 ∧ beta = 1 ∧ b = 9 ∧ c = 9) ∨
    (a = 15 ∧ b = 10 + alpha ∧ c = 2 * alpha + beta) ∨
    (a = 16 ∧ alpha = 0 ∧ beta = 0 ∧ b = 12 ∧ c = 4) ∨
    (a = 17 ∧
      ((alpha = 0 ∧ beta = 1 ∧ b = 14 ∧ c = 9) ∨
       (alpha = 1 ∧ b = 15 ∧ c = 10 + beta))) := by
  have choices : a = 9 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 := by
    rcases hgap with low | high <;> omega
  rcases choices with h9 | h14 | h15 | h16 | h17
  · exact Or.inl ⟨Or.inl h9, by omega, by omega, by omega, by omega⟩
  · exact Or.inl ⟨Or.inr h14, by omega, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h15, by omega, by omega⟩)
  · have facts : alpha = 0 ∧ beta = 0 ∧ b = 12 ∧ c = 4 := by
      rcases hgap with low | high
      all_goals
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    exact Or.inr (Or.inr (Or.inl ⟨h16, facts⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨h17, ?_⟩))
    have modes : alpha = 0 ∨ alpha = 1 := by omega
    rcases modes with hz | ho
    · have facts : beta = 1 ∧ b = 14 ∧ c = 9 := by
        rcases hgap with low | high
        all_goals
          refine ⟨?_, ?_, ?_⟩ <;> omega
      exact Or.inl ⟨hz, facts⟩
    · exact Or.inr ⟨ho, by omega, by omega⟩

private theorem scalar_fourth
    (x y w z gamma delta c eta r3 r4 : Nat)
    (hx : x ≤ 11) (hy : y ≤ 18)
    (hgamma : gamma ≤ 1) (hdelta : delta ≤ 1)
    (hc : c ≤ 1) (heta : eta ≤ 1)
    (hprevious :
      (w = 0 ∧ z = 1 ∧ (x ≤ 4 ∨ x = 9)) ∨
      (w = 1 ∧ z = 0 ∧ 9 ≤ x ∧ x ≤ 11))
    (hback3 : w = (x + gamma) / 10)
    (hrow3 : r3 + 10 * ((x + 1) / 10 + (9 + w) / 10) = x + 10 + w)
    (hrback3 : z = (r3 + delta) / 10)
    (hback4 : gamma = (y + c) / 10)
    (hrow4 : r4 + 10 * ((y + (x + 1) / 10) / 10 + w) =
      y + x + (x + 1) / 10 + gamma)
    (hguard : LowGuard r4 (r3 / 10) eta) :
    (w = 0 ∧ z = 1 ∧
      ((x ≤ 4 ∧ LowSource (y % 10 + x + gamma) ∧
        ((y % 10 + x + gamma = 4 ∨ y % 10 + x + gamma = 14) → eta = 0)) ∨
       (x = 9 ∧ gamma = 0 ∧ delta = 1 ∧
        (y ≤ 4 ∨ (y = 9 ∧ c = 0 ∧ eta = 1))))) ∨
    (w = 1 ∧ z = 0 ∧ 9 ≤ x ∧ x ≤ 11 ∧
      ((gamma = 0 ∧ 10 ≤ x ∧ y ≤ 9 ∧ (y + x ≤ 13 ∨ 18 ≤ y + x)) ∨
       (gamma = 1 ∧ 9 ≤ y ∧ y ≤ 18 ∧ (y + x ≤ 22 ∨ 27 ≤ y + x)))) := by
  rcases hprevious with low | high
  · rcases low with ⟨hw, hz, hsmall | hnine⟩
    · have hr3 : r3 / 10 = 1 := by omega
      have hm := Nat.mod_add_div y 10
      have hR : r4 = y % 10 + x + gamma := by omega
      have hbound : r4 ≤ 14 := by omega
      have hguard' := hguard
      rw [hr3] at hguard'
      have alphabet : LowSource r4 := by
        unfold LowGuard at hguard'
        unfold LowSource
        rcases hguard' with a | a <;> omega
      have endpoint : (r4 = 4 ∨ r4 = 14) → eta = 0 := by
        intro htop
        unfold LowGuard at hguard'
        rcases htop with hfour | hfourteen <;>
          rcases hguard' with a | a <;> omega
      refine Or.inl ⟨hw, hz, Or.inl ⟨hsmall, ?_, ?_⟩⟩
      · simpa only [hR] using alphabet
      · simpa only [hR] using endpoint
    · have hg0 : gamma = 0 := by omega
      have hd1 : delta = 1 := by omega
      have hr0 : r3 / 10 = 0 := by omega
      have hy9 : y ≤ 9 := by omega
      have hchoices : y ≤ 4 ∨ (y = 9 ∧ c = 0 ∧ eta = 1) := by
        unfold LowGuard at hguard
        rcases hguard with a | a <;> omega
      exact Or.inl ⟨hw, hz, Or.inr ⟨hnine, hg0, hd1, hchoices⟩⟩
  · rcases high with ⟨hw, hz, hx9, hx11⟩
    have hr0 : r3 / 10 = 0 := by omega
    have modes : gamma = 0 ∨ gamma = 1 := by omega
    refine Or.inr ⟨hw, hz, hx9, hx11, ?_⟩
    rcases modes with hg0 | hg1
    · have hx10 : 10 ≤ x := by omega
      have hy9 : y ≤ 9 := by omega
      have range : y + x ≤ 13 ∨ 18 ≤ y + x := by
        unfold LowGuard at hguard
        rcases hguard with a | a <;> omega
      exact Or.inl ⟨hg0, hx10, hy9, range⟩
    · have hy9 : 9 ≤ y := by omega
      have range : y + x ≤ 22 ∨ 27 ≤ y + x := by
        unfold LowGuard at hguard
        rcases hguard with a | a <;> omega
      exact Or.inr ⟨hg1, hy9, hy, range⟩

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

/-- The two complete nongrowing maps and the complete overflowing map
supply column4 with all four shared next inner ports. SourceGuard is
used at4, with the SAME later row at both carry positions. -/
theorem next_guard_fourth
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
  have hvals : h 0 = 3 ∧ h 1 = 4 ∧ h 2 = 9 := by
    change [h 0, h 1, h 2] = [3,4,9] at hprefix
    simpa using hprefix
  have hPH : P = H := hports.1
  subst P
  have hc := hpr.1
  rcases hc with
    ⟨_hH3, hah, hap, hag, _hwidth, hhout, hh0, _hhback, hhp,
      hpout, _hp0, _hpback, hpg, hgout, _hrout, _hsout, hguard⟩
  cases growing with
  | true =>
      have hh15 : h 0 = 15 := hh0
      have hh3 : h 0 = 3 := hvals.1
      omega
  | false =>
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
      have rfx := three_map H g r hag (by omega) (fun _ _ => rfl)
      rw [gvals.1, gvals.2.1, gvals.2.2] at rfx
      have wbound := carry_bounded g H hag.2.2.1 (H - 3) (by omega)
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
      have rcut4 : carry r 4 = r 3 / 10 := by
        change (r 3 + carry r 3) / 10 = r 3 / 10
        rw [rlow, Nat.add_zero]
      have idx5 : H - 1 - 4 = H - 5 := by omega
      have idx4 : H - 1 - 3 = H - 4 := by omega
      have idx3 : H - 1 - 2 = H - 3 := by omega
      have idxUp4 : H - 4 + 1 = H - 3 := by omega
      have idxUp3 : H - 3 + 1 = H - 2 := by omega
      have idxR4 : H + 1 - 4 = H - 3 := by omega
      have idxR5 : H + 1 - 1 - 4 = H - 4 := by omega
      have idxR3 : H + 1 - 3 = H - 2 := by omega
      have idxRIn3 : H + 1 - 1 - 3 = H - 3 := by omega
      have hbackThird : 1 = (h 3 + carry h (H - 4)) / 10 := by
        have tr := folded_carry_transition h H 3 (by omega) hah.2.2.2.1
        simpa only [idx4, hu] using tr.2
      have pbackThird : 1 = (p 3 + carry p (H - 4)) / 10 := by
        have tr := folded_carry_transition p H 3 (by omega) hap.2.2.2.1
        simpa only [idx4, hv] using tr.2
      have ht3 := next_column_no_overflow h H 3 (by omega) hah.2.2.2.1 hhout
      rw [hhp 3 (by omega), idx4, hlow, hcut4, hu] at ht3
      have equationH3 :
          p 3 + 10 * (h 3 / 10 + 1) = 2 * h 3 + carry h (H - 4) := by
        simpa only [Nat.add_zero] using ht3
      have pt3 := next_column_no_overflow p H 3 (by omega) hap.2.2.2.1 hpout
      rw [hpg 3 (by omega), idx4, plow, pcut4, hv] at pt3
      have equationP3 :
          g 3 + 10 * (p 3 / 10 + 1) = 2 * p 3 + carry p (H - 4) := by
        simpa only [Nat.add_zero] using pt3
      have hgap : g 3 ≤ 4 ∨ 9 ≤ g 3 := by
        rcases hports.2.2.2.2 with low | high
        · rcases low.2.2 with small | nine
          · exact Or.inl small
          · exact Or.inr (by omega)
        · exact Or.inr high.2.2.1
      have hb4 := carry_bounded h H hah.2.2.1 (H - 4) (by omega)
      have pb4 := carry_bounded p H hap.2.2.1 (H - 4) (by omega)
      have thirdCases : Third349CarryCases H H h p g :=
        scalar_backward_third (h 3) (p 3) (g 3)
          (carry h (H - 4)) (carry p (H - 4))
          hports.2.1 hb4 pb4 equationH3 equationP3 hbackThird pbackThird hgap
      have heq := next_column_no_overflow h H 4 (by omega) hah.2.2.2.1 hhout
      rw [hhp 4 (by omega), idx5] at heq
      have peq := next_column_no_overflow p H 4 (by omega) hap.2.2.2.1 hpout
      rw [hpg 4 (by omega), idx5] at peq
      have geq := next_column_overflow_interior g H 4 (by decide) (by omega)
        hag.2.2.2.1 hgout
      change r 4 + 10 * (carry g 5 + carry g (H - 4 + 1)) =
        g 4 + g 3 + carry g 4 + carry g (H - 4) at geq
      rw [idxUp4] at geq
      have hback4 : carry h (H - 4) = (h 4 + carry h (H - 5)) / 10 := by
        have tr := folded_carry_transition h H 4 (by omega) hah.2.2.2.1
        simpa only [idx5] using tr.2
      have pback4 : carry p (H - 4) = (p 4 + carry p (H - 5)) / 10 := by
        have tr := folded_carry_transition p H 4 (by omega) hap.2.2.2.1
        simpa only [idx5] using tr.2
      have gback4 : carry g (H - 4) = (g 4 + carry g (H - 5)) / 10 := by
        have tr := folded_carry_transition g H 4 (by omega) hag.2.2.2.1
        simpa only [idx5] using tr.2
      have rback4 : carry r (H - 3) = (r 4 + carry r (H - 4)) / 10 := by
        have tr := folded_carry_transition r (H + 1) 4 (by omega) har.2.2.2.1
        simpa only [idxR4, idxR5] using tr.2
      have gback3 : carry g (H - 3) = (g 3 + carry g (H - 4)) / 10 := by
        have tr := folded_carry_transition g H 3 (by omega) hag.2.2.2.1
        simpa only [idx4] using tr.2
      have gback2 : carry g (H - 2) = (9 + carry g (H - 3)) / 10 := by
        have tr := folded_carry_transition g H 2 (by omega) hag.2.2.2.1
        simpa only [idx3, gvals.2.2] using tr.2
      have rback3 : carry r (H - 2) = (r 3 + carry r (H - 3)) / 10 := by
        have tr := folded_carry_transition r (H + 1) 3 (by omega) har.2.2.2.1
        simpa only [idxR3, idxRIn3] using tr.2
      have geq3 := next_column_overflow_interior g H 3 (by decide) (by omega)
        hag.2.2.2.1 hgout
      change r 3 + 10 * (carry g 4 + carry g (H - 3 + 1)) =
        g 3 + g 2 + carry g 3 + carry g (H - 3) at geq3
      rw [idxUp3, gvals.2.2, glow, gcut4, gback2] at geq3
      have equation3 :
          r 3 + 10 * ((g 3 + 1) / 10 + (9 + carry g (H - 3)) / 10) =
            g 3 + 10 + carry g (H - 3) := by
        simpa only [Nat.add_assoc] using geq3
      have gcut5 : carry g 5 = (g 4 + (g 3 + 1) / 10) / 10 := by
        change (g 4 + carry g 4) / 10 = (g 4 + (g 3 + 1) / 10) / 10
        rw [gcut4]
      have equation4 :
          r 4 + 10 * ((g 4 + (g 3 + 1) / 10) / 10 + carry g (H - 3)) =
            g 4 + g 3 + (g 3 + 1) / 10 + carry g (H - 4) := by
        simpa only [gcut4, gcut5] using geq
      have guard4 := hguard 4 (by omega)
      rw [Direct196History100.sourceCoefficient_eq_next g H 4 hag.1
        (by omega) hag.2.2.2.1 hgout] at guard4
      change LowGuard (r 4) (carry r 4) (carry r (H - 4)) at guard4
      have guard4' : LowGuard (r 4) (r 3 / 10) (carry r (H - 4)) := by
        simpa only [rcut4] using guard4
      have gb4 := carry_bounded g H hag.2.2.1 (H - 4) (by omega)
      have gb5 := carry_bounded g H hag.2.2.1 (H - 5) (by omega)
      have rb4 := carry_bounded r (H + 1) har.2.2.1 (H - 3) (by omega)
      have rb5 := carry_bounded r (H + 1) har.2.2.1 (H - 4) (by omega)
      have gy4 : g 4 ≤ 18 := hag.2.2.1 4 (by omega)
      have refined := scalar_fourth
        (g 3) (g 4) (carry g (H - 3)) (carry r (H - 2))
        (carry g (H - 4)) (carry r (H - 3))
        (carry g (H - 5)) (carry r (H - 4)) (r 3) (r 4)
        hports.2.2.2.1 gy4 gb4 rb4 gb5 rb5 hports.2.2.2.2
        gback3 equation3 rback3 gback4 equation4 guard4'
      exact ⟨hports, thirdCases, hH5, hcut4, pcut4, gcut4, rcut4,
        heq, peq, geq, hback4, pback4, gback4, rback4, guard4, refined⟩

/-- This restriction is conditional on the retained upper reflected port.
The lower-port case and the whole head13 branch are not excluded. -/
theorem upper_port_excludes_fourth
    (P : Nat) (g : Nat → Nat)
    (hcases : FourthGuardCases P g)
    (hupper : carry g (P - 3) = 1) :
    g 4 ≠ 4 ∧ g 4 ≠ 5 ∧ g 4 ≠ 6 ∧ g 4 ≠ 14 ∧ g 4 ≠ 15 := by
  rcases hcases with low | high
  · have hzero := low.1
    omega
  · rcases high with ⟨_hw, _hz, hlo, hhi, low | high⟩
    · rcases low with ⟨_hg, hx10, _hy, range⟩
      rcases range with a | a
      all_goals
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rcases high with ⟨_hg, hy9, _hy18, range⟩
      rcases range with a | a
      all_goals
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms FourthGuardCases
#print axioms Third349CarryCases
#print axioms Next349FourthData
#print axioms next_guard_fourth
#print axioms upper_port_excludes_fourth

end Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
