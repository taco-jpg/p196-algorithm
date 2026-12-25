import P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation

/-!
A first marker four cannot occupy the nearest remaining source-centre positions.
All three later nongrowth rows share their actual width and carry histories.
The E=4 branch reuses the accepted source-alternation centre witness.
No new finite table, orbit search, or actual196 membership assertion is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre

open DecimalDigits FoldedDecimal
open ZeroGapFourMarkerNextSevenEight (NextSevenEightSupport)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem middle_carry_stable (G : Nat) (hG : G ≤ 18) :
    (G+(G+1)/10)/10 = (G+1)/10 := by
  by_cases hsmall : G < 9
  · omega
  · omega

private theorem growth_middle_coupling
    (G E C c d o : Nat) (hG : G ≤ 18)
    (hc : c = (G+1)/10) (hd : d = (G+c)/10)
    (hem : E+10*(c+1) = G+14+1+d)
    (hcol : o+10*d = G+c) (hC : C = 2*o) :
    C+10 = 2*E := by
  have hdc : d = c := by
    calc
      d = (G+c)/10 := hd
      _ = (G+(G+1)/10)/10 := by rw [hc]
      _ = (G+1)/10 := middle_carry_stable G hG
      _ = c := hc.symm
  clear hG hc hd
  omega

private theorem nearest_growth_indices (W j : Nat) (hW : W = 2*j+4) :
    j+1 < W ∧ j+2 < W ∧ W-1-(j+2) = j+1 ∧
    W-(j+1) = j+3 ∧ W-(j+1)+1 = W-j ∧ W = 2*(j+2) := by
  omega

/-- The same even middle pair of g supplies the coupling at the actual
odd middle of its growth successor. -/
private theorem actual_nearest_growth_coupling
    (g : Nat → Nat) (W j : Nat) (ha : Admissible W g)
    (hW : W = 2*j+4) (hc : carry g W = 1)
    (hmarker : g j = 14)
    (hlo0 : carry g j = 0) (hhi : carry g (W-j) = 1) :
    nextColumns g W (j+2)+10 = 2*nextColumns g W (j+1) := by
  obtain ⟨hprev, hmid, hreflect, hback, hbackPrev, hWeven⟩ :=
    nearest_growth_indices W j hW
  have hpair : g (j+2) = g (j+1) := by
    simpa only [hreflect] using ha.2.2.2.1 (j+2) hmid
  have hlo : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    rw [hmarker, hlo0]
    decide
  have hcMid : carry g (j+2) = (g (j+1)+1)/10 := by
    change (g (j+1)+carry g (j+1))/10 = (g (j+1)+1)/10
    rw [hlo]
  have hdMid : carry g (j+3) = (g (j+1)+carry g (j+2))/10 := by
    change (g (j+2)+carry g (j+2))/10 =
      (g (j+1)+carry g (j+2))/10
    rw [hpair]
  have hraw := next_column_overflow_interior g W (j+1)
    (Nat.succ_pos j) hprev ha.2.2.2.1 hc
  rw [hbackPrev, hhi] at hraw
  have hem : nextColumns g W (j+1)+10*(carry g (j+2)+1) =
      g (j+1)+14+1+carry g (j+3) := by
    simpa only [Nat.add_sub_cancel, hback, hmarker, hlo] using hraw
  have hcol := column_equation g (j+2)
  change DecimalDigits.output g (j+2)+10*carry g (j+3) =
    g (j+2)+carry g (j+2) at hcol
  rw [hpair] at hcol
  have hcEven : carry g (2*(j+2)) = 1 := by
    simpa only [hWeven] using hc
  have hcentre : nextColumns g W (j+2) =
      2*DecimalDigits.output g (j+2) := by
    have hh := even_center_overflow g (j+2) hcEven
    simpa only [← hWeven, extended, if_pos hmid] using hh
  exact growth_middle_coupling (g (j+1))
    (nextColumns g W (j+1)) (nextColumns g W (j+2))
    (carry g (j+2)) (carry g (j+3)) (DecimalDigits.output g (j+2))
    (ha.2.2.1 (j+1) hprev) hcMid hdMid hem hcol hcentre

private theorem nearest_odd_indices (N j : Nat) (hN : N = 2*j+5) :
    j+2 < N ∧ N-(j+2) = j+3 ∧ N = 2*(j+2)+1 := by
  omega

private theorem centre_seven (C : Nat) (h : C+10 = 2*7) : C = 4 := by
  omega

private theorem centre_eight (C : Nat) (h : C+10 = 2*8) : C = 6 := by
  omega

/-- Only the correlated support of the same actual cut is consumed.
The global final bound is used at the literal middle column. -/
private theorem nearest_joint_support_impossible
    (e : Nat → Nat) (N j : Nat) (hN : N = 2*j+5)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hs : NextSevenEightSupport (e (j+1))
      (carry e (j+2))
      (carry (nextColumns e N) (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2)))
      (nextColumns e N (j+1))
      (nextColumns (nextColumns e N) N (j+1))
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)))
    (hcoupled : e (j+2)+10 = 2*e (j+1)) : False := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  change (∀ i, i < N → m i ≤ 9) at hsmall
  change NextSevenEightSupport (e (j+1))
    (carry e (j+2)) (carry h (j+2)) (carry k (j+2))
    (carry e (N-(j+2))) (carry h (N-(j+2))) (carry k (N-(j+2)))
    (h (j+1)) (k (j+1)) (m (j+1)) at hs
  obtain ⟨hmid, hcut, hNodd⟩ := nearest_odd_indices N j hN
  rw [hcut] at hs
  have hmidE : h (j+2) = 2*((e (j+2)+carry e (j+2))%10) := by
    have hh := odd_center_no_overflow e (j+2)
      (show carry e (2*(j+2)+1) = 0 by simpa only [hNodd] using hc0)
    change nextColumns e N (j+2) = _
    simpa only [hNodd] using hh
  have hmidH : k (j+2) = 2*((h (j+2)+carry h (j+2))%10) := by
    have hh := odd_center_no_overflow h (j+2)
      (show carry h (2*(j+2)+1) = 0 by simpa only [hNodd] using hcH)
    change nextColumns h N (j+2) = _
    simpa only [hNodd] using hh
  have hmidK : m (j+2) = 2*((k (j+2)+carry k (j+2))%10) := by
    have hh := odd_center_no_overflow k (j+2)
      (show carry k (2*(j+2)+1) = 0 by simpa only [hNodd] using hcK)
    change nextColumns k N (j+2) = _
    simpa only [hNodd] using hh
  obtain ⟨helo, hhlo, _, _, _, hcases⟩ := hs
  rcases hcases with hseven | height
  · obtain ⟨hE7, hbranches⟩ := hseven
    have hC4 : e (j+2) = 4 :=
      centre_seven (e (j+2)) (by simpa only [hE7] using hcoupled)
    have hecut0 : carry e (j+3) = 0 := by
      change (e (j+2)+carry e (j+2))/10 = 0
      rw [hC4, helo]
      decide
    rcases hbranches with hzero | hone
    · obtain ⟨_, _, hhcut1, _, _, _, _⟩ := hzero
      have hh8 : h (j+2) = 8 := by
        simpa only [hC4, helo] using hmidE
      have hhcut0 : carry h (j+3) = 0 := by
        change (h (j+2)+carry h (j+2))/10 = 0
        rw [hh8, hhlo]
        decide
      exact Nat.zero_ne_one (hhcut0.symm.trans hhcut1)
    · exact Nat.zero_ne_one (hecut0.symm.trans hone.1)
  · obtain ⟨hE8, hklo, _⟩ := height
    have hC6 : e (j+2) = 6 :=
      centre_eight (e (j+2)) (by simpa only [hE8] using hcoupled)
    have hh12 : h (j+2) = 12 := by
      simpa only [hC6, helo] using hmidE
    have hk6 : k (j+2) = 6 := by
      simpa only [hh12, hhlo] using hmidH
    have hm14 : m (j+2) = 14 := by
      simpa only [hk6, hklo] using hmidK
    have hbad : (14 : Nat) ≤ 9 := by
      simpa only [hm14] using hsmall (j+2) hmid
    exact (by decide : ¬ (14 : Nat) ≤ 9) hbad

private theorem prefix_small_index (i : Nat) (hi : ¬ 4 ≤ i) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  omega

private theorem prefix_at_least_nine
    (q : Nat → Nat) (j : Nat)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (i : Nat) (hi : i < j) : 9 ≤ q i := by
  by_cases hi4 : 4 ≤ i
  · simpa only [hpre i hi4 hi] using (Nat.le_refl 9)
  · rcases prefix_small_index i hi4 with rfl | rfl | rfl | rfl
    · simpa only [h0] using (Nat.le_refl 9)
    · simpa only [h1] using (Nat.le_refl 9)
    · simpa only [h2] using (by decide : (9 : Nat) ≤ 10)
    · simpa only [h3] using (Nat.le_refl 9)

private theorem reflected_marker_is_earlier
    (L j : Nat) (hj : j < L) (hn : ¬ 2*j+1 ≤ L) :
    L-1-j < j := by
  omega

private theorem source_marker_left
    (q : Nat → Nat) (L j : Nat)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hj : j < L) (hfour : q j = 4) :
    2*j+1 ≤ L := by
  by_cases hleft : 2*j+1 ≤ L
  · exact hleft
  · have hr : L-1-j < j := reflected_marker_is_earlier L j hj hleft
    have hsym := hs j hj
    have h9 := prefix_at_least_nine q j h0 h1 h2 h3 hpre (L-1-j) hr
    have hbad : (9 : Nat) ≤ 4 := by
      simpa only [← hsym, hfour] using h9
    exact False.elim ((by decide : ¬ (9 : Nat) ≤ 4) hbad)

private theorem accepted_neighbour_avoids_four_nine
    (A : Nat)
    (hA : A = 5 ∨ A = 7 ∨ A = 8 ∨ A = 14 ∨ A = 16 ∨ A = 17) :
    A ≠ 4 ∧ A ≠ 9 := by
  omega

private theorem two_small_widths
    (L j : Nat) (hleft : 2*j+1 ≤ L) (hn : ¬ 2*j+3 ≤ L) :
    L = 2*j+1 ∨ L = 2*j+2 := by
  omega

private theorem small_odd_source_indices
    (L j : Nat) (hj : 6 ≤ j) (hL : L = 2*j+1) :
    j+1 < L ∧ L-1-(j+1) = j-1 ∧ 4 ≤ j-1 ∧ j-1 < j := by
  omega

private theorem small_even_source_index
    (L j : Nat) (hL : L = 2*j+2) :
    L-1-j = j+1 := by
  omega

/-- The two smaller source centres conflict with the already accepted
source-neighbour list. This introduces no new coefficient classification. -/
private theorem source_before_nearest_width
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4)
    (hA : q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
      q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17) :
    2*j+3 ≤ L := by
  have hleft := source_marker_left q L j ha.2.2.2.1
    h0 h1 h2 h3 hpre hj hfour
  obtain ⟨hne4, hne9⟩ := accepted_neighbour_avoids_four_nine (q (j+1)) hA
  by_cases hbound : 2*j+3 ≤ L
  · exact hbound
  · rcases two_small_widths L j hleft hbound with hodd | heven
    · obtain ⟨hnext, hreflect, hprevlo, hprevhi⟩ :=
        small_odd_source_indices L j hj0 hodd
      have hA9 : q (j+1) = 9 := by
        calc
          q (j+1) = q (L-1-(j+1)) := ha.2.2.2.1 (j+1) hnext
          _ = q (j-1) := congrArg q hreflect
          _ = 9 := hpre (j-1) hprevlo hprevhi
      exact False.elim (hne9 hA9)
    · have hreflect := small_even_source_index L j heven
      have hsym := ha.2.2.2.1 j hj
      rw [hreflect, hfour] at hsym
      exact False.elim (hne4 hsym.symm)

private theorem accepted_exit_width_bound
    (L j v : Nat) (hv : j+2 ≤ v) (hL : 2*v ≤ L) :
    2*j+4 ≤ L := by
  omega

private theorem nearest_width_if_not_bound
    (L j : Nat) (hlo : 2*j+3 ≤ L) (hn : ¬ 2*j+4 ≤ L) :
    L = 2*j+3 := by
  omega

private theorem nearest_successor_widths
    (L W N j : Nat) (hW : W = L+1) (hN : N = L+2)
    (hL : L = 2*j+3) :
    W = 2*j+4 ∧ N = 2*j+5 := by
  omega

/-- Under the same complete two-growth / three-nongrowth history,
a first marker four has at least the stated source-centre margin.
All source-neighbour alternatives remain included. -/
theorem physical_four_marker_centre_bound
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    2*j+4 ≤ L := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → 2*j+4 ≤ L
  intro hc0 hc1 hc2 hsmall
  have hneighbours :=
    ZeroGapMarkerNeighbourRestrictions.physical_nonempty_marker_neighbour_restrictions
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hc0 hc1 hc2 hsmall
  have hAE :
      (q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
        q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17) ∧
      (e (j+1) = 4 ∨ e (j+1) = 7 ∨ e (j+1) = 8) := by
    rcases hneighbours with hfourCase | hsevenCase
    · exact hfourCase.2
    · exact False.elim ((by decide : ¬ (4 : Nat) = 7)
        (hfour.symm.trans hsevenCase.1))
  obtain ⟨hA, hE⟩ := hAE
  rcases hE with hEfour | hEsevenEight
  · obtain ⟨v, hv, hvL, _⟩ :=
      ZeroGapMarkerState21SourceAlternation.physical_four_marker_source_centre_exit
        q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
    exact accepted_exit_width_bound L j v hv hvL
  · have hjL : j < L := Nat.lt_of_lt_of_le hj (Nat.sub_le L 4)
    have hmin := source_before_nearest_width q L j ha h0 h1 h2 h3
      hj0 hjL hpre hfour hA
    by_cases hbound : 2*j+4 ≤ L
    · exact hbound
    · have hLcentre : L = 2*j+3 := nearest_width_if_not_bound L j hmin hbound
      have hj4 : 4 ≤ j := Nat.le_trans (by decide : (4 : Nat) ≤ 6) hj0
      have hj5 : 5 ≤ j := Nat.le_trans (by decide : (5 : Nat) ≤ 6) hj0
      obtain ⟨_, hW, _, hcg, hN, gports, _⟩ :=
        ZeroGapMarkerSecondGrowth.first_marker_two_step_output
          q L j ha h0 h1 h2 h3 hj5 hj hx hpre
      change W = L+1 at hW
      change carry g W = 1 at hcg
      change N = L+2 at hN
      change (∀ i, 4 ≤ i → i ≤ j →
        carry g i = 0 ∧ carry g (W-i) = 1) at gports
      obtain ⟨hWcentre, hNcentre⟩ :=
        nearest_successor_widths L W N j hW hN hLcentre
      obtain ⟨_, _, hgj⟩ :=
        ZeroGapMarkerOutput.first_marker_output_strip
          q L j ha h0 h1 h2 h3 hj4 hj hx hpre
      change g j = q j+10 at hgj
      have hgj14 : g j = 14 := by simpa only [hfour] using hgj
      have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
      have hgp := gports j hj4 (Nat.le_refl j)
      have hcoupled := actual_nearest_growth_coupling g W j ga
        hWcentre hcg hgj14 hgp.1 hgp.2
      change e (j+2)+10 = 2*e (j+1) at hcoupled
      obtain ⟨_, _, _, _, hsupport⟩ :=
        ZeroGapFourMarkerNextSevenEight.physical_four_marker_next_seven_eight
          q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
          hc0 hc1 hc2 hsmall hEsevenEight
      exact False.elim (nearest_joint_support_impossible e N j hNcentre
        hc0 hc1 hc2 hsmall hsupport hcoupled)

#print axioms physical_four_marker_centre_bound

end P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre
