import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre

/-!
Pull the already classified even-source boundary back through the actual
original growth. The central q carries are stable, and the two shortest
remaining even boundaries are impossible. Every parent witness is retained.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback

open DecimalDigits FoldedDecimal
open ZeroGapFourMarkerNextSevenEight ZeroGapSevenEightNextNine
open ZeroGapSevenEightNineStrip ZeroGapSevenEightSourceEntranceLift
open ZeroGapSevenEightGrowthNineStrip ZeroGapSevenEightEvenSourceCentre

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Necessary original-source centre information, with the complete-value
nondivisibility premise confined to its final conditional. -/
def OriginalSourceCentreData (q : Nat → Nat) (L j v : Nat) : Prop :=
  carry q (v+1) = carry q v ∧
  q v = nextColumns q L v / 2 + 9*carry q v ∧
  j+4 ≤ v ∧
  (¬ 3 ∣ value q L →
    q v = 2 ∨ q v = 4 ∨ q v = 7 ∨ q v = 8 ∨
    q v = 11 ∨ q v = 13 ∨ q v = 16 ∨ q v = 17) ∧
  j+5 ≤ v

private theorem even_source_indices (L v : Nat)
    (hv : 0 < v) (hL : L = 2*v) :
    v < L ∧ v-1 < L ∧ v-1+1 = v ∧ L-1-v = v-1 ∧ v < 2*v := by
  omega

private theorem actual_centre_reflection
    (q : Nat → Nat) (L v : Nat) (ha : Admissible L q)
    (hv : 0 < v) (hL : L = 2*v) :
    q v = q (v-1) := by
  obtain ⟨hvL, _, _, hmirror, _⟩ := even_source_indices L v hv hL
  simpa only [hmirror] using ha.2.2.2.1 v hvL

private theorem binary_centre_carry_stable (B a : Nat)
    (hB : B ≤ 18) (ha : a ≤ 1) :
    (B+(B+a)/10)/10 = (B+a)/10 := by
  have hcases : (B+a)/10 = 0 ∨ (B+a)/10 = 1 := by omega
  rcases hcases with hzero | hone
  · rw [hzero]
    omega
  · rw [hone]
    omega

private theorem central_source_coefficient (B G o d : Nat)
    (hG : G = 2*o) (hcolumn : o+10*d = B+d) :
    B = G/2+9*d := by
  omega

/-- The actual equal original centre pair fixes its two central carries.
The first growth centre records the original centre coefficient modulo9,
with its actual carry retained exactly. -/
theorem physical_even_source_centre_pair
    (q : Nat → Nat) (L v : Nat) (ha : Admissible L q)
    (hc : carry q L = 1) (hv : 0 < v) (hL : L = 2*v) :
    carry q (v+1) = carry q v ∧
      q v = nextColumns q L v / 2 + 9*carry q v := by
  obtain ⟨hvL, hprevL, hsucc, _, hvDouble⟩ := even_source_indices L v hv hL
  have hsym := actual_centre_reflection q L v ha hv hL
  have hlow : carry q v = (q v+carry q (v-1))/10 := by
    have h := (folded_carry_transition q L (v-1) hprevL ha.2.2.2.1).1
    rw [hsucc, ← hsym] at h
    exact h
  have hbit := carry_bounded q L ha.2.2.1 (v-1) (Nat.le_of_lt hprevL)
  have hstable : carry q (v+1) = carry q v := by
    calc
      carry q (v+1) = (q v+carry q v)/10 := rfl
      _ = (q v+(q v+carry q (v-1))/10)/10 := by rw [hlow]
      _ = (q v+carry q (v-1))/10 :=
        binary_centre_carry_stable (q v) (carry q (v-1)) (ha.2.2.1 v hvL) hbit
      _ = carry q v := hlow.symm
  have hcDouble : carry q (2*v) = 1 := by simpa only [hL] using hc
  have hcentre : nextColumns q L v = 2*DecimalDigits.output q v := by
    simpa only [hL, extended, hvDouble, if_pos] using even_center_overflow q v hcDouble
  have hcolumn : DecimalDigits.output q v+10*carry q v = q v+carry q v := by
    simpa only [hstable] using column_equation q v
  exact ⟨hstable, central_source_coefficient (q v) (nextColumns q L v)
    (DecimalDigits.output q v) (carry q v) hcentre hcolumn⟩

private theorem positive_exit (j v : Nat) (h : j+2 < v) : 0 < v := by
  omega

private theorem spacing_after_shortest (j v : Nat)
    (h : j+2 < v) (hne : v ≠ j+3) : j+4 ≤ v := by
  omega

private theorem shortest_indices (j v : Nat) (h : v = j+3) :
    v-1 = j+2 ∧ j+3 = v := by
  omega

private theorem seven_growth_centres (F delta a E G : Nat)
    (hF : F = 7) (h : EvenSourceCentreLift F delta a E G) :
    G = 8 ∨ G = 12 ∨ G = 14 ∨ G = 16 := by
  unfold EvenSourceCentreLift at h
  omega

private theorem eight_growth_centres (F delta a E G : Nat)
    (hF : F = 8) (h : EvenSourceCentreLift F delta a E G) :
    G = 4 ∨ G = 6 ∨ G = 16 ∨ G = 18 := by
  unfold EvenSourceCentreLift at h
  omega

private theorem seven_short_contradiction (B G d : Nat)
    (hB : B = 0 ∨ B = 9 ∨ B = 18)
    (hG : G = 8 ∨ G = 12 ∨ G = 14 ∨ G = 16)
    (hd : d ≤ 1) (hpair : B = G/2+9*d) : False := by
  have hdcases : d = 0 ∨ d = 1 := by omega
  rcases hG with h8 | h12 | h14 | h16 <;>
    rcases hdcases with hd0 | hd1 <;> omega

private theorem eight_short_contradiction (B G d : Nat)
    (hB : B = 7+9*d)
    (hG : G = 4 ∨ G = 6 ∨ G = 16 ∨ G = 18)
    (hpair : B = G/2+9*d) : False := by
  rcases hG with h4 | h6 | h16 | h18 <;> omega

private theorem shortest_boundary_contradiction
    (F A B G0 V p t r D R delta a E G d : Nat)
    (hsource : SourceEntranceSupport F A B G0 V p t r D R)
    (hlift : EvenSourceCentreLift F delta a E G)
    (ht : t = d) (hd : d ≤ 1) (hpair : B = G/2+9*d) : False := by
  rcases hsource.2.2 with hseven | height
  · obtain ⟨hF, _, _, _, _, _, hB, _⟩ := hseven
    exact seven_short_contradiction B G d hB
      (seven_growth_centres F delta a E G hF hlift) hd hpair
  · obtain ⟨hF, _, _, _, _, _, hB, _⟩ := height
    have hB' : B = 7+9*d := by simpa only [ht] using hB
    exact eight_short_contradiction B G d hB'
      (eight_growth_centres F delta a E G hF hlift) hpair

private theorem non_three_growth_centres (F delta a E G : Nat)
    (hlift : EvenSourceCentreLift F delta a E G)
    (hallowed : (F = 7 ∧ (E = 12 ∨ E = 14 ∨ E = 15)) ∨
      (F = 8 ∧ E = 10)) :
    G = 4 ∨ G = 8 ∨ G = 14 ∨ G = 16 := by
  unfold EvenSourceCentreLift at hlift
  omega

private theorem centre_coefficient_cases (B G d : Nat)
    (hG : G = 4 ∨ G = 8 ∨ G = 14 ∨ G = 16)
    (hd : d ≤ 1) (hpair : B = G/2+9*d) :
    B = 2 ∨ B = 4 ∨ B = 7 ∨ B = 8 ∨
      B = 11 ∨ B = 13 ∨ B = 16 ∨ B = 17 := by
  have hdcases : d = 0 ∨ d = 1 := by omega
  rcases hG with h4 | h8 | h14 | h16 <;>
    rcases hdcases with hd0 | hd1 <;> omega


private theorem spacing_after_second (j v : Nat)
    (h : j+4 ≤ v) (hne : v ≠ j+4) : j+5 ≤ v := by
  omega

private theorem second_source_indices (L j v : Nat)
    (hL : L = 2*v) (hshort : v = j+4) :
    0 < v-1 ∧ v-1 < L ∧ v-1+1 = v ∧
    L-(v-1) = v+1 ∧ L-(v-1)+1 = v+2 ∧
    (v-1)-1 = j+2 ∧ v-1 = j+3 ∧ L-(j+2) = v+2 := by
  omega

private theorem second_strip_indices (W j v : Nat)
    (hW : W = 2*v+1) (hshort : v = j+4) :
    1 ≤ j+2 ∧ j+2 < v ∧ v ≤ W ∧
    j+2-1 ≤ v-1 ∧ v-1 < v ∧ j+2-1 = j+1 := by
  omega

private theorem second_last_phase (r j v : Nat) (hshort : v = j+4) :
    growthStripResidue r (j+2) (v-1) = r := by
  have hphase : (v-1-(j+2-1))%2 = 0 := by omega
  simp only [growthStripResidue, hphase, if_pos]

private theorem entrance_seed_data
    (F A B G V p t r D R : Nat)
    (h : SourceEntranceSupport F A B G V p t r D R) :
    (F-5 = 2 ∨ F-5 = 3) ∧ G = (F-5)+9 := by
  rcases h.2.2 with hseven | height
  · have hF := hseven.1
    have hG := hseven.2.2.2.1
    constructor <;> omega
  · have hF := height.1
    have hG := height.2.2.2.1
    constructor <;> omega

private theorem previous_source_reduce (Y C B G c T : Nat)
    (hpair : C = G/2+9*c)
    (hraw : Y+10*(c+T) = C+B+T+c) :
    Y+9*T = G/2+B := by
  omega

private theorem seven_second_growth_centre (F delta E G : Nat)
    (hF : F = 7)
    (h : EvenSourceCentreLift F delta (F-5) E G) : G = 8 := by
  unfold EvenSourceCentreLift at h
  omega

private theorem eight_second_growth_centres (F delta E G : Nat)
    (hF : F = 8)
    (h : EvenSourceCentreLift F delta (F-5) E G) :
    G = 16 ∨ G = 18 := by
  unfold EvenSourceCentreLift at h
  omega

private theorem seven_second_contradiction (Y G B T D k : Nat)
    (hG : G = 8) (hB : B = 9*(D+T))
    (hsource : Y+9*T = G/2+B) (hstrip : Y = 2+9*k) : False := by
  omega

private theorem eight_second_contradiction (Y G B T k : Nat)
    (hG : G = 16 ∨ G = 18) (hB : B = 7+9*T)
    (hsource : Y+9*T = G/2+B) (hstrip : Y = 3+9*k) : False := by
  rcases hG with h16 | h18 <;> omega

private theorem second_boundary_scalar
    (F A B G0 V p t r D R delta E G Y k : Nat)
    (hsource : SourceEntranceSupport F A B G0 V p t r D R)
    (hlift : EvenSourceCentreLift F delta (F-5) E G)
    (hemission : Y+9*t = G/2+B)
    (hstrip : Y = (F-5)+9*k) : False := by
  rcases hsource.2.2 with hseven | height
  · obtain ⟨hF, _, _, _, _, hB, _, _⟩ := hseven
    have hstrip' : Y = 2+9*k := by simpa only [hF] using hstrip
    exact seven_second_contradiction Y G B t D k
      (seven_second_growth_centre F delta E G hF hlift) hB hemission hstrip'
  · obtain ⟨hF, _, _, _, _, _, hB, _⟩ := height
    have hstrip' : Y = 3+9*k := by simpa only [hF] using hstrip
    exact eight_second_contradiction Y G B t k
      (eight_second_growth_centres F delta E G hF hlift) hB hemission hstrip'

/-- Retain the entire prior SAME-v witness, then append the original
source-centre correlation and both shortest-boundary exclusions. -/
theorem physical_four_marker_seven_eight_original_source_centre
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
    (e (j+1) = 7 ∨ e (j+1) = 8) →
    e (j+2) = 9 →
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
    NextSevenEightSupport (e (j+1))
      (carry e (j+2))
      (carry (nextColumns e N) (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2)))
      (nextColumns e N (j+1))
      (nextColumns (nextColumns e N) N (j+1))
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) ∧
    NextNineTransfer e N (j+2) ∧
    carry (nextColumns (nextColumns e N) N) (j+2) = 1 ∧
    (carry (nextColumns e N) (N-(j+2)) = 1 → e (j+1) = 7) ∧
    ∃ v, j+2 < v ∧ 2*v < N ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      NineStripTransfer e N (j+2) v ∧
      (carry (nextColumns e N) (N-(j+2)) = 0 →
        e v = 10 ∨ e v = 12 ∨ e v = 13 ∨ e v = 14) ∧
      (carry (nextColumns e N) (N-(j+2)) = 1 →
        e v = 14 ∨ e v = 15 ∨ e v = 17 ∨ e v = 18) ∧
      SourceEntranceSupport (e (j+1)) (q (j+1)) (q (j+2))
        (g (j+1)) (g (j+2))
        (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
        (carry g (j+3)) (carry g (W-(j+2))) ∧
      (N = 2*v+1 →
        e (j+1) = 8 ∧ e v = 12 ∧ (v-j-2)%2 = 1 ∧
          value g W % 9 = 3 ∧ value q L % 9 = 6) ∧
      (L = 2*v → EvenSourceCentreData q L j v) ∧
      (L = 2*v → OriginalSourceCentreData q L j v) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  change carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) → e (j+2) = 9 → _
  intro hc0 hc1 hc2 hsmall hF78 h9
  obtain ⟨hcq, hW, hcg, hN, h78, hnextNine, hk1, htransient,
      v, huv, hv, hne, hstrip, htransfer, hex0, hex1, hsource, hodd, heven⟩ :=
    ZeroGapSevenEightEvenSourceCentre.physical_four_marker_seven_eight_even_source_centre
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF78 h9
  refine ⟨hcq, hW, hcg, hN, h78, hnextNine, hk1, htransient,
    v, huv, hv, hne, hstrip, htransfer, hex0, hex1, hsource, hodd, heven, ?_⟩
  intro hL
  have hv0 : 0 < v := positive_exit j v huv
  have hpair := physical_even_source_centre_pair q L v ha hcq hv0 hL
  have hdata := heven hL
  have hlift : EvenSourceCentreLift (e (j+1))
      (carry (nextColumns e N) (N-v))
      (growthStripResidue (e (j+1)-5) (j+2) (v-1)) (e v) (g v) :=
    hdata.2.1
  have hvL := (even_source_indices L v hv0 hL).1
  have hbit : carry q v ≤ 1 :=
    carry_bounded q L ha.2.2.1 v (Nat.le_of_lt hvL)
  have hspacing : j+4 ≤ v := by
    apply spacing_after_shortest j v huv
    intro hshort
    have hind := shortest_indices j v hshort
    have hsym := actual_centre_reflection q L v ha hv0 hL
    have hBcentre : q (j+2) = q v :=
      (hsym.trans (congrArg q hind.1)).symm
    have ht : carry q (j+3) = carry q v := congrArg (carry q) hind.2
    have hformula : q (j+2) = g v / 2 + 9*carry q v :=
      hBcentre.trans hpair.2
    exact shortest_boundary_contradiction
      (e (j+1)) (q (j+1)) (q (j+2)) (g (j+1)) (g (j+2))
      (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
      (carry g (j+3)) (carry g (W-(j+2)))
      (carry (nextColumns e N) (N-v))
      (growthStripResidue (e (j+1)-5) (j+2) (v-1))
      (e v) (g v) (carry q v)
      hsource hlift ht hbit hformula
  have hspacing5 : j+5 ≤ v := by
    apply spacing_after_second j v hspacing
    intro hshort
    obtain ⟨hi0, hiL, hsucc, hback, houterIndex, hBIndex, hTIndex, hRIndex⟩ :=
      second_source_indices L j v hL hshort
    have hsym := actual_centre_reflection q L v ha hv0 hL
    have houter : carry q (v+2) = carry q (v-1) := by
      simpa only [hTIndex, hRIndex] using hsource.1.symm
    have hraw := next_column_overflow_interior q L (v-1) hi0 hiL
      ha.2.2.2.1 hcq
    rw [hsucc, houterIndex, hback, ← hsym, hBIndex, hpair.1, houter] at hraw
    have hemission0 :
        g (v-1)+9*carry q (v-1) = g v/2+q (j+2) :=
      previous_source_reduce (g (v-1)) (q v) (q (j+2)) (g v)
        (carry q v) (carry q (v-1)) hpair.2 hraw
    have hemission :
        g (v-1)+9*carry q (j+3) = g v/2+q (j+2) := by
      simpa only [hTIndex] using hemission0
    have haG : Admissible W g := NormalizationBridge.admissible_next q L ha
    have hWodd : W = 2*v+1 := by simpa only [W, hL] using hW
    obtain ⟨hu1, huv', hvW, hlastLo, hlastLt, hseedIndex⟩ :=
      second_strip_indices W j v hWodd hshort
    have hseedData := entrance_seed_data
      (e (j+1)) (q (j+1)) (q (j+2)) (g (j+1)) (g (j+2))
      (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
      (carry g (j+3)) (carry g (W-(j+2))) hsource
    have hseed : g (j+2-1) = (e (j+1)-5)+9 := by
      simpa only [hseedIndex] using hseedData.2
    have hgStrip := physical_seven_eight_growth_nine_strip
      g W (j+2) v (e (j+1)-5) haG hcg hu1 huv' hvW
        hseedData.1 hseed hstrip
    have hphase := second_last_phase (e (j+1)-5) j v hshort
    have hprev : g (v-1) = (e (j+1)-5)+9*carry g v := by
      simpa only [hsucc, hphase] using (hgStrip.1 (v-1) hlastLo hlastLt).1
    have hlift' : EvenSourceCentreLift (e (j+1))
        (carry (nextColumns e N) (N-v)) (e (j+1)-5) (e v) (g v) := by
      simpa only [hphase] using hlift
    exact second_boundary_scalar
      (e (j+1)) (q (j+1)) (q (j+2)) (g (j+1)) (g (j+2))
      (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
      (carry g (j+3)) (carry g (W-(j+2)))
      (carry (nextColumns e N) (N-v)) (e v) (g v) (g (v-1)) (carry g v)
      hsource hlift' hemission hprev
  refine ⟨hpair.1, hpair.2, hspacing, ?_, hspacing5⟩
  intro hnot3
  have hallowed := hdata.2.2.2 hnot3
  have hGcases := non_three_growth_centres
    (e (j+1)) (carry (nextColumns e N) (N-v))
    (growthStripResidue (e (j+1)-5) (j+2) (v-1)) (e v) (g v)
    hlift hallowed
  exact centre_coefficient_cases (q v) (g v) (carry q v) hGcases hbit hpair.2

#print axioms physical_even_source_centre_pair
#print axioms physical_four_marker_seven_eight_original_source_centre

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback
