import P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification

/-!
A complete first marker after a nonempty neutral collar can only be 4 or 7
when the same two growths and three nongrowths have a globally low fifth image.
The existing product collar theorem is applied to its literal physical
profile states. Both arithmetic obstructions are imported unchanged.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven
open DecimalDigits FoldedDecimal
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem physical_marker_ports
    (e : Nat → Nat) (N j : Nat) (hj0 : 6 ≤ j) (hj : j < N)
    (hb : ∀ i, i < N → e i ≤ 18)
    (hs : ∀ i, i < N → e i = e (N-1-i))
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hlow : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (h0 : e 0 = 1) (h1 : e 1 = 0) (h2 : e 2 = 10)
    (h3 : e 3 = 0) (h4 : e 4 = 10)
    (hstrip : ∀ i, 5 ≤ i → i < j → e i = 9) (hx : e j ≤ 8) :
    carry e j = 1 ∧ carry e (N-j) = 0 ∧
      carry (nextColumns e N) j = 0 ∧ carry (nextColumns e N) (N-j) = 1 ∧
      carry (nextColumns (nextColumns e N) N) j = 0 ∧
      carry (nextColumns (nextColumns e N) N) (N-j) = 1 ∧
      (e j = 4 ∨ e j = 6 ∨ e j = 7 ∨ e j = 8) := by
  let labels : Nat → P196.Agent9.InverseFibers.Symbol := fun i =>
    if hi : i < N then ⟨e i, by have h := hb i hi; omega⟩ else 0
  let states : Nat → _root_.Direct196Nongrowth.TripleProduct.ProductState := fun i =>
    if hi : i ≤ N then
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3 e N hb hc0 hc1 i hi
    else 0
  have hroot : states 0 = 0 := by
    simpa only [states, dif_pos (Nat.zero_le N)] using
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3_left e N hb hc0 hc1 hc2
  have hedge : ∀ i, i ≤ j →
      _root_.Direct196Nongrowth.TripleProduct.edgeB
        (labels i) (states i) (states (i+1)) = true := by
    intro i hi
    have hiN : i < N := by omega
    simpa only [labels, dif_pos hiN, states,
      dif_pos (show i ≤ N by omega), dif_pos (show i+1 ≤ N by omega)] using
      _root_.Direct196Nongrowth.TripleProductProfiles.profile_edgeB
        e N hb hs hc0 hc1 hc2 i hiN (hlow i hiN)
  have hl0 : labels 0 = 1 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 0 < N by omega)] using h0
  have hl1 : labels 1 = 0 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 1 < N by omega)] using h1
  have hl2 : labels 2 = 10 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 2 < N by omega)] using h2
  have hl3 : labels 3 = 0 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 3 < N by omega)] using h3
  have hl4 : labels 4 = 10 := by
    apply Fin.ext
    simpa only [labels, dif_pos (show 4 < N by omega)] using h4
  have hnines : ∀ i, 5 ≤ i → i < j → labels i = 9 := by
    intro i hi hj'
    apply Fin.ext
    simpa only [labels, dif_pos (show i < N by omega)] using hstrip i hi hj'
  have hlabel : (labels j).val ≤ 8 := by
    simpa only [labels, dif_pos hj] using hx
  obtain ⟨hall, hexit⟩ := ZeroGapMarkerTripleCollar.collar_low_marker_exit
    labels states j hroot hedge hl0 hl1 hl2 hl3 hl4 hj0 hnines hlabel
  have hjstate : states j = 22 := hall j (by omega) (Nat.le_refl j)
  have hz :
      P196.Agent9.InverseFibers.low
        (_root_.Direct196Nongrowth.TripleProduct.first (states j)) = 1 ∧
      P196.Agent9.InverseFibers.high
        (_root_.Direct196Nongrowth.TripleProduct.first (states j)) = 0 ∧
      P196.Agent9.InverseFibers.low
        (_root_.Direct196Nongrowth.TripleProduct.second (states j)) = 0 ∧
      P196.Agent9.InverseFibers.high
        (_root_.Direct196Nongrowth.TripleProduct.second (states j)) = 1 ∧
      P196.Agent9.InverseFibers.low
        (_root_.Direct196Nongrowth.TripleProduct.third (states j)) = 0 ∧
      P196.Agent9.InverseFibers.high
        (_root_.Direct196Nongrowth.TripleProduct.third (states j)) = 1 := by
    rw [hjstate]
    decide
  dsimp only at hexit
  obtain ⟨_, _, _, _, _, _, _, hallowed⟩ := hexit
  rcases hz with ⟨hel, heh, hhl, hhh, hkl, hkh⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [states, dif_pos (show j ≤ N by omega),
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3,
      _root_.Direct196Nongrowth.TripleProduct.first_pack3,
      P196.Actual196NongrowthAdjacency.carryState,
      P196.Agent9.InverseFibers.low_mkState] using hel
  · simpa only [states, dif_pos (show j ≤ N by omega),
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3,
      _root_.Direct196Nongrowth.TripleProduct.first_pack3,
      P196.Actual196NongrowthAdjacency.carryState,
      P196.Agent9.InverseFibers.high_mkState] using heh
  · simpa only [states, dif_pos (show j ≤ N by omega),
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3,
      _root_.Direct196Nongrowth.TripleProduct.second_pack3,
      P196.Actual196NongrowthAdjacency.carryState,
      P196.Agent9.InverseFibers.low_mkState] using hhl
  · simpa only [states, dif_pos (show j ≤ N by omega),
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3,
      _root_.Direct196Nongrowth.TripleProduct.second_pack3,
      P196.Actual196NongrowthAdjacency.carryState,
      P196.Agent9.InverseFibers.high_mkState] using hhh
  · simpa only [states, dif_pos (show j ≤ N by omega),
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3,
      _root_.Direct196Nongrowth.TripleProduct.third_pack3,
      P196.Actual196NongrowthAdjacency.carryState,
      P196.Agent9.InverseFibers.low_mkState] using hkl
  · simpa only [states, dif_pos (show j ≤ N by omega),
      _root_.Direct196Nongrowth.TripleProductProfiles.profileState3,
      _root_.Direct196Nongrowth.TripleProduct.third_pack3,
      P196.Actual196NongrowthAdjacency.carryState,
      P196.Agent9.InverseFibers.high_mkState] using hkh
  · simpa only [labels, dif_pos hj] using hallowed

/-- A first low coefficient after a nonempty neutral collar is 4 or 7
whenever its same two growths and three nongrowths have a globally low
fifth image. Both temporal widths and all carries are the actual ones. -/
theorem physical_nonempty_marker_four_or_seven
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    q j = 4 ∨ q j = 7 := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → _
  intro hc0 hc1 hc2 hlow
  obtain ⟨hcq, hW, qp, hcg, hNN, gp, he0, he1, he2, he3, he4, estrip, hej⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 (by omega) hj hx hpre
  obtain ⟨_, _, hgj⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q L j ha h0 h1 h2 h3 (by omega) hj hx hpre
  change W = L+1 at hW
  change N = L+2 at hNN
  change carry g W = 1 at hcg
  change g j = q j+10 at hgj
  change e 0 = 1 at he0
  change e 1 = 0 at he1
  change e 2 = 10 at he2
  change e 3 = 0 at he3
  change e 4 = 10 at he4
  change e j = q j at hej
  change ∀ i, 5 ≤ i → i < j → e i = 9 at estrip
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have ha' : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ea
  have ka : Admissible N k := by
    simpa only [nextWidth, hc1, if_true] using
      NormalizationBridge.admissible_next h N ha'
  have qb := carry_bounded q L ha.2.2.1
  have gb := carry_bounded g W ga.2.2.1
  have eb := carry_bounded e N ea.2.2.1
  have hb := carry_bounded h N ha'.2.2.1
  have kb := carry_bounded k N ka.2.2.1
  have qloj : carry q j = 1 := (qp j (by omega) (Nat.le_refl j)).1
  have qhij : carry q (L-j) = 0 := (qp j (by omega) (Nat.le_refl j)).2
  have gloj : carry g j = 0 := (gp j (by omega) (Nat.le_refl j)).1
  have ghij : carry g (W-j) = 1 := (gp j (by omega) (Nat.le_refl j)).2
  have qlo1 : carry q (j+1) = 0 := by
    change (q j+carry q j)/10 = 0
    rw [qloj]
    omega
  have glo1 : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    rw [gloj, hgj]
    omega
  have qlo2 : carry q (j+2) = q (j+1)/10 := by
    change (q (j+1)+carry q (j+1))/10 = q (j+1)/10
    rw [qlo1, Nat.add_zero]
  have glo2 : carry g (j+2) = (g (j+1)+1)/10 := by
    change (g (j+1)+carry g (j+1))/10 = (g (j+1)+1)/10
    rw [glo1]
  have qback1 : carry q (L-(j+1)) =
      (q (j+1)+carry q (L-(j+2)))/10 := by
    have hi : L-1-(j+1) = L-(j+2) := by omega
    simpa only [hi] using
      (folded_carry_transition q L (j+1) (by omega) ha.2.2.2.1).2
  have gback1 : carry g (W-(j+1)) =
      (g (j+1)+carry g (W-(j+2)))/10 := by
    have hi : W-1-(j+1) = W-(j+2) := by omega
    simpa only [hi] using
      (folded_carry_transition g W (j+1) (by omega) ga.2.2.2.1).2
  have gback2 : carry g (W-(j+2)) =
      (g (j+2)+carry g (W-(j+3)))/10 := by
    have hi : W-1-(j+2) = W-(j+3) := by omega
    simpa only [hi] using
      (folded_carry_transition g W (j+2) (by omega) ga.2.2.2.1).2
  have eqG : g (j+1)+10*carry q (j+2) =
      q (j+1)+q j+carry q (L-(j+1)) := by
    have hh := next_column_overflow_interior q L (j+1) (by omega) (by omega)
      ha.2.2.2.1 hcq
    have hi : L-(j+1)+1 = L-j := by omega
    have hp : j+1-1 = j := by omega
    simpa only [hi, hp, qhij, qlo1, Nat.add_zero] using hh
  have eqV : g (j+2)+10*(carry q (j+3)+carry q (L-(j+1))) =
      q (j+2)+q (j+1)+carry q (j+2)+carry q (L-(j+2)) := by
    have hi : L-(j+2)+1 = L-(j+1) := by omega
    have hp : j+2-1 = j+1 := by omega
    simpa only [hi, hp] using
      next_column_overflow_interior q L (j+2) (by omega) (by omega) ha.2.2.2.1 hcq
  have eqE : e (j+1)+10*carry g (j+2) =
      g (j+1)+q j+1+carry g (W-(j+1)) := by
    have hh := next_column_overflow_interior g W (j+1) (by omega) (by omega)
      ga.2.2.2.1 hcg
    have hi : W-(j+1)+1 = W-j := by omega
    have hp : j+1-1 = j := by omega
    have hh' : e (j+1)+10*(carry g (j+2)+1) =
        g (j+1)+(q j+10)+1+carry g (W-(j+1)) := by
      simpa only [hi, hp, ghij, glo1, hgj] using hh
    omega
  have eqF : e (j+2)+10*(carry g (j+3)+carry g (W-(j+1))) =
      g (j+2)+g (j+1)+carry g (j+2)+carry g (W-(j+2)) := by
    have hi : W-(j+2)+1 = W-(j+1) := by omega
    have hp : j+2-1 = j+1 := by omega
    simpa only [hi, hp] using
      next_column_overflow_interior g W (j+2) (by omega) (by omega) ga.2.2.2.1 hcg
  have hphysical := ZeroGapEmptyCollarClassification.coupled_neighbours
    (q j) (q (j+1)) (q (j+2)) (g (j+1)) (g (j+2)) (e (j+1)) (e (j+2))
    (carry q (j+2)) (carry q (j+3))
    (carry q (L-(j+1))) (carry q (L-(j+2)))
    (carry g (W-(j+2))) (carry g (W-(j+3))) (carry g (W-(j+1)))
    (carry g (j+2)) (carry g (j+3))
    hx (ha.2.2.1 (j+1) (by omega)) (ha.2.2.1 (j+2) (by omega))
    (ga.2.2.1 (j+1) (by omega)) (ga.2.2.1 (j+2) (by omega))
    ⟨qb (j+2) (by omega), qb (j+3) (by omega),
      qb (L-(j+1)) (by omega), qb (L-(j+2)) (by omega),
      gb (W-(j+2)) (by omega), gb (W-(j+3)) (by omega),
      gb (W-(j+1)) (by omega), gb (j+2) (by omega), gb (j+3) (by omega)⟩
    qlo2 rfl qback1 eqG eqV glo2 rfl gback1 gback2 eqE eqF
  have heSmall : e j ≤ 8 := by omega
  obtain ⟨eloj, _, hloj, _, kloj, _, hallowed⟩ :=
    physical_marker_ports e N j hj0 (by omega) ea.2.2.1 ea.2.2.2.1
      hc0 hc1 hc2 hlow he0 he1 he2 he3 he4 estrip heSmall
  have elo1 : carry e (j+1) = 0 := by
    change (e j+carry e j)/10 = 0
    rw [eloj, hej]
    omega
  have ehij : carry e (N-j) = 0 := by
    have hi : N-1-j = N-(j+1) := by omega
    have hh : carry e (N-j) = (e j+carry e (N-(j+1)))/10 := by
      simpa only [hi] using
        (folded_carry_transition e N j (by omega) ea.2.2.2.1).2
    have hbit := eb (N-(j+1)) (by omega)
    rw [hej] at hh
    omega
  have elo2 : carry e (j+2) = e (j+1)/10 := by
    change (e (j+1)+carry e (j+1))/10 = e (j+1)/10
    rw [elo1, Nat.add_zero]
  have hlo1 : carry h (j+1) = h j/10 := by
    change (h j+carry h j)/10 = h j/10
    rw [hloj, Nat.add_zero]
  have klo1 : carry k (j+1) = k j/10 := by
    change (k j+carry k j)/10 = k j/10
    rw [kloj, Nat.add_zero]
  have eback1 : carry e (N-(j+1)) =
      (e (j+1)+carry e (N-(j+2)))/10 := by
    have hi : N-1-(j+1) = N-(j+2) := by omega
    simpa only [hi] using
      (folded_carry_transition e N (j+1) (by omega) ea.2.2.2.1).2
  have eback2 : carry e (N-(j+2)) =
      (e (j+2)+carry e (N-(j+3)))/10 := by
    have hi : N-1-(j+2) = N-(j+3) := by omega
    simpa only [hi] using
      (folded_carry_transition e N (j+2) (by omega) ea.2.2.2.1).2
  have hback0 : carry h (N-j) =
      (h j+carry h (N-(j+1)))/10 := by
    have hi : N-1-j = N-(j+1) := by omega
    simpa only [hi] using
      (folded_carry_transition h N j (by omega) ha'.2.2.2.1).2
  have hback1 : carry h (N-(j+1)) =
      (h (j+1)+carry h (N-(j+2)))/10 := by
    have hi : N-1-(j+1) = N-(j+2) := by omega
    simpa only [hi] using
      (folded_carry_transition h N (j+1) (by omega) ha'.2.2.2.1).2
  have hback2 : carry h (N-(j+2)) =
      (h (j+2)+carry h (N-(j+3)))/10 := by
    have hi : N-1-(j+2) = N-(j+3) := by omega
    simpa only [hi] using
      (folded_carry_transition h N (j+2) (by omega) ha'.2.2.2.1).2
  have kback0 : carry k (N-j) =
      (k j+carry k (N-(j+1)))/10 := by
    have hi : N-1-j = N-(j+1) := by omega
    simpa only [hi] using
      (folded_carry_transition k N j (by omega) ka.2.2.2.1).2
  have kback1 : carry k (N-(j+1)) =
      (k (j+1)+carry k (N-(j+2)))/10 := by
    have hi : N-1-(j+1) = N-(j+2) := by omega
    simpa only [hi] using
      (folded_carry_transition k N (j+1) (by omega) ka.2.2.2.1).2
  have kback2 : carry k (N-(j+2)) =
      (k (j+2)+carry k (N-(j+3)))/10 := by
    have hi : N-1-(j+2) = N-(j+3) := by omega
    simpa only [hi] using
      (folded_carry_transition k N (j+2) (by omega) ka.2.2.2.1).2
  have emitH : h j = 2*q j+1+carry e (N-(j+1)) := by
    have hi : N-1-j = N-(j+1) := by omega
    have hh : h j+10*(carry e (j+1)+carry e (N-j)) =
        2*e j+carry e j+carry e (N-(j+1)) := by
      simpa only [hi] using
        next_column_no_overflow e N j (by omega) ea.2.2.2.1 hc0
    rw [elo1, ehij, eloj, hej] at hh
    omega
  have emitH1 : h (j+1)+10*(carry e (j+2)+carry e (N-(j+1))) =
      2*e (j+1)+carry e (N-(j+2)) := by
    have hi : N-1-(j+1) = N-(j+2) := by omega
    simpa only [hi, elo1, Nat.add_zero] using
      next_column_no_overflow e N (j+1) (by omega) ea.2.2.2.1 hc0
  have emitH2 : h (j+2)+10*(carry e (j+3)+carry e (N-(j+2))) =
      2*e (j+2)+carry e (j+2)+carry e (N-(j+3)) := by
    have hi : N-1-(j+2) = N-(j+3) := by omega
    simpa only [hi] using
      next_column_no_overflow e N (j+2) (by omega) ea.2.2.2.1 hc0
  have emitK : k j+10*(carry h (j+1)+(h j+carry h (N-(j+1)))/10) =
      2*h j+carry h (N-(j+1)) := by
    have hi : N-1-j = N-(j+1) := by omega
    have hh := next_column_no_overflow h N j (by omega) ha'.2.2.2.1 hc1
    change k j+10*(carry h (j+1)+carry h (N-j)) =
      2*h j+carry h j+carry h (N-1-j) at hh
    change carry h j = 0 at hloj
    rw [hi, hback0, hloj, Nat.add_zero] at hh
    exact hh
  have emitK1 : k (j+1)+10*(carry h (j+2)+carry h (N-(j+1))) =
      2*h (j+1)+carry h (j+1)+carry h (N-(j+2)) := by
    have hi : N-1-(j+1) = N-(j+2) := by omega
    simpa only [hi] using
      next_column_no_overflow h N (j+1) (by omega) ha'.2.2.2.1 hc1
  have emitK2 : k (j+2)+10*(carry h (j+3)+carry h (N-(j+2))) =
      2*h (j+2)+carry h (j+2)+carry h (N-(j+3)) := by
    have hi : N-1-(j+2) = N-(j+3) := by omega
    simpa only [hi] using
      next_column_no_overflow h N (j+2) (by omega) ha'.2.2.2.1 hc1
  have emitM : m j+10*(carry k (j+1)+(k j+carry k (N-(j+1)))/10) =
      2*k j+carry k (N-(j+1)) := by
    have hi : N-1-j = N-(j+1) := by omega
    have hh := next_column_no_overflow k N j (by omega) ka.2.2.2.1 hc2
    change m j+10*(carry k (j+1)+carry k (N-j)) =
      2*k j+carry k j+carry k (N-1-j) at hh
    change carry k j = 0 at kloj
    rw [hi, kback0, kloj, Nat.add_zero] at hh
    exact hh
  have emitM1 : m (j+1)+10*(carry k (j+2)+carry k (N-(j+1))) =
      2*k (j+1)+carry k (j+1)+carry k (N-(j+2)) := by
    have hi : N-1-(j+1) = N-(j+2) := by omega
    simpa only [hi] using
      next_column_no_overflow k N (j+1) (by omega) ka.2.2.2.1 hc2
  have emitM2 : m (j+2)+10*(carry k (j+3)+carry k (N-(j+2))) =
      2*k (j+2)+carry k (j+2)+carry k (N-(j+3)) := by
    have hi : N-1-(j+2) = N-(j+3) := by omega
    simpa only [hi] using
      next_column_no_overflow k N (j+2) (by omega) ka.2.2.2.1 hc2
  have hn := ZeroGapEmptyCollarClassification.three_low_columns_exclude
    (q j) (e (j+1)) (e (j+2))
    (h j) (h (j+1)) (h (j+2)) (k j) (k (j+1)) (k (j+2))
    (m j) (m (j+1)) (m (j+2))
    (carry e (j+2)) (carry e (j+3))
    (carry h (j+1)) (carry h (j+2)) (carry h (j+3))
    (carry k (j+1)) (carry k (j+2)) (carry k (j+3))
    (carry e (N-(j+1))) (carry e (N-(j+2))) (carry e (N-(j+3)))
    (carry h (N-(j+1))) (carry h (N-(j+2))) (carry h (N-(j+3)))
    (carry k (N-(j+1))) (carry k (N-(j+2))) (carry k (N-(j+3)))
    hx (ea.2.2.1 (j+1) (by omega)) (ea.2.2.1 (j+2) (by omega))
    ⟨eb (j+2) (by omega), eb (j+3) (by omega),
      hb (j+1) (by omega), hb (j+2) (by omega), hb (j+3) (by omega),
      kb (j+1) (by omega), kb (j+2) (by omega), kb (j+3) (by omega),
      eb (N-(j+1)) (by omega), eb (N-(j+2)) (by omega), eb (N-(j+3)) (by omega),
      hb (N-(j+1)) (by omega), hb (N-(j+2)) (by omega), hb (N-(j+3)) (by omega),
      kb (N-(j+1)) (by omega), kb (N-(j+2)) (by omega), kb (N-(j+3)) (by omega)⟩
    ⟨elo2, rfl, hlo1, rfl, rfl, klo1, rfl, rfl⟩
    ⟨eback1, eback2, hback1, hback2, kback1, kback2⟩
    ⟨emitH, emitH1, emitH2, emitK, emitK1, emitK2, emitM, emitM1, emitM2⟩
    ⟨hlow j (by omega), hlow (j+1) (by omega), hlow (j+2) (by omega)⟩
    hphysical
  rw [hej] at hallowed
  omega

#print axioms physical_marker_ports
#print axioms physical_nonempty_marker_four_or_seven
end P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven
