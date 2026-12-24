import P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic

/-!
Physical pullback of the surviving-marker neighbour restrictions.
All coefficients and carry bits come from one complete source and its
literal five successors. No converse or actual-196 reachability is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions
open DecimalDigits FoldedDecimal
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- One physical derivation supplies both the source restriction and the
adjacent-four correlation, with all scalar facts shared between them. -/
private theorem physical_neighbour_data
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
    ((q j = 4 ∧
      (q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
        q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17) ∧
      (e (j+1) = 4 ∨ e (j+1) = 7 ∨ e (j+1) = 8)) ∨
    (q j = 7 ∧
      (q (j+1) ≠ 1 ∧ q (j+1) ≠ 5 ∧ q (j+1) ≠ 10 ∧ q (j+1) ≠ 14) ∧
      (e (j+1) = 7 ∨ e (j+1) = 8 ∨ e (j+1) = 9 ∨
        e (j+1) = 10 ∨ e (j+1) = 12 ∨ e (j+1) = 13 ∨
        e (j+1) = 14 ∨ e (j+1) = 15) ∧
      (q (j+1) = 9 → carry q (L-(j+2)) = 0))) ∧
    (q j = 4 → e (j+1) = 4 →
      nextColumns e N (j+1) = 9 ∧
      nextColumns (nextColumns e N) N (j+1) = 9 ∧
      nextColumns (nextColumns (nextColumns e N) N) N (j+1) = 9 ∧
      carry e (N-(j+2)) = 1 ∧
      carry (nextColumns e N) (N-(j+2)) = 1 ∧
      carry (nextColumns (nextColumns e N) N) (N-(j+2)) = 1) := by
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
  have h47 : q j = 4 ∨ q j = 7 :=
    ZeroGapNonemptyMarkerFourSeven.physical_nonempty_marker_four_or_seven
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hc0 hc1 hc2 hlow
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
  have eqG : g (j+1)+10*carry q (j+2) =
      q (j+1)+q j+carry q (L-(j+1)) := by
    have hh := next_column_overflow_interior q L (j+1) (by omega) (by omega)
      ha.2.2.2.1 hcq
    have hi : L-(j+1)+1 = L-j := by omega
    have hp : j+1-1 = j := by omega
    simpa only [hi, hp, qhij, qlo1, Nat.add_zero] using hh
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
  have hA := ha.2.2.1 (j+1) (by omega)
  have hG := ga.2.2.1 (j+1) (by omega)
  have hpb := qb (j+2) (by omega)
  have hub := qb (L-(j+1)) (by omega)
  have hrb := qb (L-(j+2)) (by omega)
  have hvb := gb (W-(j+2)) (by omega)
  have hbb := gb (W-(j+1)) (by omega)
  have hcb := gb (j+2) (by omega)
  have hElower : q j ≤ e (j+1) := by omega
  have hEupper : e (j+1) ≤ 16 := by
    rcases h47 with h4 | h7 <;> omega
  have heSmall : e j ≤ 8 := by omega
  obtain ⟨eloj, ehij, hloj, hhij, kloj, khij, _⟩ :=
    ZeroGapNonemptyMarkerFourSeven.physical_marker_ports
      e N j hj0 (by omega) ea.2.2.1 ea.2.2.2.1
      hc0 hc1 hc2 hlow he0 he1 he2 he3 he4 estrip heSmall
  have elo1 : carry e (j+1) = 0 := by
    change (e j+carry e j)/10 = 0
    rw [eloj, hej]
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
  have hhighH : (h j+carry h (N-(j+1)))/10 = 1 :=
    hback0.symm.trans hhij
  have hhighK : (k j+carry k (N-(j+1)))/10 = 1 :=
    kback0.symm.trans khij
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
  have emitK : k j+10*(carry h (j+1)+1) =
      2*h j+carry h (N-(j+1)) := by
    have hi : N-1-j = N-(j+1) := by omega
    have hh := next_column_no_overflow h N j (by omega) ha'.2.2.2.1 hc1
    change k j+10*(carry h (j+1)+carry h (N-j)) =
      2*h j+carry h j+carry h (N-1-j) at hh
    change carry h j = 0 at hloj
    change carry h (N-j) = 1 at hhij
    rw [hi, hhij, hloj, Nat.add_zero] at hh
    exact hh
  have emitK1 : k (j+1)+10*(carry h (j+2)+carry h (N-(j+1))) =
      2*h (j+1)+carry h (j+1)+carry h (N-(j+2)) := by
    have hi : N-1-(j+1) = N-(j+2) := by omega
    simpa only [hi] using
      next_column_no_overflow h N (j+1) (by omega) ha'.2.2.2.1 hc1
  have emitM : m j+10*(carry k (j+1)+1) =
      2*k j+carry k (N-(j+1)) := by
    have hi : N-1-j = N-(j+1) := by omega
    have hh := next_column_no_overflow k N j (by omega) ka.2.2.2.1 hc2
    change m j+10*(carry k (j+1)+carry k (N-j)) =
      2*k j+carry k j+carry k (N-1-j) at hh
    change carry k j = 0 at kloj
    change carry k (N-j) = 1 at khij
    rw [hi, khij, kloj, Nat.add_zero] at hh
    exact hh
  have emitM1 : m (j+1)+10*(carry k (j+2)+carry k (N-(j+1))) =
      2*k (j+1)+carry k (j+1)+carry k (N-(j+2)) := by
    have hi : N-1-(j+1) = N-(j+2) := by omega
    simpa only [hi] using
      next_column_no_overflow k N (j+1) (by omega) ka.2.2.2.1 hc2
  have scalarBits :
      carry e (j+2) ≤ 1 ∧ carry h (j+1) ≤ 1 ∧ carry h (j+2) ≤ 1 ∧
      carry k (j+1) ≤ 1 ∧ carry k (j+2) ≤ 1 ∧
      carry e (N-(j+1)) ≤ 1 ∧ carry e (N-(j+2)) ≤ 1 ∧
      carry h (N-(j+1)) ≤ 1 ∧ carry h (N-(j+2)) ≤ 1 ∧
      carry k (N-(j+1)) ≤ 1 ∧ carry k (N-(j+2)) ≤ 1 :=
    ⟨eb (j+2) (by omega), hb (j+1) (by omega), hb (j+2) (by omega),
      kb (j+1) (by omega), kb (j+2) (by omega),
      eb (N-(j+1)) (by omega), eb (N-(j+2)) (by omega),
      hb (N-(j+1)) (by omega), hb (N-(j+2)) (by omega),
      kb (N-(j+1)) (by omega), kb (N-(j+2)) (by omega)⟩
  have scalarForward :
      carry e (j+2) = e (j+1)/10 ∧
      carry h (j+1) = h j/10 ∧
      carry h (j+2) = (h (j+1)+carry h (j+1))/10 ∧
      carry k (j+1) = k j/10 ∧
      carry k (j+2) = (k (j+1)+carry k (j+1))/10 :=
    ⟨elo2, hlo1, rfl, klo1, rfl⟩
  have scalarBack :
      carry e (N-(j+1)) = (e (j+1)+carry e (N-(j+2)))/10 ∧
      carry h (N-(j+1)) = (h (j+1)+carry h (N-(j+2)))/10 ∧
      carry k (N-(j+1)) = (k (j+1)+carry k (N-(j+2)))/10 :=
    ⟨eback1, hback1, kback1⟩
  have scalarHigh :
      (h j+carry h (N-(j+1)))/10 = 1 ∧
      (k j+carry k (N-(j+1)))/10 = 1 := ⟨hhighH, hhighK⟩
  have scalarEmissions :
      h j = 2*q j+1+carry e (N-(j+1)) ∧
      h (j+1)+10*(carry e (j+2)+carry e (N-(j+1))) =
        2*e (j+1)+carry e (N-(j+2)) ∧
      k j+10*(carry h (j+1)+1) = 2*h j+carry h (N-(j+1)) ∧
      k (j+1)+10*(carry h (j+2)+carry h (N-(j+1))) =
        2*h (j+1)+carry h (j+1)+carry h (N-(j+2)) ∧
      m j+10*(carry k (j+1)+1) = 2*k j+carry k (N-(j+1)) ∧
      m (j+1)+10*(carry k (j+2)+carry k (N-(j+1))) =
        2*k (j+1)+carry k (j+1)+carry k (N-(j+2)) :=
    ⟨emitH, emitH1, emitK, emitK1, emitM, emitM1⟩
  have scalarSmall : m j ≤ 9 ∧ m (j+1) ≤ 9 :=
    ⟨hlow j (by omega), hlow (j+1) (by omega)⟩
  obtain ⟨cut4, cut7⟩ := ZeroGapMarkerNeighbourArithmetic.marker_neighbour_restrictions
    (q j) (e (j+1)) (h j) (h (j+1)) (k j) (k (j+1)) (m j) (m (j+1))
    (carry e (j+2)) (carry h (j+1)) (carry h (j+2))
    (carry k (j+1)) (carry k (j+2))
    (carry e (N-(j+1))) (carry e (N-(j+2)))
    (carry h (N-(j+1))) (carry h (N-(j+2)))
    (carry k (N-(j+1))) (carry k (N-(j+2)))
    h47 hElower hEupper scalarBits scalarForward scalarBack scalarHigh
    scalarEmissions scalarSmall
  constructor
  · rcases h47 with h4 | h7
    · obtain ⟨_, _, _, _, _, _, hE4⟩ := cut4 h4
      have hA4 :
          q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
          q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17 := by
        rcases hE4 with he | he | he <;> omega
      exact Or.inl ⟨h4, hA4, hE4⟩
    · have hE7 := cut7 h7
      have hA7 : q (j+1) ≠ 1 ∧ q (j+1) ≠ 5 ∧
          q (j+1) ≠ 10 ∧ q (j+1) ≠ 14 := by
        rcases hE7 with he | he | he | he | he | he | he | he
        all_goals
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      have hr0 : q (j+1) = 9 → carry q (L-(j+2)) = 0 := by
        intro h9
        rcases hE7 with he | he | he | he | he | he | he | he <;> omega
      exact Or.inr ⟨h7, hA7, hE7, hr0⟩
  
  · intro hfour hEfour
    change h (j+1) = 9 ∧ k (j+1) = 9 ∧ m (j+1) = 9 ∧
      carry e (N-(j+2)) = 1 ∧ carry h (N-(j+2)) = 1 ∧
      carry k (N-(j+2)) = 1
    exact ZeroGapMarkerNeighbourArithmetic.four_marker_next_four
      (q j) (e (j+1)) (h j) (h (j+1)) (k j) (k (j+1)) (m j) (m (j+1))
      (carry e (j+2)) (carry h (j+1)) (carry h (j+2))
      (carry k (j+1)) (carry k (j+2))
      (carry e (N-(j+1))) (carry e (N-(j+2)))
      (carry h (N-(j+1))) (carry h (N-(j+2)))
      (carry k (N-(j+1))) (carry k (N-(j+2)))
      h47 hElower hEupper scalarBits scalarForward scalarBack scalarHigh
      scalarEmissions scalarSmall hfour hEfour

/-- Necessary source-neighbour restrictions for the same complete five-step
history at a first low marker after a nonempty neutral collar. -/
theorem physical_nonempty_marker_neighbour_restrictions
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
    (q j = 4 ∧
      (q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
        q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17) ∧
      (e (j+1) = 4 ∨ e (j+1) = 7 ∨ e (j+1) = 8)) ∨
    (q j = 7 ∧
      (q (j+1) ≠ 1 ∧ q (j+1) ≠ 5 ∧ q (j+1) ≠ 10 ∧ q (j+1) ≠ 14) ∧
      (e (j+1) = 7 ∨ e (j+1) = 8 ∨ e (j+1) = 9 ∨
        e (j+1) = 10 ∨ e (j+1) = 12 ∨ e (j+1) = 13 ∨
        e (j+1) = 14 ∨ e (j+1) = 15) ∧
      (q (j+1) = 9 → carry q (L-(j+2)) = 0)) := by
  dsimp only
  intro hc0 hc1 hc2 hlow
  exact (physical_neighbour_data q L j ha h0 h1 h2 h3 hj0 hj hx hpre
    hc0 hc1 hc2 hlow).1

/-- After a nonempty first marker four, a four in the next column of the
second growth forces three subsequent nines and all three inward carries. -/
theorem physical_four_marker_next_four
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
    e (j+1) = 4 →
    nextColumns e N (j+1) = 9 ∧
    nextColumns (nextColumns e N) N (j+1) = 9 ∧
    nextColumns (nextColumns (nextColumns e N) N) N (j+1) = 9 ∧
    carry e (N-(j+2)) = 1 ∧
    carry (nextColumns e N) (N-(j+2)) = 1 ∧
    carry (nextColumns (nextColumns e N) N) (N-(j+2)) = 1 := by
  dsimp only
  intro hc0 hc1 hc2 hlow hEfour
  exact (physical_neighbour_data q L j ha h0 h1 h2 h3 hj0 hj hx hpre
    hc0 hc1 hc2 hlow).2 hfour hEfour

#print axioms physical_nonempty_marker_neighbour_restrictions
#print axioms physical_four_marker_next_four
end P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions
