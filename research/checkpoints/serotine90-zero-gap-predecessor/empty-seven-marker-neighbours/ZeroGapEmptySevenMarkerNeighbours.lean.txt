import P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic

/-!
The empty first-marker seven uses the same two actual growths and three
nongrowths. Its cut-five ports are derived from the fixed physical prefix.
No product-path converse, new finite table, or actual-196 wrapper is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEmptySevenMarkerNeighbours

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem backward_at (q : Nat → Nat) (N i : Nat)
    (hi : i < N) (hs : ∀ a, a < N → q a = q (N-1-a)) :
    carry q (N-i) = (q i+carry q (N-(i+1)))/10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    (folded_carry_transition q N i hi hs).2

private theorem emission_at (q : Nat → Nat) (N i : Nat)
    (hi : i < N) (hs : ∀ a, a < N → q a = q (N-1-a))
    (hc : carry q N = 0) :
    nextColumns q N i =
      (q i+carry q i)%10+(q i+carry q (N-(i+1)))%10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    folded_emission_no_overflow q N i hi hs hc

private theorem seven_port_arithmetic (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (7+a)/10 = 0 ∧
    (7+1)%10+(7+a)%10 = 15+a ∧
    (15+a+b)/10 = 1 ∧
    (15+a)%10+(15+a+b)%10 = 10+2*a+b ∧
    (10+2*a+b+c)/10 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem fixed_seven_ports
    (e : Nat → Nat) (N : Nat) (ha : Admissible N e) (hN : 8 ≤ N)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (he0 : e 0 = 1) (he1 : e 1 = 0) (he2 : e 2 = 10)
    (he3 : e 3 = 0) (he4 : e 4 = 10) (he5 : e 5 = 7) :
    carry e 5 = 1 ∧ carry e (N-5) = 0 ∧
    carry (nextColumns e N) 5 = 0 ∧
    carry (nextColumns e N) (N-5) = 1 ∧
    carry (nextColumns (nextColumns e N) N) 5 = 0 ∧
    carry (nextColumns (nextColumns e N) N) (N-5) = 1 := by
  let h := nextColumns e N
  let k := nextColumns h N
  have hiN : ∀ i, i ≤ 7 → i < N := by
    intro i hi
    exact Nat.lt_of_le_of_lt hi
      (Nat.lt_of_lt_of_le (by decide : 7 < 8) hN)
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have hcH : carry h N = 0 := hc1
  have haK : Admissible N k := by
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  let a := carry e (N-6)
  let b := carry h (N-6)
  let c := carry k (N-6)
  obtain ⟨hreset, hfirst, hhighH, hsecond, hhighK⟩ :=
    seven_port_arithmetic a b c
      (carry_bounded e N ha.2.2.1 (N-6) (Nat.sub_le _ _))
      (carry_bounded h N haH.2.2.1 (N-6) (Nat.sub_le _ _))
      (carry_bounded k N haK.2.2.1 (N-6) (Nat.sub_le _ _))
  have el0 : carry e 0 = 0 := rfl
  have el1 : carry e 1 = 0 := by simp [carry, he0]
  have el2 : carry e 2 = 0 := by simp [carry, he0, he1]
  have el3 : carry e 3 = 1 := by simp [carry, he0, he1, he2]
  have el4 : carry e 4 = 0 := by simp [carry, he0, he1, he2, he3]
  have el5 : carry e 5 = 1 := by simp [carry, he0, he1, he2, he3, he4]
  have eh5 : carry e (N-5) = 0 := by
    calc
      carry e (N-5) = (7+a)/10 := by
        simpa only [he5] using
          backward_at e N 5 (hiN 5 (by decide)) ha.2.2.2.1
      _ = 0 := hreset
  have eh4 : carry e (N-4) = 1 := by
    simpa only [Nat.reduceAdd, he4, eh5, Nat.reduceDiv] using
      backward_at e N 4 (hiN 4 (by decide)) ha.2.2.2.1
  have eh3 : carry e (N-3) = 0 := by
    simpa only [Nat.reduceAdd, he3, eh4, Nat.reduceDiv] using
      backward_at e N 3 (hiN 3 (by decide)) ha.2.2.2.1
  have eh2 : carry e (N-2) = 1 := by
    simpa only [Nat.reduceAdd, he2, eh3, Nat.reduceDiv] using
      backward_at e N 2 (hiN 2 (by decide)) ha.2.2.2.1
  have eh1 : carry e (N-1) = 0 := by
    simpa only [Nat.reduceAdd, he1, eh2, Nat.reduceDiv] using
      backward_at e N 1 (hiN 1 (by decide)) ha.2.2.2.1
  have hh0 : h 0 = 2 := by
    simpa only [Nat.reduceAdd, he0, el0, eh1, Nat.reduceMod] using
      emission_at e N 0 (hiN 0 (by decide)) ha.2.2.2.1 hc0
  have hh1 : h 1 = 1 := by
    simpa only [Nat.reduceAdd, he1, el1, eh2, Nat.reduceMod] using
      emission_at e N 1 (hiN 1 (by decide)) ha.2.2.2.1 hc0
  have hh2 : h 2 = 0 := by
    simpa only [Nat.reduceAdd, he2, el2, eh3, Nat.reduceMod] using
      emission_at e N 2 (hiN 2 (by decide)) ha.2.2.2.1 hc0
  have hh3 : h 3 = 2 := by
    simpa only [Nat.reduceAdd, he3, el3, eh4, Nat.reduceMod] using
      emission_at e N 3 (hiN 3 (by decide)) ha.2.2.2.1 hc0
  have hh4 : h 4 = 0 := by
    simpa only [Nat.reduceAdd, he4, el4, eh5, Nat.reduceMod] using
      emission_at e N 4 (hiN 4 (by decide)) ha.2.2.2.1 hc0
  have hh5 : h 5 = 15+a := by
    calc
      h 5 = (7+1)%10+(7+a)%10 := by
        simpa only [Nat.reduceAdd, he5, el5] using
          emission_at e N 5 (hiN 5 (by decide)) ha.2.2.2.1 hc0
      _ = 15+a := hfirst
  have hl0 : carry h 0 = 0 := rfl
  have hl1 : carry h 1 = 0 := by simp [carry, hh0]
  have hl2 : carry h 2 = 0 := by simp [carry, hh0, hh1]
  have hl3 : carry h 3 = 0 := by simp [carry, hh0, hh1, hh2]
  have hl4 : carry h 4 = 0 := by simp [carry, hh0, hh1, hh2, hh3]
  have hl5 : carry h 5 = 0 := by simp [carry, hh0, hh1, hh2, hh3, hh4]
  have hhHigh5 : carry h (N-5) = 1 := by
    calc
      carry h (N-5) = (15+a+b)/10 := by
        simpa only [hh5] using
          backward_at h N 5 (hiN 5 (by decide)) haH.2.2.2.1
      _ = 1 := hhighH
  have hhHigh4 : carry h (N-4) = 0 := by
    simpa only [Nat.reduceAdd, hh4, hhHigh5, Nat.reduceDiv] using
      backward_at h N 4 (hiN 4 (by decide)) haH.2.2.2.1
  have hhHigh3 : carry h (N-3) = 0 := by
    simpa only [Nat.reduceAdd, hh3, hhHigh4, Nat.reduceDiv] using
      backward_at h N 3 (hiN 3 (by decide)) haH.2.2.2.1
  have hhHigh2 : carry h (N-2) = 0 := by
    simpa only [Nat.reduceAdd, hh2, hhHigh3, Nat.reduceDiv] using
      backward_at h N 2 (hiN 2 (by decide)) haH.2.2.2.1
  have hhHigh1 : carry h (N-1) = 0 := by
    simpa only [Nat.reduceAdd, hh1, hhHigh2, Nat.reduceDiv] using
      backward_at h N 1 (hiN 1 (by decide)) haH.2.2.2.1
  have hk0 : k 0 = 4 := by
    simpa only [Nat.reduceAdd, hh0, hl0, hhHigh1, Nat.reduceMod] using
      emission_at h N 0 (hiN 0 (by decide)) haH.2.2.2.1 hcH
  have hk1 : k 1 = 2 := by
    simpa only [Nat.reduceAdd, hh1, hl1, hhHigh2, Nat.reduceMod] using
      emission_at h N 1 (hiN 1 (by decide)) haH.2.2.2.1 hcH
  have hk2 : k 2 = 0 := by
    simpa only [Nat.reduceAdd, hh2, hl2, hhHigh3, Nat.reduceMod] using
      emission_at h N 2 (hiN 2 (by decide)) haH.2.2.2.1 hcH
  have hk3 : k 3 = 4 := by
    simpa only [Nat.reduceAdd, hh3, hl3, hhHigh4, Nat.reduceMod] using
      emission_at h N 3 (hiN 3 (by decide)) haH.2.2.2.1 hcH
  have hk4 : k 4 = 1 := by
    simpa only [Nat.reduceAdd, hh4, hl4, hhHigh5, Nat.reduceMod] using
      emission_at h N 4 (hiN 4 (by decide)) haH.2.2.2.1 hcH
  have hk5 : k 5 = 10+2*a+b := by
    calc
      k 5 = (15+a)%10+(15+a+b)%10 := by
        simpa only [Nat.reduceAdd, hh5, hl5, Nat.add_zero] using
          emission_at h N 5 (hiN 5 (by decide)) haH.2.2.2.1 hcH
      _ = 10+2*a+b := hsecond
  have kl5 : carry k 5 = 0 := by simp [carry, hk0, hk1, hk2, hk3, hk4]
  have kh5 : carry k (N-5) = 1 := by
    calc
      carry k (N-5) = (10+2*a+b+c)/10 := by
        simpa only [hk5] using
          backward_at k N 5 (hiN 5 (by decide)) haK.2.2.2.1
      _ = 1 := hhighK
  exact ⟨el5, eh5, hl5, hhHigh5, kl5, kh5⟩

private theorem width_at_least_eight (U N : Nat)
    (hU : 12 ≤ U) (hN : N = U+2) : 8 ≤ N := by
  omega

/-- The empty seven marker has the literal state-22 ports at cut five.
The two growth clocks and their source ports remain explicit. -/
theorem physical_empty_seven_marker_ports
    (q : Nat → Nat) (U : Nat) (ha : Admissible U q) (hU : 12 ≤ U)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10)
    (h3 : q 3 = 9) (h4 : q 4 = 9) (h5 : q 5 = 7) :
    let g := nextColumns q U
    let W := nextWidth q U
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    carry q U = 1 ∧ W = U+1 ∧ carry g W = 1 ∧ N = U+2 ∧
    (carry q 5 = 1 ∧ carry q (U-5) = 0) ∧
    (carry g 5 = 0 ∧ carry g (W-5) = 1) ∧
    g 5 = 17 ∧
    (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 10 ∧ e 3 = 0 ∧ e 4 = 10 ∧ e 5 = 7) ∧
    (carry e 5 = 1 ∧ carry e (N-5) = 0 ∧
      carry (nextColumns e N) 5 = 0 ∧ carry (nextColumns e N) (N-5) = 1 ∧
      carry (nextColumns (nextColumns e N) N) 5 = 0 ∧
      carry (nextColumns (nextColumns e N) N) (N-5) = 1) := by
  dsimp only
  let g := nextColumns q U
  let W := nextWidth q U
  let e := nextColumns g W
  let N := nextWidth g W
  change carry e N = 0 → carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) → _
  intro hc0 hc1 _hc2 _hlow
  have hj : 5 < U-4 := by omega
  have hx : q 5 ≤ 8 := by simpa only [h5] using (by decide : 7 ≤ 8)
  have hpre : ∀ i, 4 ≤ i → i < 5 → q i = 9 := by
    intro i hi hj
    have hi4 : i = 4 := by omega
    simpa only [hi4] using h4
  obtain ⟨hcq, hW, qp, hcg, hNN, gp, he0, he1, he2, he3, he4, _, he5⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q U 5 ha h0 h1 h2 h3 (by decide) hj hx hpre
  obtain ⟨_, _, hg5⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q U 5 ha h0 h1 h2 h3 (by decide) hj hx hpre
  change W = U+1 at hW
  change N = U+2 at hNN
  change carry g W = 1 at hcg
  change g 5 = q 5+10 at hg5
  change e 5 = q 5 at he5
  have hg17 : g 5 = 17 := by simpa only [h5] using hg5
  have he7 : e 5 = 7 := he5.trans h5
  have ga : Admissible W g := NormalizationBridge.admissible_next q U ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have ports := fixed_seven_ports e N ea (width_at_least_eight U N hU hNN)
    hc0 hc1 he0 he1 he2 he3 he4 he7
  exact ⟨hcq, hW, hcg, hNN,
    qp 5 (by decide) (Nat.le_refl 5),
    gp 5 (by decide) (Nat.le_refl 5), hg17,
    ⟨he0, he1, he2, he3, he4, he7⟩, ports⟩

private theorem sixth_overflow_index (N : Nat) (hN : 7 ≤ N) :
    N-6+1 = N-5 := by
  omega

private theorem neighbour_widths (U W N : Nat)
    (hU : 12 ≤ U) (hW : W = U+1) (hN : N = U+2) :
    7 ≤ U ∧ 7 ≤ W ∧ 7 ≤ N := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem seven_growth_shift (E G c b : Nat)
    (h : E+10*(c+1) = G+17+1+b) :
    E+10*c = G+8+b := by
  omega

/-- Only the two actual growth equations enter this width-independent
arithmetic bound. No future carry or graph state is chosen separately. -/
private theorem seven_source_growth_bounds (A G E r v : Nat)
    (hA : A ≤ 18) (hr : r ≤ 1) (hv : v ≤ 1)
    (hG : G+10*(A/10) = A+7+(A+r)/10)
    (hE : E+10*((G+1)/10) = G+8+(G+v)/10) :
    7 ≤ E ∧ E ≤ 16 := by
  have hu : (A+r)/10 ≤ 1 := by omega
  have hm := Nat.mod_lt A (by decide : 0 < 10)
  have hd := Nat.mod_add_div A 10
  have hG17 : G ≤ 17 := by omega
  clear hA hr hG hu hm hd
  constructor <;> omega

/-- The accepted next-coefficient set is pulled back through those same
two growth equations. The private nonempty helper is not exported. -/
private theorem seven_source_pullback (A G E r v : Nat)
    (hr : r ≤ 1) (hv : v ≤ 1)
    (hG : G+10*(A/10) = A+7+(A+r)/10)
    (hE : E+10*((G+1)/10) = G+8+(G+v)/10)
    (hallowed : E=7 ∨ E=8 ∨ E=9 ∨ E=10 ∨
      E=12 ∨ E=13 ∨ E=14 ∨ E=15) :
    (A≠1 ∧ A≠5 ∧ A≠10 ∧ A≠14) ∧ (A=9 → r=0) := by
  have hE11 : E ≠ 11 := by omega
  have hE16 : E ≠ 16 := by omega
  clear hallowed
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    subst A
    omega
  · intro h
    subst A
    omega
  · intro h
    subst A
    omega
  · intro h
    subst A
    omega
  · intro h
    subst A
    by_cases hzero : r = 0
    · exact hzero
    · have hr1 : r = 1 := by omega
      rw [hr1] at hG
      omega

/-- Empty-marker seven has the same correlated neighbour restrictions
once its actual cut-five state-22 ports have been established. -/
theorem physical_empty_seven_marker_neighbours
    (q : Nat → Nat) (U : Nat) (ha : Admissible U q) (hU : 12 ≤ U)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10)
    (h3 : q 3 = 9) (h4 : q 4 = 9) (h5 : q 5 = 7) :
    let g := nextColumns q U
    let W := nextWidth q U
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (q 6 ≠ 1 ∧ q 6 ≠ 5 ∧ q 6 ≠ 10 ∧ q 6 ≠ 14) ∧
    (e 6 = 7 ∨ e 6 = 8 ∨ e 6 = 9 ∨ e 6 = 10 ∨
      e 6 = 12 ∨ e 6 = 13 ∨ e 6 = 14 ∨ e 6 = 15) ∧
    (q 6 = 9 → carry q (U-7) = 0) := by
  dsimp only
  let g := nextColumns q U
  let W := nextWidth q U
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → _
  intro hc0 hc1 hc2 hlow
  obtain ⟨hcq, hW, hcg, hNN, qp, gp, hg5, ep, ports⟩ :=
    physical_empty_seven_marker_ports q U ha hU h0 h1 h2 h3 h4 h5
      hc0 hc1 hc2 hlow
  change W = U+1 at hW
  change N = U+2 at hNN
  change carry g W = 1 at hcg
  change g 5 = 17 at hg5
  obtain ⟨qlo5, qhi5⟩ := qp
  obtain ⟨glo5, ghi5⟩ := gp
  change carry q 5 = 1 at qlo5
  change carry q (U-5) = 0 at qhi5
  change carry g 5 = 0 at glo5
  change carry g (W-5) = 1 at ghi5
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ := ep
  change e 5 = 7 at he5
  obtain ⟨elo5, ehi5, hlo5, hhi5, klo5, khi5⟩ := ports
  change carry e 5 = 1 at elo5
  change carry e (N-5) = 0 at ehi5
  change carry h 5 = 0 at hlo5
  change carry h (N-5) = 1 at hhi5
  change carry k 5 = 0 at klo5
  change carry k (N-5) = 1 at khi5
  obtain ⟨u7, w7, n7⟩ := neighbour_widths U W N hU hW hNN
  have u6 : 6 < U := Nat.lt_of_lt_of_le (by decide : 6 < 7) u7
  have w6 : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) w7
  have n5 : 5 < N := Nat.lt_of_lt_of_le (by decide : 5 < 7) n7
  have n6 : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) n7
  have ga : Admissible W g := NormalizationBridge.admissible_next q U ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ea
  have haK : Admissible N k := by
    simpa only [nextWidth, hc1, if_true] using
      NormalizationBridge.admissible_next h N haH
  have qb := carry_bounded q U ha.2.2.1
  have gb := carry_bounded g W ga.2.2.1
  have eb := carry_bounded e N ea.2.2.1
  have hb := carry_bounded h N haH.2.2.1
  have kb := carry_bounded k N haK.2.2.1
  have qlo6 : carry q 6 = 0 := by
    change (q 5+carry q 5)/10 = 0
    simp only [h5, qlo5, Nat.reduceAdd, Nat.reduceDiv]
  have glo6 : carry g 6 = 1 := by
    change (g 5+carry g 5)/10 = 1
    simp only [hg5, glo5, Nat.reduceAdd, Nat.reduceDiv]
  have qlo7 : carry q 7 = q 6/10 := by
    change (q 6+carry q 6)/10 = q 6/10
    rw [qlo6, Nat.add_zero]
  have glo7 : carry g 7 = (g 6+1)/10 := by
    change (g 6+carry g 6)/10 = (g 6+1)/10
    rw [glo6]
  have qback6 : carry q (U-6) = (q 6+carry q (U-7))/10 := by
    simpa only [Nat.reduceAdd] using backward_at q U 6 u6 ha.2.2.2.1
  have gback6 : carry g (W-6) = (g 6+carry g (W-7))/10 := by
    simpa only [Nat.reduceAdd] using backward_at g W 6 w6 ga.2.2.2.1
  have eqG : g 6+10*carry q 7 = q 6+7+carry q (U-6) := by
    have hh := next_column_overflow_interior q U 6 (by decide) u6
      ha.2.2.2.1 hcq
    change g 6+10*(carry q 7+carry q (U-6+1)) =
      q 6+q 5+carry q 6+carry q (U-6) at hh
    simpa only [sixth_overflow_index U u7, qhi5, qlo6, h5,
      Nat.add_zero] using hh
  have eqE : e 6+10*carry g 7 = g 6+8+carry g (W-6) := by
    have hh := next_column_overflow_interior g W 6 (by decide) w6
      ga.2.2.2.1 hcg
    change e 6+10*(carry g 7+carry g (W-6+1)) =
      g 6+g 5+carry g 6+carry g (W-6) at hh
    have hh' : e 6+10*(carry g 7+1) = g 6+17+1+carry g (W-6) := by
      simpa only [sixth_overflow_index W w7, ghi5, glo6, hg5] using hh
    exact seven_growth_shift (e 6) (g 6) (carry g 7) (carry g (W-6)) hh'
  have sourceG : g 6+10*(q 6/10) =
      q 6+7+(q 6+carry q (U-7))/10 := by
    simpa only [qlo7, qback6] using eqG
  have sourceE : e 6+10*((g 6+1)/10) =
      g 6+8+(g 6+carry g (W-7))/10 := by
    simpa only [glo7, gback6] using eqE
  have rbit := qb (U-7) (Nat.sub_le _ _)
  have vbit := gb (W-7) (Nat.sub_le _ _)
  obtain ⟨hElower, hEupper⟩ :=
    seven_source_growth_bounds (q 6) (g 6) (e 6)
      (carry q (U-7)) (carry g (W-7))
      (ha.2.2.1 6 u6) rbit vbit sourceG sourceE
  have elo6 : carry e 6 = 0 := by
    change (e 5+carry e 5)/10 = 0
    simp only [he5, elo5, Nat.reduceAdd, Nat.reduceDiv]
  have elo7 : carry e 7 = e 6/10 := by
    change (e 6+carry e 6)/10 = e 6/10
    rw [elo6, Nat.add_zero]
  have hlo6 : carry h 6 = h 5/10 := by
    change (h 5+carry h 5)/10 = h 5/10
    rw [hlo5, Nat.add_zero]
  have klo6 : carry k 6 = k 5/10 := by
    change (k 5+carry k 5)/10 = k 5/10
    rw [klo5, Nat.add_zero]
  have eback6 : carry e (N-6) = (e 6+carry e (N-7))/10 := by
    simpa only [Nat.reduceAdd] using backward_at e N 6 n6 ea.2.2.2.1
  have hback5 : carry h (N-5) = (h 5+carry h (N-6))/10 := by
    simpa only [Nat.reduceAdd] using backward_at h N 5 n5 haH.2.2.2.1
  have hback6 : carry h (N-6) = (h 6+carry h (N-7))/10 := by
    simpa only [Nat.reduceAdd] using backward_at h N 6 n6 haH.2.2.2.1
  have kback5 : carry k (N-5) = (k 5+carry k (N-6))/10 := by
    simpa only [Nat.reduceAdd] using backward_at k N 5 n5 haK.2.2.2.1
  have kback6 : carry k (N-6) = (k 6+carry k (N-7))/10 := by
    simpa only [Nat.reduceAdd] using backward_at k N 6 n6 haK.2.2.2.1
  have sourceHighH : (h 5+carry h (N-6))/10 = 1 := hback5.symm.trans hhi5
  have sourceHighK : (k 5+carry k (N-6))/10 = 1 := kback5.symm.trans khi5
  have emitH5 : h 5 = 2*7+1+carry e (N-6) := by
    have hh := next_column_no_overflow e N 5 n5 ea.2.2.2.1 hc0
    change h 5+10*(carry e 6+carry e (N-5)) =
      2*e 5+carry e 5+carry e (N-6) at hh
    simpa only [elo6, ehi5, elo5, he5, Nat.zero_add,
      Nat.mul_zero, Nat.add_zero] using hh
  have emitH6 : h 6+10*(carry e 7+carry e (N-6)) =
      2*e 6+carry e (N-7) := by
    have hh := next_column_no_overflow e N 6 n6 ea.2.2.2.1 hc0
    change h 6+10*(carry e 7+carry e (N-6)) =
      2*e 6+carry e 6+carry e (N-7) at hh
    simpa only [elo6, Nat.add_zero] using hh
  have emitK5 : k 5+10*(carry h 6+1) =
      2*h 5+carry h (N-6) := by
    have hh := next_column_no_overflow h N 5 n5 haH.2.2.2.1 hc1
    change k 5+10*(carry h 6+carry h (N-5)) =
      2*h 5+carry h 5+carry h (N-6) at hh
    simpa only [hhi5, hlo5, Nat.add_zero] using hh
  have emitK6 : k 6+10*(carry h 7+carry h (N-6)) =
      2*h 6+carry h 6+carry h (N-7) := by
    change nextColumns h N 6+10*(carry h 7+carry h (N-6)) =
      2*h 6+carry h 6+carry h (N-7)
    simpa only [Nat.reduceAdd, Nat.sub_sub] using
      next_column_no_overflow h N 6 n6 haH.2.2.2.1 hc1
  have emitM5 : m 5+10*(carry k 6+1) =
      2*k 5+carry k (N-6) := by
    have hh := next_column_no_overflow k N 5 n5 haK.2.2.2.1 hc2
    change m 5+10*(carry k 6+carry k (N-5)) =
      2*k 5+carry k 5+carry k (N-6) at hh
    simpa only [khi5, klo5, Nat.add_zero] using hh
  have emitM6 : m 6+10*(carry k 7+carry k (N-6)) =
      2*k 6+carry k 6+carry k (N-7) := by
    change nextColumns k N 6+10*(carry k 7+carry k (N-6)) =
      2*k 6+carry k 6+carry k (N-7)
    simpa only [Nat.reduceAdd, Nat.sub_sub] using
      next_column_no_overflow k N 6 n6 haK.2.2.2.1 hc2
  have scalarBits :
      carry e 7 ≤ 1 ∧ carry h 6 ≤ 1 ∧ carry h 7 ≤ 1 ∧
      carry k 6 ≤ 1 ∧ carry k 7 ≤ 1 ∧
      carry e (N-6) ≤ 1 ∧ carry e (N-7) ≤ 1 ∧
      carry h (N-6) ≤ 1 ∧ carry h (N-7) ≤ 1 ∧
      carry k (N-6) ≤ 1 ∧ carry k (N-7) ≤ 1 :=
    ⟨eb 7 n7, hb 6 (Nat.le_of_lt n6), hb 7 n7,
      kb 6 (Nat.le_of_lt n6), kb 7 n7,
      eb (N-6) (Nat.sub_le _ _), eb (N-7) (Nat.sub_le _ _),
      hb (N-6) (Nat.sub_le _ _), hb (N-7) (Nat.sub_le _ _),
      kb (N-6) (Nat.sub_le _ _), kb (N-7) (Nat.sub_le _ _)⟩
  have scalarForward :
      carry e 7 = e 6/10 ∧ carry h 6 = h 5/10 ∧
      carry h 7 = (h 6+carry h 6)/10 ∧ carry k 6 = k 5/10 ∧
      carry k 7 = (k 6+carry k 6)/10 :=
    ⟨elo7, hlo6, rfl, klo6, rfl⟩
  have scalarBack :
      carry e (N-6) = (e 6+carry e (N-7))/10 ∧
      carry h (N-6) = (h 6+carry h (N-7))/10 ∧
      carry k (N-6) = (k 6+carry k (N-7))/10 :=
    ⟨eback6, hback6, kback6⟩
  have scalarHigh :
      (h 5+carry h (N-6))/10 = 1 ∧
      (k 5+carry k (N-6))/10 = 1 := ⟨sourceHighH, sourceHighK⟩
  have scalarEmissions :
      h 5 = 2*7+1+carry e (N-6) ∧
      h 6+10*(carry e 7+carry e (N-6)) = 2*e 6+carry e (N-7) ∧
      k 5+10*(carry h 6+1) = 2*h 5+carry h (N-6) ∧
      k 6+10*(carry h 7+carry h (N-6)) =
        2*h 6+carry h 6+carry h (N-7) ∧
      m 5+10*(carry k 6+1) = 2*k 5+carry k (N-6) ∧
      m 6+10*(carry k 7+carry k (N-6)) =
        2*k 6+carry k 6+carry k (N-7) :=
    ⟨emitH5, emitH6, emitK5, emitK6, emitM5, emitM6⟩
  have scalarSmall : m 5 ≤ 9 ∧ m 6 ≤ 9 := ⟨hlow 5 n5, hlow 6 n6⟩
  have hallowed :=
    (ZeroGapMarkerNeighbourArithmetic.marker_neighbour_restrictions
      7 (e 6) (h 5) (h 6) (k 5) (k 6) (m 5) (m 6)
      (carry e 7) (carry h 6) (carry h 7) (carry k 6) (carry k 7)
      (carry e (N-6)) (carry e (N-7))
      (carry h (N-6)) (carry h (N-7))
      (carry k (N-6)) (carry k (N-7))
      (Or.inr rfl) hElower hEupper scalarBits scalarForward scalarBack
      scalarHigh scalarEmissions scalarSmall).2 rfl
  obtain ⟨hsource, hinlet⟩ :=
    seven_source_pullback (q 6) (g 6) (e 6)
      (carry q (U-7)) (carry g (W-7))
      rbit vbit sourceG sourceE hallowed
  exact ⟨hsource, hallowed, hinlet⟩

#print axioms physical_empty_seven_marker_ports
#print axioms physical_empty_seven_marker_neighbours

end P196.Actual196NongrowthAdjacency.ZeroGapEmptySevenMarkerNeighbours
