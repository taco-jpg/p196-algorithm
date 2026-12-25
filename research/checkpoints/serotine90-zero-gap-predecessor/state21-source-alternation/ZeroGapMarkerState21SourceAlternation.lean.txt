import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit

/-!
Pull an actual state-21 nine strip back through the SAME two growth steps.
The accepted source-pair theorem supplies the first source-neighbour cases.
No product graph, generic inverse census, or actual-196 membership is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation

open DecimalDigits FoldedDecimal
open ZeroGapMarkerState21NineStrip (State21Ports)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private def GrowthBoundary (g : Nat → Nat) (W i : Nat) : Prop :=
  g (i-1) = 9 ∧ carry g i = 1 ∧ carry g (W-i) = 0

private theorem growth_index_data (W i : Nat) (hi0 : 0 < i) (hi : i < W) :
    i-1 < W ∧ W-(i-1) = W-i+1 ∧ W-1-(i-1) = W-i ∧
      W-1-i = W-(i+1) := by
  omega

private theorem zero_after_nine (b : Nat) (h : (9+b)/10 = 0) : b = 0 := by
  omega

private theorem zero_quotient_small (a b : Nat) (h : (a+b)/10 = 0) :
    a ≤ 9 := by
  omega

private theorem nine_growth_inverse (a t : Nat)
    (ha : a ≤ 9) (h : 9+10*t = a+10) : a = 9 ∧ t = 1 := by
  omega

private theorem growth_current_data
    (g : Nat → Nat) (W i : Nat) (ha : Admissible W g)
    (hi0 : 0 < i) (hi : i < W) (hc : carry g W = 1)
    (hp : GrowthBoundary g W i) :
    g i ≤ 9 ∧
      nextColumns g W i + 10*carry g (i+1) = g i+10 := by
  obtain ⟨hprev, hlo, hin⟩ := hp
  obtain ⟨hprevIn, hcut, hinCut, _⟩ := growth_index_data W i hi0 hi
  have hbackPrev :=
    (folded_carry_transition g W (i-1) hprevIn ha.2.2.2.1).2
  have houter : carry g (W-i+1) = 0 := by
    simpa only [hcut, hinCut, hprev, hin] using hbackPrev
  have hback := (folded_carry_transition g W i hi ha.2.2.2.1).2
  rw [hin] at hback
  have hsmall : g i ≤ 9 :=
    zero_quotient_small (g i) (carry g (W-1-i)) hback.symm
  have he := next_column_overflow_interior g W i hi0 hi ha.2.2.2.1 hc
  have hout : nextColumns g W i + 10*carry g (i+1) = g i+10 := by
    simpa only [houter, hprev, hlo, hin, Nat.add_zero, Nat.add_assoc] using he
  exact ⟨hsmall, hout⟩

private theorem growth_nine_step
    (g : Nat → Nat) (W i : Nat) (ha : Admissible W g)
    (hi0 : 0 < i) (hi : i < W) (hc : carry g W = 1)
    (hp : GrowthBoundary g W i) (h9 : nextColumns g W i = 9) :
    GrowthBoundary g W (i+1) := by
  obtain ⟨hsmall, he⟩ := growth_current_data g W i ha hi0 hi hc hp
  rw [h9] at he
  obtain ⟨hg9, hlo⟩ := nine_growth_inverse (g i) (carry g (i+1)) hsmall he
  have hreflect := (growth_index_data W i hi0 hi).2.2.2
  have hback := (folded_carry_transition g W i hi ha.2.2.2.1).2
  rw [hp.2.2, hg9, hreflect] at hback
  have hin : carry g (W-(i+1)) = 0 :=
    zero_after_nine (carry g (W-(i+1))) hback.symm
  refine ⟨?_, hlo, hin⟩
  simpa only [Nat.add_sub_cancel] using hg9

private theorem strip_offset_step (u v d : Nat)
    (huv : u ≤ v) (hd : d+1 ≤ v-u) :
    u ≤ u+d ∧ u+d < v ∧ d ≤ v-u := by
  omega

private theorem strip_offset_at (u v i : Nat) (hui : u ≤ i) (hiv : i ≤ v) :
    u+(i-u) = i ∧ i-u ≤ v-u := by
  omega

private theorem growth_nine_strip
    (g : Nat → Nat) (W u v : Nat) (ha : Admissible W g)
    (hu0 : 0 < u) (huv : u ≤ v) (hv : v < W)
    (hc : carry g W = 1) (hp : GrowthBoundary g W u)
    (hstrip : ∀ i, u ≤ i → i < v → nextColumns g W i = 9) :
    ∀ i, u ≤ i → i ≤ v → GrowthBoundary g W i := by
  have hoffset : ∀ d, d ≤ v-u → GrowthBoundary g W (u+d) := by
    intro d
    induction d with
    | zero =>
        intro _
        exact hp
    | succ d ih =>
        intro hd
        obtain ⟨hudi, hdiv, hdprev⟩ := strip_offset_step u v d huv hd
        exact growth_nine_step g W (u+d) ha
          (Nat.lt_of_lt_of_le hu0 hudi) (Nat.lt_trans hdiv hv) hc
          (ih hdprev) (hstrip (u+d) hudi hdiv)
  intro i hui hiv
  obtain ⟨hpos, hbound⟩ := strip_offset_at u v i hui hiv
  simpa only [hpos] using hoffset (i-u) hbound

private theorem source_emission_reduce (a B p r t : Nat)
    (h : 9+10*(t+p) = B+(a+9*p)+p+r) :
    B+a+r = 9+10*t := by
  omega

/-- Reuse the accepted non-nine carry-reset theorem. The actual nine
emission itself excludes the exceptional source coefficient nine. -/
private theorem source_nine_scalar
    (a B p r s t : Nat)
    (ha : a = 4 ∨ a = 5) (hB : B ≤ 18)
    (hp : p ≤ 1) (hr : r ≤ 1) (hs : s ≤ 1)
    (hlo : t = (B+p)/10) (hhi : r = (B+s)/10)
    (he : B+a+r = 9+10*t) :
    B = (9-a)+9*t ∧ t = r := by
  have hnine : B ≠ 9 := by
    intro h9
    rcases ha with ha4 | ha5 <;> omega
  have hreset : (B+p)/10 = (B+s)/10 := by
    by_cases heq : (B+p)/10 = (B+s)/10
    · exact heq
    · exact False.elim (hnine
        ((IncomingCarry.column_transfer_ne_iff B p s hB hp hs).mp heq).2)
  have htr : t = r := hlo.trans (hreset.trans hhi.symm)
  exact ⟨by omega, htr⟩

private theorem source_step_index (L i : Nat) (hi : i+1 < L) :
    L-(i+1)+1 = L-i := by
  omega

private theorem source_nine_step
    (q : Nat → Nat) (L i a : Nat) (ha : Admissible L q)
    (hi : i+1 < L) (hc : carry q L = 1)
    (hphase : a = 4 ∨ a = 5)
    (hprev : q i = a+9*carry q (i+1))
    (hmatch : carry q (i+1) = carry q (L-i))
    (hg : nextColumns q L (i+1) = 9) :
    q (i+1) = (9-a)+9*carry q (i+1+1) ∧
      carry q (i+1+1) = carry q (L-(i+1)) := by
  have hshift := source_step_index L i hi
  have he := next_column_overflow_interior q L (i+1)
    (Nat.succ_pos i) hi ha.2.2.2.1 hc
  rw [hg, Nat.add_sub_cancel, hshift, ← hmatch, hprev] at he
  have hlinear := source_emission_reduce a (q (i+1)) (carry q (i+1))
    (carry q (L-(i+1))) (carry q (i+1+1)) he
  have htrans := folded_carry_transition q L (i+1) hi ha.2.2.2.1
  exact source_nine_scalar a (q (i+1)) (carry q (i+1))
    (carry q (L-(i+1))) (carry q (L-1-(i+1))) (carry q (i+1+1))
    hphase (ha.2.2.1 (i+1) hi)
    (carry_bounded q L ha.2.2.1 (i+1) (Nat.le_of_lt hi))
    (carry_bounded q L ha.2.2.1 (L-(i+1)) (Nat.sub_le _ _))
    (carry_bounded q L ha.2.2.1 (L-1-(i+1))
      (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))
    htrans.1 htrans.2 hlinear

private theorem alternating_phase_step (d : Nat) :
    ((if d%2 = 0 then 4 else 5) = 4 ∨
      (if d%2 = 0 then 4 else 5) = 5) ∧
    9-(if d%2 = 0 then 4 else 5) =
      (if (d+1)%2 = 0 then 4 else 5) := by
  by_cases heven : d%2 = 0
  · have hnext : (d+1)%2 ≠ 0 := by omega
    simpa only [if_pos heven, if_neg hnext] using
      (show ((4 : Nat) = 4 ∨ 4 = 5) ∧ 9-4 = 5 from ⟨Or.inl rfl, rfl⟩)
  · have hnext : (d+1)%2 = 0 := by omega
    simpa only [if_neg heven, if_pos hnext] using
      (show ((5 : Nat) = 4 ∨ 5 = 5) ∧ 9-5 = 4 from ⟨Or.inr rfl, rfl⟩)

private theorem source_offset_step (L j v d : Nat)
    (hv : v ≤ L) (hd : d+1 < v-j) :
    d < v-j ∧ j+1 ≤ j+d+1 ∧ j+d+1 < v ∧ j+d+1 < L := by
  omega

private theorem source_offset_at (j v i : Nat) (hji : j ≤ i) (hiv : i < v) :
    j+(i-j) = i ∧ i-j < v-j := by
  omega

private theorem source_alternating_strip
    (q : Nat → Nat) (L j v : Nat) (ha : Admissible L q)
    (hv : v ≤ L) (hc : carry q L = 1)
    (hfour : q j = 4) (hlo : carry q (j+1) = 0)
    (hhi : carry q (L-j) = 0)
    (hg : ∀ i, j+1 ≤ i → i < v → nextColumns q L i = 9) :
    ∀ i, j ≤ i → i < v →
      q i = (if (i-j)%2 = 0 then 4 else 5)+9*carry q (i+1) ∧
      carry q (i+1) = carry q (L-i) := by
  have hoffset : ∀ d, d < v-j →
      q (j+d) = (if d%2 = 0 then 4 else 5)+9*carry q (j+d+1) ∧
      carry q (j+d+1) = carry q (L-(j+d)) := by
    intro d
    induction d with
    | zero =>
        intro _
        change q j = 4+9*carry q (j+1) ∧
          carry q (j+1) = carry q (L-j)
        rw [hfour, hlo, hhi]
        exact ⟨rfl, rfl⟩
    | succ d ih =>
        intro hd
        obtain ⟨hdprev, hji, hiv, hiL⟩ := source_offset_step L j v d hv hd
        obtain ⟨hprev, hmatch⟩ := ih hdprev
        obtain ⟨hphase, hflip⟩ := alternating_phase_step d
        have hs := source_nine_step q L (j+d)
          (if d%2 = 0 then 4 else 5) ha hiL hc hphase hprev hmatch
          (hg (j+d+1) hji hiv)
        constructor
        · simpa only [hflip, Nat.add_assoc] using hs.1
        · simpa only [Nat.add_assoc] using hs.2
  intro i hji hiv
  obtain ⟨hpos, hbound⟩ := source_offset_at j v i hji hiv
  simpa only [hpos] using hoffset (i-j) hbound

private theorem marker_index_data (L j : Nat) (hj0 : 6 ≤ j) (hj : j < L-4) :
    4 ≤ j ∧ 5 ≤ j ∧ j+1 < L ∧ 0 < j+2 := by
  omega

private theorem successor_reflection (L j : Nat) :
    L-1-(j+1) = L-(j+2) := by
  omega

private theorem successor_previous (j : Nat) : j+2-1 = j+1 := by
  omega

private theorem seed_nine (A G r : Nat)
    (hA : A = 5 ∨ A = 14) (hr : r ≤ 1)
    (h : G+10*(A/10) = A+4+(A+r)/10) : G = 9 := by
  rcases hA with h5 | h14 <;> omega

private theorem seed_high_zero (b : Nat)
    (h : 4+10*(1+1) = 9+(4+10)+1+b) : b = 0 := by
  omega

/-- Reuse the accepted first source-neighbour cases, then expose their
actual source and first-growth carry boundaries. -/
private theorem physical_marker_seed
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
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
      (q (j+1) = 5 ∨ q (j+1) = 14) ∧
      carry q (j+1) = 0 ∧ carry q (L-j) = 0 ∧
      GrowthBoundary g W (j+2) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  change carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 → _
  intro hc0 hc1 hc2 hsmall hEfour
  have hpair :=
    ZeroGapMarkerState21SourceNeighbours.physical_four_marker_source_two_neighbours
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  have hAset : q (j+1) = 5 ∨ q (j+1) = 14 := by
    rcases hpair with h5 | h14
    · exact Or.inl h5.1
    · exact Or.inr h14.1
  obtain ⟨hj4, hj5, hiQ, hu0⟩ := marker_index_data L j hj0 hj
  obtain ⟨hcq, hW, qp, hcg, hN, gp, _, _, _, _, _, _, _⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hj5 hj hx hpre
  obtain ⟨_, _, hgj⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  change g j = q j+10 at hgj
  have hLleW : L ≤ W := by
    rw [hW]
    exact Nat.le_succ L
  have hiG : j+1 < W := Nat.lt_of_lt_of_le hiQ hLleW
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have qloj : carry q j = 1 := (qp j hj4 (Nat.le_refl j)).1
  have qhij : carry q (L-j) = 0 := (qp j hj4 (Nat.le_refl j)).2
  have gloj : carry g j = 0 := (gp j hj4 (Nat.le_refl j)).1
  have ghij : carry g (W-j) = 1 := (gp j hj4 (Nat.le_refl j)).2
  have qlo1 : carry q (j+1) = 0 := by
    change (q j+carry q j)/10 = 0
    rw [qloj, hfour]
  have glo1 : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    rw [gloj, hgj, hfour]
  have qlo2 : carry q (j+2) = q (j+1)/10 := by
    change (q (j+1)+carry q (j+1))/10 = q (j+1)/10
    rw [qlo1, Nat.add_zero]
  have qback1 : carry q (L-(j+1)) =
      (q (j+1)+carry q (L-(j+2)))/10 := by
    simpa only [successor_reflection L j] using
      (folded_carry_transition q L (j+1) hiQ ha.2.2.2.1).2
  have eqG : g (j+1)+10*carry q (j+2) =
      q (j+1)+4+carry q (L-(j+1)) := by
    have hh := next_column_overflow_interior q L (j+1)
      (Nat.succ_pos j) hiQ ha.2.2.2.1 hcq
    change g (j+1)+10*(carry q (j+2)+carry q (L-(j+1)+1)) =
      q (j+1)+q (j+1-1)+carry q (j+1)+carry q (L-(j+1)) at hh
    rw [source_step_index L j hiQ, Nat.add_sub_cancel,
      qhij, qlo1, hfour, Nat.add_zero] at hh
    exact hh
  have eqG' : g (j+1)+10*(q (j+1)/10) =
      q (j+1)+4+(q (j+1)+carry q (L-(j+2)))/10 := by
    simpa only [qlo2, qback1] using eqG
  have hg9 : g (j+1) = 9 := seed_nine (q (j+1)) (g (j+1))
    (carry q (L-(j+2))) hAset
    (carry_bounded q L ha.2.2.1 (L-(j+2)) (Nat.sub_le _ _)) eqG'
  have glo2 : carry g (j+2) = 1 := by
    change (g (j+1)+carry g (j+1))/10 = 1
    rw [hg9, glo1]
  have gback1 := (folded_carry_transition g W (j+1) hiG ga.2.2.2.1).2
  rw [successor_reflection W j, hg9] at gback1
  have ghigh1 : carry g (W-(j+1)) = 0 := by
    have hh := next_column_overflow_interior g W (j+1)
      (Nat.succ_pos j) hiG ga.2.2.2.1 hcg
    change e (j+1)+10*(carry g (j+2)+carry g (W-(j+1)+1)) =
      g (j+1)+g (j+1-1)+carry g (j+1)+carry g (W-(j+1)) at hh
    rw [source_step_index W j hiG, Nat.add_sub_cancel,
      hEfour, glo2, ghij, hg9, hgj, hfour, glo1] at hh
    exact seed_high_zero (carry g (W-(j+1))) hh
  have ghigh2 : carry g (W-(j+2)) = 0 := by
    rw [ghigh1] at gback1
    exact zero_after_nine (carry g (W-(j+2))) gback1.symm
  have hseed : GrowthBoundary g W (j+2) := by
    refine ⟨?_, glo2, ghigh2⟩
    simpa only [successor_previous j] using hg9
  exact ⟨hcq, hW, hcg, hN, hAset, qlo1, qhij, hseed⟩

private theorem right_marker_indices (L j : Nat)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hnot : ¬ 2*j+1 ≤ L) :
    j < L ∧ 4 ≤ L-1-j ∧ L-1-j < j := by
  omega

private theorem odd_marker_indices (L j : Nat)
    (hj0 : 6 ≤ j) (hL : L = 2*j+1) :
    j+1 < L ∧ 4 ≤ j-1 ∧ j-1 < j ∧ L-1-(j+1) = j-1 := by
  omega

private theorem strict_marker_left (L j : Nat)
    (hleft : 2*j+1 ≤ L) (hne : L ≠ 2*j+1) : 2*j+2 ≤ L := by
  omega

private theorem first_neighbour_not_nine (A : Nat) (hA : A = 5 ∨ A = 14) :
    A ≠ 9 := by
  omega

/-- The source symmetry and the accepted first-neighbour cases place the
state-21 starting cut in the left half, without a divisibility assumption. -/
private theorem marker_left_geometry
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (hj0 : 6 ≤ j) (hj : j < L-4)
    (hfour : q j = 4) (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hA : q (j+1) = 5 ∨ q (j+1) = 14) :
    2*j+2 ≤ L := by
  have hleft : 2*j+1 ≤ L := by
    by_cases hl : 2*j+1 ≤ L
    · exact hl
    · obtain ⟨hjL, hr4, hrj⟩ := right_marker_indices L j hj0 hj hl
      have hs := ha.2.2.2.1 j hjL
      have h9 := hpre (L-1-j) hr4 hrj
      exact False.elim ((by decide : ¬ (4 : Nat) = 9)
        (hfour.symm.trans (hs.trans h9)))
  have hne : L ≠ 2*j+1 := by
    intro hL
    obtain ⟨hi, hp4, hpj, hmirror⟩ := odd_marker_indices L j hj0 hL
    have hs := ha.2.2.2.1 (j+1) hi
    have h9 := hpre (j-1) hp4 hpj
    have hA9 : q (j+1) = 9 := by
      simpa only [hmirror, h9] using hs
    exact first_neighbour_not_nine (q (j+1)) hA hA9
  exact strict_marker_left L j hleft hne

private theorem source_strip_indices (L W j v : Nat)
    (hW : W = L+1) (huv : j+2 ≤ v) (hv : v ≤ L) :
    0 < j+2 ∧ v < W := by
  omega

private theorem preceding_strip_index (j v i : Nat)
    (hji : j+1 ≤ i) (hiv : i < v) :
    j+2 ≤ i+1 ∧ i+1 ≤ v := by
  omega

private theorem source_strip_from_seed
    (q : Nat → Nat) (L j v : Nat) (ha : Admissible L q)
    (hcq : carry q L = 1) (hW : nextWidth q L = L+1)
    (hcg : carry (nextColumns q L) (nextWidth q L) = 1)
    (hfour : q j = 4) (qlo : carry q (j+1) = 0)
    (qhi : carry q (L-j) = 0)
    (hp : GrowthBoundary (nextColumns q L) (nextWidth q L) (j+2))
    (huv : j+2 ≤ v) (hv : v ≤ L)
    (hstrip : ∀ i, j+2 ≤ i → i < v →
      nextColumns (nextColumns q L) (nextWidth q L) i = 9) :
    (∀ i, j+1 ≤ i → i < v → nextColumns q L i = 9) ∧
    (∀ i, j+2 ≤ i → i ≤ v →
      carry (nextColumns q L) i = 1 ∧
      carry (nextColumns q L) (nextWidth q L-i) = 0) ∧
    (∀ i, j ≤ i → i < v →
      q i = (if (i-j)%2 = 0 then 4 else 5)+9*carry q (i+1) ∧
      carry q (i+1) = carry q (L-i)) := by
  let g := nextColumns q L
  let W := nextWidth q L
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  obtain ⟨hu0, hvW⟩ := source_strip_indices L W j v hW huv hv
  have hports := growth_nine_strip g W (j+2) v ga hu0 huv hvW hcg hp hstrip
  have hg9 : ∀ i, j+1 ≤ i → i < v → g i = 9 := by
    intro i hji hiv
    obtain ⟨hstart, hend⟩ := preceding_strip_index j v i hji hiv
    simpa only [Nat.add_sub_cancel] using (hports (i+1) hstart hend).1
  refine ⟨hg9, ?_, ?_⟩
  · intro i hui hiv
    exact (hports i hui hiv).2
  · exact source_alternating_strip q L j v ha hv hcq hfour qlo qhi hg9

/-- A supplied nine strip in the actual second growth pulls back to
first-growth nines, closed low-one/high-zero boundaries, and alternating
source residues four and five with their actual binary carry choices. -/
theorem physical_four_marker_source_nine_strip
    (q : Nat → Nat) (L j v : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) (huv : j+2 ≤ v) (hv : v ≤ L) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    (∀ i, j+1 ≤ i → i < v → g i = 9) ∧
    (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) ∧
    (∀ i, j ≤ i → i < v →
      q i = (if (i-j)%2 = 0 then 4 else 5)+9*carry q (i+1) ∧
      carry q (i+1) = carry q (L-i)) := by
  dsimp only
  intro hc0 hc1 hc2 hsmall hEfour hstrip
  obtain ⟨hcq, hW, hcg, _, _, qlo, qhi, hp⟩ :=
    physical_marker_seed q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hEfour
  exact source_strip_from_seed q L j v ha hcq hW hcg hfour qlo qhi hp
    huv hv hstrip

private theorem four_next_low (b : Nat) (hb : b ≤ 1) : (4+b)/10 = 0 := by
  omega

private theorem nine_output_next_low (b : Nat) (hb : b ≤ 1)
    (h : (9+b)%10+(9+1)%10 = 9) : (9+b)/10 = 0 := by
  omega

/-- This boundary bridge is private in the preceding accepted modules.
It uses the existing physical emission formula, not a new scalar census. -/
private theorem actual_low_after_nine
    (q : Nat → Nat) (N i : Nat) (ha : Admissible N q)
    (hi : i < N) (hc : carry q N = 0)
    (hq : q i = 9) (hin : carry q (N-1-i) = 1)
    (hout : nextColumns q N i = 9) :
    carry q (i+1) = 0 := by
  have hb := carry_bounded q N ha.2.2.1 i (Nat.le_of_lt hi)
  have he := folded_emission_no_overflow q N i hi ha.2.2.2.1 hc
  rw [hq, hin, hout] at he
  have hs := nine_output_next_low (carry q i) hb he.symm
  change (q i+carry q i)/10 = 0
  simpa only [hq] using hs

private theorem marker_inside_next_width (L j N : Nat)
    (hj : j < L-4) (hN : N = L+2) : j+1 < N := by
  omega

private theorem left_start_width (L j N : Nat)
    (hj : 2*j+2 ≤ L) (hN : N = L+2) : 2*(j+2) ≤ N := by
  omega

private theorem centre_source_bound (L j N v : Nat)
    (hj0 : 6 ≤ j) (hN : N = L+2)
    (huv : j+2 ≤ v) (hcentre : 2*v < N) : v ≤ L := by
  omega

private theorem centre_collision_index (L W N v : Nat)
    (hW : W = L+1) (hN : N = L+2)
    (hcentre : 2*v < N) (hnot : ¬ 2*v ≤ L) : W-v = v := by
  omega

/-- The finite physical exit exists without an added left-half premise.
Its SAME first-growth low/high carries exclude the odd centre of e, giving
2*v <= L. The source centre itself is not excluded. -/
theorem physical_four_marker_source_centre_exit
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
    ∃ v, j+2 ≤ v ∧ 2*v ≤ L ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → State21Ports e N i) ∧
      (∀ i, j+2 ≤ i → i < v →
        nextColumns e N i = 9 ∧
        nextColumns (nextColumns e N) N i = 9 ∧
        nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
      (e v = 14 ∨ e v = 17 ∨ e v = 18) ∧
      (∀ i, j+1 ≤ i → i < v → g i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) ∧
      (∀ i, j ≤ i → i < v →
        q i = (if (i-j)%2 = 0 then 4 else 5)+9*carry q (i+1) ∧
        carry q (i+1) = carry q (L-i)) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → e (j+1) = 4 → _
  intro hc0 hc1 hc2 hsmall hEfour
  obtain ⟨hcq, hW, hcg, hN, hA, qlo, qhi, hseed⟩ :=
    physical_marker_seed q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hEfour
  have hleft := marker_left_geometry q L j ha hj0 hj hfour hpre hA
  have hu : 2*(j+2) ≤ N := left_start_width L j N hleft hN
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ea
  have haK : Admissible N k := by
    have hcH : carry h N = 0 := hc1
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  have hforced :=
    ZeroGapMarkerNeighbourRestrictions.physical_four_marker_next_four
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  change h (j+1) = 9 ∧ k (j+1) = 9 ∧ m (j+1) = 9 ∧
    carry e (N-(j+2)) = 1 ∧ carry h (N-(j+2)) = 1 ∧
    carry k (N-(j+2)) = 1 at hforced
  obtain ⟨hh9, hk9, hm9, ehi, hhi, khi⟩ := hforced
  have hi1 : j+1 < N := marker_inside_next_width L j N hj hN
  have elo : carry e (j+2) = 0 := by
    have hb := carry_bounded e N ea.2.2.1 (j+1) (Nat.le_of_lt hi1)
    change (e (j+1)+carry e (j+1))/10 = 0
    rw [hEfour]
    exact four_next_low (carry e (j+1)) hb
  have hlo : carry h (j+2) = 0 :=
    actual_low_after_nine h N (j+1) haH hi1 hc1 hh9
      (by simpa only [successor_reflection N j] using hhi) hk9
  have klo : carry k (j+2) = 0 :=
    actual_low_after_nine k N (j+1) haK hi1 hc2 hk9
      (by simpa only [successor_reflection N j] using khi) hm9
  have hp : State21Ports e N (j+2) := ⟨elo, hlo, klo, ehi, hhi, khi⟩
  obtain ⟨v, huv, hcentre, hnine, hstrip, hports, hout, hlabels⟩ :=
    ZeroGapMarkerState21CentreExit.physical_state21_centre_exit
      e N (j+2) ea hc0 hc1 hc2 hsmall hu hp
  have hvL : v ≤ L := centre_source_bound L j N v hj0 hN huv hcentre
  obtain ⟨hgstrip, hgports, hqstrip⟩ :=
    source_strip_from_seed q L j v ha hcq hW hcg hfour qlo qhi hseed huv hvL hstrip
  change (∀ i, j+1 ≤ i → i < v → g i = 9) at hgstrip
  change (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) at hgports
  have hstrong : 2*v ≤ L := by
    by_cases hb : 2*v ≤ L
    · exact hb
    · have hcollision := centre_collision_index L W N v hW hN hcentre hb
      have hgp := hgports v huv (Nat.le_refl v)
      have hzero : carry g v = 0 := by
        simpa only [hcollision] using hgp.2
      exact False.elim (Nat.zero_ne_one (hzero.symm.trans hgp.1))
  exact ⟨v, huv, hstrong, hnine, hstrip, hports, hout, hlabels,
    hgstrip, hgports, hqstrip⟩

#print axioms physical_four_marker_source_nine_strip
#print axioms physical_four_marker_source_centre_exit

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation
