import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback

/-!
The first possible seven-gap F8/exit10 boundary has a fixed three-column
interior, while both endpoint carries remain literal source carries.
No preceding growth edge or fixed-word realization is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix

open DecimalDigits FoldedDecimal
open ZeroGapFourMarkerNextSevenEight ZeroGapSevenEightNextNine
open ZeroGapSevenEightNineStrip ZeroGapSevenEightSourceEntranceLift
open ZeroGapSevenEightGrowthNineStrip ZeroGapSevenEightEvenSourceCentre
open ZeroGapSevenEightEvenSourcePullback

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Both endpoint bits belong to the same original source q. -/
def SeventhBoundarySourceSuffix (q : Nat → Nat) (j v : Nat) : Prop :=
  q (j+2) = 7+9*carry q (j+3) ∧
  q (j+3) = 5 ∧ q (j+4) = 9 ∧ q (j+5) = 13 ∧
  q (j+6) = 2+9*carry q v

private theorem cancel_right_shift
    (G A B p r u a : Nat) (hB : B = a+9*r)
    (he : G+10*(p+r) = A+B+r+u) :
    G+10*p = A+a+u := by
  omega

private theorem cancel_left_shift
    (G B A p h u r a : Nat) (hB : B = a+9*r) (hp : p = r)
    (he : G+10*(p+h) = B+A+u+r) :
    G+10*h = a+A+u := by
  omega

private theorem last_column
    (Y a b h c k : Nat)
    (hY : Y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hh : h ≤ 1) (hc : c ≤ 1) (hk : k ≤ 1)
    (hlo : b = (Y+a)/10) (hhi : h = (Y+c)/10)
    (he : 6+9*k+10*h = 2+Y+b) :
    k = 0 ∧ b = h ∧ Y = 4+9*h := by
  have hk0 : k = 0 := by omega
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with hh0 | hh1
  · exact ⟨hk0, by omega, by omega⟩
  · exact ⟨hk0, by omega, by omega⟩

private theorem preceding_column
    (X a b h z k : Nat)
    (hX : X ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hh : h ≤ 1) (hz : z ≤ 1) (hk : k ≤ 1)
    (hlo : b = (X+a)/10) (hhi : h = (X+z)/10)
    (he : 3+9*k+10*h = 4+X+b) :
    (k = 0 ∧ X = 9 ∧ b = 0 ∧ h = 1 ∧ z = 1 ∧ a = 0) ∨
      (k = 1 ∧ X = 8+9*h ∧ b = h) := by
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with hk0 | hk1
  · left
    have hh1 : h = 1 := by omega
    have hb0 : b = 0 := by omega
    exact ⟨hk0, by omega, hb0, hh1, by omega, by omega⟩
  · right
    have hcases' : h = 0 ∨ h = 1 := by omega
    rcases hcases' with hh0 | hh1
    · exact ⟨hk1, by omega, by omega⟩
    · exact ⟨hk1, by omega, by omega⟩

private theorem good_middle_reduce
    (G A X p b h z : Nat)
    (hX : X = 9) (hp : p = 0) (hb : b = 0) (hz : z = 1)
    (he : G+10*(b+h) = X+A+p+z) :
    G+10*h = A+10 := by
  omega

private theorem good_front
    (A h k1 k2 : Nat) (hh : h ≤ 1) (hk1 : k1 ≤ 1) (hk2 : k2 ≤ 1)
    (he1 : 3+9*k1 = A+7+h)
    (he2 : 6+9*k2+10*h = A+10) :
    A = 5 ∧ h = 0 := by
  omega

private theorem bad_front
    (A t p h z k1 k2 : Nat)
    (hA : A ≤ 18) (ht : t ≤ 1) (hp : p ≤ 1)
    (hh : h ≤ 1) (hz : z ≤ 1) (hk1 : k1 ≤ 1) (hk2 : k2 ≤ 1)
    (hlo : p = (A+t)/10) (hhi : h = (A+z)/10)
    (he1 : 3+9*k1+10*p = A+7+h)
    (he2 : 6+9*k2+10*h = 8+A+p) : False := by
  have hk21 : k2 = 1 := by omega
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with hh0 | hh1
  · have hp0 : p = 0 := by omega
    omega
  · have hp1 : p = 1 := by omega
    omega

private theorem f8_ten_phase_six (delta G : Nat)
    (h : EvenSourceCentreLift 8 delta 6 10 G) : G = 4 := by
  rcases h with hseven | height
  · omega
  · rcases height.2.2 with hthree | hsix
    · omega
    · rcases hsix.2 with hten | htwelve <;> omega


private theorem entry_eight
    (F A B G V p t r D R : Nat)
    (h : SourceEntranceSupport F A B G V p t r D R) (hF : F = 8) :
    G = 12 ∧ B = 7+9*t ∧ r = t := by
  rcases h.2.2 with hseven | height
  · have hbad : (8 : Nat) = 7 := hF.symm.trans hseven.1
    omega
  · obtain ⟨_, _, _, hG, _, _, hB, _⟩ := height
    exact ⟨hG, hB, h.1.symm⟩

private theorem source_window_lt (L j v i : Nat)
    (hL : L = 2*v) (hv : v = j+7) (hi : i ≤ j+6) : i < L := by
  omega

private theorem strip_window_le (W L j v i : Nat)
    (hW : W = L+1) (hL : L = 2*v) (hv : v = j+7)
    (hi : i ≤ j+7) : i ≤ W := by
  omega

private theorem window_geometry (L W j v : Nat)
    (hL : L = 2*v) (hW : W = L+1) (hv : v = j+7) :
    0 < v ∧ v < L ∧ 1 ≤ j+2 ∧ j+2 < v ∧ v ≤ W ∧
      j+2-1 = j+1 ∧ v-1 = j+6 ∧ L-1-v = j+6 ∧
      L-(j+6) = v+1 := by
  omega

private theorem strip_column_bounds (j v i : Nat)
    (hv : v = j+7) (hlo : j+1 ≤ i) (hhi : i ≤ j+6) :
    j+2-1 ≤ i ∧ i < v := by
  omega

private theorem four_phases (j : Nat) :
    growthStripResidue 3 (j+2) (j+3) = 3 ∧
    growthStripResidue 3 (j+2) (j+4) = 6 ∧
    growthStripResidue 3 (j+2) (j+5) = 3 ∧
    growthStripResidue 3 (j+2) (j+6) = 6 := by
  have h3 : j+3-(j+2-1) = 2 := by omega
  have h4 : j+4-(j+2-1) = 3 := by omega
  have h5 : j+5-(j+2-1) = 4 := by omega
  have h6 : j+6-(j+2-1) = 5 := by omega
  simp [growthStripResidue, h3, h4, h5, h6] <;> omega

private theorem actual_growth_step
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hc : carry q L = 1) (hi : i+1 < L) :
    nextColumns q L (i+1)+10*(carry q (i+2)+carry q (L-i)) =
      q (i+1)+q i+carry q (i+1)+carry q (L-(i+1)) := by
  have hprev : i+1-1 = i := by omega
  have hback : L-(i+1)+1 = L-i := by omega
  simpa only [hprev, hback, Nat.add_assoc] using
    next_column_overflow_interior q L (i+1) (Nat.succ_pos i) hi ha.2.2.2.1 hc

private theorem actual_forward_step (q : Nat → Nat) (i : Nat) :
    carry q (i+2) = (q (i+1)+carry q (i+1))/10 := by
  rfl

private theorem actual_backward_step
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q) (hi : i+1 < L) :
    carry q (L-(i+1)) = (q (i+1)+carry q (L-(i+2)))/10 := by
  have hback : L-1-(i+1) = L-(i+2) := by omega
  simpa only [hback, Nat.add_assoc] using
    (folded_carry_transition q L (i+1) hi ha.2.2.2.1).2

/-- The exact first seven-gap F8/exit10 source window. Both endpoint carries
remain actual carries of q; no preceding source edge is posited. -/
theorem physical_f8_seventh_boundary_suffix
    (q : Nat → Nat) (L j v : Nat) (ha : Admissible L q)
    (hcq : carry q L = 1) (hL : L = 2*v) (hv : v = j+7) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    carry g W = 1 →
    SourceEntranceSupport (e (j+1)) (q (j+1)) (q (j+2))
      (g (j+1)) (g (j+2))
      (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
      (carry g (j+3)) (carry g (W-(j+2))) →
    EvenSourceCentreData q L j v →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    e (j+1) = 8 → e v = 10 →
    SeventhBoundarySourceSuffix q j v := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  intro hcg hentry hdata hstrip hF hE
  have hF' : e (j+1) = 8 := hF
  have hE' : e v = 10 := hE
  have hW : W = L+1 := by simp [W, nextWidth, hcq]
  obtain ⟨hv0, hvL, hu, huv, hvW, hseedIndex, hprevIndex, hmirror, hbackC⟩ :=
    window_geometry L W j v hL hW hv
  have haG : Admissible W g := NormalizationBridge.admissible_next q L ha
  obtain ⟨hseed, hB, hr⟩ := entry_eight
    (e (j+1)) (q (j+1)) (q (j+2)) (g (j+1)) (g (j+2))
    (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
    (carry g (j+3)) (carry g (W-(j+2))) hentry hF
  have hseed' : g (j+2-1) = 3+9 := by
    simpa only [hseedIndex] using hseed
  have hgStrip := physical_seven_eight_growth_nine_strip
    g W (j+2) v 3 haG hcg hu huv hvW (Or.inr rfl) hseed' hstrip
  have hphases := four_phases j
  have hphase :
      growthStripResidue (e (j+1)-5) (j+2) (v-1) = 6 := by
    simpa only [hF', hprevIndex] using hphases.2.2.2
  have hlift : EvenSourceCentreLift 8
      (carry (nextColumns e N) (N-v)) 6 10 (g v) := by
    have hactual : EvenSourceCentreLift (e (j+1))
        (carry (nextColumns e N) (N-v))
        (growthStripResidue (e (j+1)-5) (j+2) (v-1)) (e v) (g v) :=
      hdata.2.1
    rw [hphase, hF', hE'] at hactual
    exact hactual
  have hGcentre : g v = 4 := f8_ten_phase_six _ _ hlift
  have hpair := physical_even_source_centre_pair q L v ha hcq hv0 hL
  have hsym : q v = q (j+6) := by
    simpa only [hmirror] using ha.2.2.2.1 v hvL
  have hC : q (j+6) = 2+9*carry q (j+7) := by
    have hcentre : q v = g v/2+9*carry q v := hpair.2
    rw [hGcentre] at hcentre
    simpa only [hv] using hsym.symm.trans hcentre
  have hhighC : carry q (L-(j+6)) = carry q (j+7) := by
    calc
      carry q (L-(j+6)) = carry q (v+1) := congrArg (carry q) hbackC
      _ = carry q v := hpair.1
      _ = carry q (j+7) := congrArg (carry q) hv

  have hi3 : j+3 < L := source_window_lt L j v (j+3) hL hv
    (Nat.add_le_add_left (by decide : 3 ≤ 6) j)
  have hi4 : j+4 < L := source_window_lt L j v (j+4) hL hv
    (Nat.add_le_add_left (by decide : 4 ≤ 6) j)
  have hi5 : j+5 < L := source_window_lt L j v (j+5) hL hv
    (Nat.add_le_add_left (by decide : 5 ≤ 6) j)
  have hi6 : j+6 < L := source_window_lt L j v (j+6) hL hv (Nat.le_refl _)
  have bq := carry_bounded q L ha.2.2.1
  have bg := carry_bounded g W haG.2.2.1

  let B := q (j+2)
  let A := q (j+3)
  let X := q (j+4)
  let Y := q (j+5)
  let C := q (j+6)
  let t := carry q (j+3)
  let p2 := carry q (j+4)
  let p3 := carry q (j+5)
  let p4 := carry q (j+6)
  let c := carry q (j+7)
  let h1 := carry q (L-(j+3))
  let h2 := carry q (L-(j+4))
  let h3 := carry q (L-(j+5))
  let k1 := carry g (j+4)
  let k2 := carry g (j+5)
  let k3 := carry g (j+6)
  let k4 := carry g (j+7)

  have ht : t ≤ 1 := bq _ (Nat.le_of_lt hi3)
  have hp2 : p2 ≤ 1 := bq _ (Nat.le_of_lt hi4)
  have hp3 : p3 ≤ 1 := bq _ (Nat.le_of_lt hi5)
  have hp4 : p4 ≤ 1 := bq _ (Nat.le_of_lt hi6)
  have hc : c ≤ 1 := by
    simpa only [hv] using bq v (Nat.le_of_lt hvL)
  have hh1 : h1 ≤ 1 := bq _ (Nat.sub_le _ _)
  have hh2 : h2 ≤ 1 := bq _ (Nat.sub_le _ _)
  have hh3 : h3 ≤ 1 := bq _ (Nat.sub_le _ _)
  have hk1 : k1 ≤ 1 := bg _ (strip_window_le W L j v (j+4) hW hL hv
    (Nat.add_le_add_left (by decide : 4 ≤ 7) j))
  have hk2 : k2 ≤ 1 := bg _ (strip_window_le W L j v (j+5) hW hL hv
    (Nat.add_le_add_left (by decide : 5 ≤ 7) j))
  have hk3 : k3 ≤ 1 := bg _ (strip_window_le W L j v (j+6) hW hL hv
    (Nat.add_le_add_left (by decide : 6 ≤ 7) j))
  have hk4 : k4 ≤ 1 := bg _ (strip_window_le W L j v (j+7) hW hL hv (Nat.le_refl _))

  have bounds3 := strip_column_bounds j v (j+3) hv
    (Nat.add_le_add_left (by decide : 1 ≤ 3) j)
    (Nat.add_le_add_left (by decide : 3 ≤ 6) j)
  have bounds4 := strip_column_bounds j v (j+4) hv
    (Nat.add_le_add_left (by decide : 1 ≤ 4) j)
    (Nat.add_le_add_left (by decide : 4 ≤ 6) j)
  have bounds5 := strip_column_bounds j v (j+5) hv
    (Nat.add_le_add_left (by decide : 1 ≤ 5) j)
    (Nat.add_le_add_left (by decide : 5 ≤ 6) j)
  have bounds6 := strip_column_bounds j v (j+6) hv
    (Nat.add_le_add_left (by decide : 1 ≤ 6) j) (Nat.le_refl _)
  have g1 : g (j+3) = 3+9*k1 := by
    simpa only [hphases.1, Nat.add_assoc] using (hgStrip.1 (j+3) bounds3.1 bounds3.2).1
  have g2 : g (j+4) = 6+9*k2 := by
    simpa only [hphases.2.1, Nat.add_assoc] using (hgStrip.1 (j+4) bounds4.1 bounds4.2).1
  have g3 : g (j+5) = 3+9*k3 := by
    simpa only [hphases.2.2.1, Nat.add_assoc] using (hgStrip.1 (j+5) bounds5.1 bounds5.2).1
  have g4 : g (j+6) = 6+9*k4 := by
    simpa only [hphases.2.2.2, Nat.add_assoc] using (hgStrip.1 (j+6) bounds6.1 bounds6.2).1

  have loA : p2 = (A+t)/10 := actual_forward_step q (j+2)
  have loX : p3 = (X+p2)/10 := actual_forward_step q (j+3)
  have loY : p4 = (Y+p3)/10 := actual_forward_step q (j+4)
  have hiA : h1 = (A+h2)/10 := actual_backward_step q L (j+2) ha hi3
  have hiX : h2 = (X+h3)/10 := actual_backward_step q L (j+3) ha hi4
  have hiY : h3 = (Y+c)/10 := by
    have h := actual_backward_step q L (j+4) ha hi5
    rw [hhighC] at h
    exact h

  have raw1 := actual_growth_step q L (j+2) ha hcq hi3
  change g (j+3)+10*(p2+carry q (L-(j+2))) = A+B+t+h1 at raw1
  rw [g1, hr] at raw1
  have eq1 : 3+9*k1+10*p2 = A+7+h1 :=
    cancel_right_shift (3+9*k1) A B p2 t h1 7 hB raw1
  have raw2 := actual_growth_step q L (j+3) ha hcq hi4
  change g (j+4)+10*(p3+h1) = X+A+p2+h2 at raw2
  rw [g2] at raw2
  have raw3 := actual_growth_step q L (j+4) ha hcq hi5
  change g (j+5)+10*(p4+h2) = Y+X+p3+h3 at raw3
  rw [g3] at raw3
  have raw4 := actual_growth_step q L (j+5) ha hcq hi6
  change g (j+6)+10*(c+h3) = C+Y+p4+carry q (L-(j+6)) at raw4
  rw [g4, hhighC] at raw4
  have raw4' : (6+9*k4)+10*(h3+c) = Y+C+c+p4 := by
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using raw4
  have eq4 : 6+9*k4+10*h3 = 2+Y+p4 := by
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      cancel_right_shift (6+9*k4) Y C h3 c p4 2 hC raw4'
  obtain ⟨hk40, hp4h3, hY⟩ :=
    last_column Y p3 p4 h3 c k4 (ha.2.2.1 _ hi5)
      hp3 hp4 hh3 hc hk4 loY hiY eq4
  have eq3 : 3+9*k3+10*h2 = 4+X+p3 :=
    cancel_left_shift (3+9*k3) Y X p4 h2 p3 h3 4 hY hp4h3 raw3
  have casesX := preceding_column X p2 p3 h2 h3 k3
    (ha.2.2.1 _ hi4) hp2 hp3 hh2 hh3 hk3 loX hiX eq3
  rcases casesX with hgood | hbad
  · obtain ⟨_, hX9, hp30, hh21, hh31, hp20⟩ := hgood
    have eq2 : 6+9*k2+10*h1 = A+10 :=
      good_middle_reduce (6+9*k2) A X p2 p3 h1 h2 hX9 hp20 hp30 hh21 raw2
    have eq1' : 3+9*k1 = A+7+h1 := by
      simpa only [hp20, Nat.mul_zero, Nat.add_zero] using eq1
    obtain ⟨hA5, _⟩ := good_front A h1 k1 k2 hh1 hk1 hk2 eq1' eq2
    have hY13 : Y = 13 := by simpa only [hh31] using hY
    refine ⟨hB, hA5, hX9, hY13, ?_⟩
    calc
      q (j+6) = 2+9*carry q (j+7) := hC
      _ = 2+9*carry q v := by rw [← hv]
  · obtain ⟨_, hX8, hp3h2⟩ := hbad
    have eq2 : 6+9*k2+10*h1 = 8+A+p2 :=
      cancel_left_shift (6+9*k2) X A p3 h1 p2 h2 8 hX8 hp3h2 raw2
    exact False.elim (bad_front A t p2 h1 h2 k1 k2
      (ha.2.2.1 _ hi3) ht hp2 hh1 hh2 hk1 hk2 loA hiA eq1 eq2)


/-- Preserve the complete parent witness and append only the correlated
seven-gap suffix under its actual F8/exit10 boundary conditions. -/
theorem physical_four_marker_f8_seventh_boundary_suffix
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
      (L = 2*v → OriginalSourceCentreData q L j v) ∧
      (L = 2*v → v = j+7 → e (j+1) = 8 → e v = 10 →
        SeventhBoundarySourceSuffix q j v) := by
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
      v, huv, hcentre, hne, hstrip, htransfer, hex0, hex1, hsource,
      hodd, heven, hqcentre⟩ :=
    ZeroGapSevenEightEvenSourcePullback.physical_four_marker_seven_eight_original_source_centre
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF78 h9
  refine ⟨hcq, hW, hcg, hN, h78, hnextNine, hk1, htransient,
    v, huv, hcentre, hne, hstrip, htransfer, hex0, hex1, hsource,
    hodd, heven, hqcentre, ?_⟩
  intro hL hv hF hE
  exact physical_f8_seventh_boundary_suffix q L j v ha hcq hL hv
    hcg hsource (heven hL) hstrip hF hE

#print axioms physical_f8_seventh_boundary_suffix
#print axioms physical_four_marker_f8_seventh_boundary_suffix

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix
