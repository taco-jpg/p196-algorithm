import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass

/-!
The original even-width boundary L = 2*v has a correlated physical
centre profile and complete source/growth residues. All conclusions use
the SAME first-exit witness. No general exclusion of this width is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre

open DecimalDigits FoldedDecimal
open ZeroGapFourMarkerNextSevenEight ZeroGapSevenEightNextNine
open ZeroGapSevenEightNineStrip ZeroGapSevenEightSourceEntranceLift
open ZeroGapSevenEightGrowthNineStrip ZeroGapSevenEightEvenCentreProfiles

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Exact necessary source phase/centre fibres. The arguments are the
preceding emitted marker F, actual H-high bit delta, last growth residue
a, emitted centre E, and actual growth centre G. -/
def EvenSourceCentreLift (F delta a E G : Nat) : Prop :=
  (F = 7 ∧
    ((delta = 0 ∧
       ((a = 2 ∧ E = 10 ∧ G = 8) ∨
        (a = 7 ∧ ((E = 10 ∧ G = 12) ∨ (E = 12 ∧ G = 14))))) ∨
     (delta = 1 ∧ a = 7 ∧
       ((E = 14 ∧ G = 16) ∨ (E = 15 ∧ G = 8))))) ∨
  (F = 8 ∧ delta = 0 ∧
    ((a = 3 ∧ ((E = 10 ∧ G = 16) ∨ (E = 12 ∧ G = 18))) ∨
     (a = 6 ∧ ((E = 10 ∧ G = 4) ∨ (E = 12 ∧ G = 6)))))

/-- Complete-word residues, with their original F/E correlations. -/
def EvenSourceCentreMass (F E R S : Nat) : Prop :=
  (F = 7 ∧
    ((E = 10 ∧ R = 6 ∧ S = 3) ∨
     (E = 12 ∧ R = 8 ∧ S = 4) ∨
     (E = 14 ∧ R = 1 ∧ S = 5) ∨
     (E = 15 ∧ R = 2 ∧ S = 1))) ∨
  (F = 8 ∧
    ((E = 10 ∧ R = 7 ∧ S = 8) ∨
     (E = 12 ∧ R = 0 ∧ S = 0)))

/-- Literal centre profiles, source lift and complete residues for q's
actual two growths and three nongrowths. Nondivisibility is conditional. -/
def EvenSourceCentreData (q : Nat → Nat) (L j v : Nat) : Prop :=
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  SevenEightEvenCentreProfiles (e v) (h v) (k v) (m v) (carry h (N-v)) ∧
  EvenSourceCentreLift (e (j+1)) (carry h (N-v))
    (growthStripResidue (e (j+1)-5) (j+2) (v-1)) (e v) (g v) ∧
  EvenSourceCentreMass (e (j+1)) (e v) (value g W % 9) (value q L % 9) ∧
  (¬ 3 ∣ value q L →
    ((e (j+1) = 7 ∧ (e v = 12 ∨ e v = 14 ∨ e v = 15)) ∨
     (e (j+1) = 8 ∧ e v = 10)))

private theorem profile_label_cases (E H K M delta : Nat)
    (h : SevenEightEvenCentreProfiles E H K M delta) :
    (delta = 0 ∧ (E = 10 ∨ E = 12)) ∨
      (delta = 1 ∧ (E = 14 ∨ E = 15 ∨ E = 17)) := by
  rcases h with ⟨hd, h10 | h12⟩ | ⟨hd, h14 | h15 | h17⟩
  · exact Or.inl ⟨hd, Or.inl h10.1⟩
  · exact Or.inl ⟨hd, Or.inr h12.1⟩
  · exact Or.inr ⟨hd, Or.inl h14.1⟩
  · exact Or.inr ⟨hd, Or.inr (Or.inl h15.1)⟩
  · exact Or.inr ⟨hd, Or.inr (Or.inr h17.1)⟩

private theorem source_phase_cases (F d : Nat)
    (hF : F = 7 ∨ F = 8) :
    (F = 7 ∧
      ((if d%2 = 0 then F-5 else 9-(F-5)) = 2 ∨
       (if d%2 = 0 then F-5 else 9-(F-5)) = 7)) ∨
    (F = 8 ∧
      ((if d%2 = 0 then F-5 else 9-(F-5)) = 3 ∨
       (if d%2 = 0 then F-5 else 9-(F-5)) = 6)) := by
  rcases hF with hF | hF <;> by_cases hd : d%2 = 0 <;> simp [hF, hd]

private theorem source_boundary_carry_cases (G p t : Nat)
    (hG : G ≤ 18) (hp : p ≤ 1) (ht : t = (G+p)/10) :
    t = 0 ∨ t = 1 := by
  omega

private theorem ten_mod_nine (Q : Nat) :
    (5*(2*Q))%9 = Q%9 := by
  omega

private theorem source_mass_inverse (R Q : Nat)
    (hnext : R%9 = (2*Q)%9) :
    Q%9 = (5*(R%9))%9 := by
  have hmul : (5*(R%9))%9 = (5*(2*Q))%9 := by
    calc
      (5*(R%9))%9 = (5*((2*Q)%9))%9 :=
        congrArg (fun x => (5*x)%9) hnext
      _ = (5*(2*Q))%9 := (Nat.mul_mod 5 (2*Q) 9).symm
  exact (hmul.trans (ten_mod_nine Q)).symm

private theorem source_tail_phase_flip (j v : Nat) (huv : j+2 < v) :
    ((v-j-2)%2 = 0 → (v-j-1)%2 ≠ 0) ∧
    ((v-j-2)%2 ≠ 0 → (v-j-1)%2 = 0) := by
  omega

private theorem source_centre_fibres (F delta a E G p t : Nat)
    (hphase : (F = 7 ∧ (a = 2 ∨ a = 7)) ∨
      (F = 8 ∧ (a = 3 ∨ a = 6)))
    (hlabels : (delta = 0 ∧ (E = 10 ∨ E = 12)) ∨
      (delta = 1 ∧ (E = 14 ∨ E = 15 ∨ E = 17)))
    (htransient : delta = 1 → F = 7)
    (hG : G ≤ 18) (heven : G%2 = 0) (hp : p ≤ 1)
    (ht : t = (G+p)/10) (he : E+9*t = G+a) :
    EvenSourceCentreLift F delta a E G := by
  have htCases := source_boundary_carry_cases G p t hG hp ht
  rcases hphase with ⟨hF, ha | ha⟩ | ⟨hF, ha | ha⟩ <;>
    rcases hlabels with ⟨hd, hE | hE⟩ | ⟨hd, hE | hE | hE⟩ <;>
    rcases htCases with ht0 | ht1 <;>
    simp only [EvenSourceCentreLift, hF, ha, hd, hE] <;> omega

private theorem source_centre_mass_cases
    (F delta a E G R Q j v : Nat)
    (huv : j+2 < v) (hF : F = 7 ∨ F = 8)
    (ha : a = (if (v-j-2)%2 = 0 then F-5 else 9-(F-5)))
    (hlift : EvenSourceCentreLift F delta a E G)
    (hmass : R%9 = (2*(6+(if (v-j-1)%2 = 0 then 0 else F-5))+G)%9)
    (hnext : R%9 = (2*Q)%9) :
    EvenSourceCentreMass F E (R%9) (Q%9) := by
  have _ := hF
  have hquot := source_mass_inverse R Q hnext
  have hflip := source_tail_phase_flip j v huv
  unfold EvenSourceCentreLift at hlift
  by_cases hphase : (v-j-2)%2 = 0
  · have htail := hflip.1 hphase
    simp only [if_pos hphase] at ha
    simp only [if_neg htail] at hmass
    rcases hlift with
      ⟨hFamily,
        ⟨_, ⟨hA, hE, hG⟩ | ⟨hA, ⟨hE, hG⟩ | ⟨hE, hG⟩⟩⟩ |
        ⟨_, hA, ⟨hE, hG⟩ | ⟨hE, hG⟩⟩⟩ |
      ⟨hFamily, _,
        ⟨hA, ⟨hE, hG⟩ | ⟨hE, hG⟩⟩ |
        ⟨hA, ⟨hE, hG⟩ | ⟨hE, hG⟩⟩⟩ <;>
      simp only [hFamily, hA, Nat.reduceSub, Nat.reduceEqDiff] at ha <;>
      simp only [hFamily, hG, Nat.reduceSub, Nat.reduceAdd,
        Nat.reduceMul, Nat.reduceMod] at hmass <;>
      simp only [hmass, Nat.reduceMul, Nat.reduceMod] at hquot <;>
      simp [EvenSourceCentreMass, hFamily, hE, hmass, hquot]
  · have htail := hflip.2 hphase
    simp only [if_neg hphase] at ha
    simp only [if_pos htail] at hmass
    rcases hlift with
      ⟨hFamily,
        ⟨_, ⟨hA, hE, hG⟩ | ⟨hA, ⟨hE, hG⟩ | ⟨hE, hG⟩⟩⟩ |
        ⟨_, hA, ⟨hE, hG⟩ | ⟨hE, hG⟩⟩⟩ |
      ⟨hFamily, _,
        ⟨hA, ⟨hE, hG⟩ | ⟨hE, hG⟩⟩ |
        ⟨hA, ⟨hE, hG⟩ | ⟨hE, hG⟩⟩⟩ <;>
      simp only [hFamily, hA, Nat.reduceSub, Nat.reduceEqDiff] at ha <;>
      simp only [hFamily, hG, Nat.reduceSub, Nat.reduceAdd,
        Nat.reduceMul, Nat.reduceMod] at hmass <;>
      simp only [hmass, Nat.reduceMul, Nat.reduceMod] at hquot <;>
      simp [EvenSourceCentreMass, hFamily, hE, hmass, hquot]

private theorem source_centre_non_three (F E R Q : Nat)
    (h : EvenSourceCentreMass F E R (Q%9))
    (hnot3 : ¬ 3 ∣ Q) :
    (F = 7 ∧ (E = 12 ∨ E = 14 ∨ E = 15)) ∨ (F = 8 ∧ E = 10) := by
  have hmod : Q%3 ≠ 0 := by
    intro hz
    exact hnot3 (Nat.dvd_of_mod_eq_zero hz)
  unfold EvenSourceCentreMass at h
  omega

private theorem entrance_seed_shape
    (F A B G V p t r D R : Nat)
    (hs : SourceEntranceSupport F A B G V p t r D R) :
    G = F+4 := by
  rcases hs.2.2 with hseven | height
  · simpa only [hseven.1] using hseven.2.2.2.1
  · simpa only [height.1] using height.2.2.2.1

private theorem seed_residue_cases (F : Nat) (hF : F = 7 ∨ F = 8) :
    F-5 = 2 ∨ F-5 = 3 := by
  omega

private theorem seed_residue_value (F G : Nat)
    (hF : F = 7 ∨ F = 8) (hG : G = F+4) :
    G = (F-5)+9 := by
  omega

private theorem source_prefix_geometry (L j : Nat)
    (hj0 : 6 ≤ j) (hj : j < L-4) : 4 ≤ j ∧ 4 ≤ L := by
  omega

private theorem even_source_geometry (L W N j v : Nat)
    (hW : W = L+1) (hN : N = L+2)
    (huv : j+2 < v) (hL : L = 2*v) :
    W = 2*v+1 ∧ N = 2*v+2 ∧ 0 < v ∧ v < W ∧
      j+1 ≤ v ∧ 1 ≤ j+2 ∧ j+2-1 ≤ v-1 ∧ v-1 < v ∧ v-1+1 = v := by
  omega

private theorem seed_index (j : Nat) : j+2-1 = j+1 := by
  omega

private theorem last_phase_index (j v : Nat) :
    v-1-(j+1) = v-j-2 := by
  omega

private theorem odd_growth_indices (W v : Nat) (hW : W = 2*v+1) :
    W-v = v+1 ∧ W-1-v = v := by
  omega

private theorem boundary_emission_reduce (E G a p t : Nat)
    (h : E+10*(t+p) = G+(a+9*p)+p+t) :
    E+9*t = G+a := by
  omega

private theorem growth_boundary_emission
    (g : Nat → Nat) (W v a : Nat) (ha : Admissible W g)
    (hc : carry g W = 1) (hv0 : 0 < v) (hvW : v < W)
    (hW : W = 2*v+1)
    (hprev : g (v-1) = a+9*carry g v)
    (hcut : carry g v = carry g (W-v+1)) :
    nextColumns g W v + 9*carry g (v+1) = g v+a := by
  have hraw := next_column_overflow_interior g W v hv0 hvW ha.2.2.2.1 hc
  have hind := (odd_growth_indices W v hW).1
  rw [← hcut, hprev, hind] at hraw
  exact boundary_emission_reduce (nextColumns g W v) (g v) a
    (carry g v) (carry g (v+1)) hraw

private theorem residue_of_carry_correction (G c r d : Nat)
    (hr : r = 2 ∨ r = 3)
    (h : G = (if d%2 = 0 then r else 9-r)+9*c) :
    G%9 = (if d%2 = 0 then r else 9-r) := by
  by_cases hd : d%2 = 0
  · simp only [if_pos hd] at h ⊢
    rcases hr with hr | hr <;> omega
  · simp only [if_neg hd] at h ⊢
    rcases hr with hr | hr <;> omega

private theorem strip_endpoint_k_ports
    (e : Nat → Nat) (N u v : Nat) (huv : u < v)
    (hstrip : NineStripTransfer e N u v)
    (hk : carry (nextColumns (nextColumns e N) N) u = 1) :
    (carry (nextColumns e N) (N-v) = 0 →
      carry (nextColumns (nextColumns e N) N) v = 1) ∧
    (carry (nextColumns e N) (N-v) = 1 →
      carry (nextColumns (nextColumns e N) N) v = 0) := by
  have hhigh := (hstrip.1 v (Nat.le_of_lt huv) (Nat.le_refl v)).2.2.2
  rcases hstrip.2.2 with hzero | hone
  · have hlow :=
      ((hzero.2.1 v (Nat.le_of_lt huv) (Nat.le_refl v)).1).trans hk
    have hhighZero := hhigh.trans hzero.1
    refine ⟨fun _ => hlow, ?_⟩
    intro h1
    exact False.elim (Nat.zero_ne_one (hhighZero.symm.trans h1))
  · have hlow := hone.2.2 v huv (Nat.le_refl v)
    have hhighOne := hhigh.trans hone.1
    refine ⟨?_, fun _ => hlow⟩
    intro h0
    exact False.elim (Nat.zero_ne_one (h0.symm.trans hhighOne))

/-- Exact actual source-centre fibres and complete residues at L = 2*v. -/
theorem physical_seven_eight_even_source_centre
    (q : Nat → Nat) (L j v : Nat) (ha : Admissible L q)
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
    j+2 < v →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    NineStripTransfer e N (j+2) v →
    L = 2*v →
    EvenSourceCentreData q L j v := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) → e (j+2) = 9 → j+2 < v →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    NineStripTransfer e N (j+2) v → L = 2*v → _
  intro hc0 hc1 hc2 hsmall hF78 h9 huv hstrip htransfer hL
  obtain ⟨hcq, hW, hcg, hN, _, _, hkSeed, htransient, hsource⟩ :=
    ZeroGapSevenEightSourceEntranceLift.physical_four_marker_seven_eight_source_entrance
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF78 h9
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  have haG : Admissible W g := NormalizationBridge.admissible_next q L ha
  have haE : Admissible N e := NormalizationBridge.admissible_next g W haG
  obtain ⟨hWodd, hNeven, hv0, hvW, hcut, hu1, hlastLo, hlastLt, hlastSucc⟩ :=
    even_source_geometry L W N j v hW hN huv hL
  have hGshape : g (j+1) = e (j+1)+4 :=
    entrance_seed_shape (e (j+1)) (q (j+1)) (q (j+2))
      (g (j+1)) (g (j+2)) (carry q (j+2)) (carry q (j+3))
      (carry q (L-(j+2))) (carry g (j+3)) (carry g (W-(j+2))) hsource
  have hr : e (j+1)-5 = 2 ∨ e (j+1)-5 = 3 :=
    seed_residue_cases (e (j+1)) hF78
  have hseed0 : g (j+1) = (e (j+1)-5)+9 :=
    seed_residue_value (e (j+1)) (g (j+1)) hF78 hGshape
  have hseed : g (j+2-1) = (e (j+1)-5)+9 := by
    simpa only [seed_index j] using hseed0
  have hgStrip := physical_seven_eight_growth_nine_strip
    g W (j+2) v (e (j+1)-5) haG hcg hu1 huv
      (Nat.le_of_lt hvW) hr hseed hstrip
  have hp := htransfer.1 v (Nat.le_of_lt huv) (Nat.le_refl v)
  have hkPorts := strip_endpoint_k_ports e N (j+2) v huv htransfer hkSeed
  have hprofile :=
    ZeroGapSevenEightEvenCentreProfiles.physical_seven_eight_even_centre_profiles
      e N v haE hc0 hc1 hc2 hsmall hNeven
      hp.1 hp.2.1 hp.2.2.1 hkPorts.1 hkPorts.2
  have hlabels := profile_label_cases
    (e v) (h v) (k v) (m v) (carry h (N-v)) hprofile
  have htransientAt : carry h (N-v) = 1 → e (j+1) = 7 := by
    intro hdelta
    exact htransient (hp.2.2.2.symm.trans hdelta)
  let a := growthStripResidue (e (j+1)-5) (j+2) (v-1)
  have haPhase : a =
      (if (v-j-2)%2 = 0 then e (j+1)-5 else 9-(e (j+1)-5)) := by
    dsimp only [a, growthStripResidue]
    rw [seed_index j, last_phase_index j v]
  have hphaseCases :
      (e (j+1) = 7 ∧ (a = 2 ∨ a = 7)) ∨
      (e (j+1) = 8 ∧ (a = 3 ∨ a = 6)) := by
    simpa only [haPhase] using source_phase_cases (e (j+1)) (v-j-2) hF78
  have hprev : g (v-1) = a+9*carry g v := by
    simpa only [hlastSucc] using (hgStrip.1 (v-1) hlastLo hlastLt).1
  have hclosed := hgStrip.2 v (Nat.le_of_lt huv) (Nat.le_refl v)
  have hboundary : e v+9*carry g (v+1) = g v+a :=
    growth_boundary_emission g W v a haG hcg hv0 hvW hWodd hprev hclosed
  have hGeven : g v % 2 = 0 :=
    haG.2.2.2.2 v hvW (odd_growth_indices W v hWodd).2.symm
  have hquot := (folded_carry_transition g W v hvW haG.2.2.2.1).1
  have hlowBit := carry_bounded g W haG.2.2.1 v (Nat.le_of_lt hvW)
  have hlift : EvenSourceCentreLift
      (e (j+1)) (carry h (N-v)) a (e v) (g v) :=
    source_centre_fibres (e (j+1)) (carry h (N-v)) a (e v) (g v)
      (carry g v) (carry g (v+1))
      hphaseCases hlabels htransientAt (haG.2.2.1 v hvW) hGeven hlowBit
      hquot hboundary
  have hgProfile : ∀ i, j+1 ≤ i → i < v →
      g i % 9 =
        (if (i-(j+1))%2 = 0 then e (j+1)-5 else 9-(e (j+1)-5)) := by
    intro i hlo hi
    have hlo' : j+2-1 ≤ i := by simpa only [seed_index j] using hlo
    have hrow := (hgStrip.1 i hlo' hi).1
    have hrow' : g i =
        (if (i-(j+1))%2 = 0 then e (j+1)-5 else 9-(e (j+1)-5))+
          9*carry g (i+1) := by
      simpa only [growthStripResidue, seed_index j] using hrow
    exact residue_of_carry_correction (g i) (carry g (i+1))
      (e (j+1)-5) (i-(j+1)) hr hrow'
  obtain ⟨hj4, hL4⟩ := source_prefix_geometry L j hj0 hj
  obtain ⟨qports, gpre, gj⟩ := ZeroGapMarkerOutput.first_marker_output_strip
    q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  have qhigh4 : carry q (L-4) = 0 :=
    (qports 4 (Nat.le_refl 4) hj4).2
  obtain ⟨_, _, hg0, hg1, hg2, hg3raw⟩ :=
    ZeroGapCarryCompletion.source_prefix_output q L ha hL4 h0 h1 h2 h3
  have hg3 : g 3 = 0 := hg3raw.trans qhigh4
  have hgj : g j = 14 := by simpa only [hfour] using gj
  have hsym : ∀ i, i < 2*v+1 → g i = g (2*v+1-1-i) := by
    simpa only [hWodd] using haG.2.2.2.1
  have hwhole : value g W % 9 =
      (2*(6+(if (v-j-1)%2 = 0 then 0 else e (j+1)-5))+g v)%9 := by
    have hfull :=
      ZeroGapSevenEightOddGrowthMass.growth_complementary_odd_profile_mod_nine
        g j v (e (j+1)-5) hj4 hcut hr hsym
        hg0 hg1 hg2 hg3 gpre hgj hgProfile
    simpa only [hWodd] using hfull
  have hmass : EvenSourceCentreMass
      (e (j+1)) (e v) (value g W % 9) (value q L % 9) :=
    source_centre_mass_cases (e (j+1)) (carry h (N-v)) a (e v) (g v)
      (value g W) (value q L) j v huv hF78 haPhase hlift hwhole
      (ZeroGapSevenEightSourceCentre.next_value_mod_nine q L ha)
  refine ⟨hprofile, hlift, hmass, ?_⟩
  exact source_centre_non_three (e (j+1)) (e v) (value g W % 9)
    (value q L) hmass

/-- Preserve every prior source-centre witness clause and append the
conditional even-source boundary data at that SAME witness. -/
theorem physical_four_marker_seven_eight_even_source_centre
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
      (L = 2*v → EvenSourceCentreData q L j v) := by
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
      v, huv, hv, hne, hstrip, htransfer, hex0, hex1, hsource, hodd⟩ :=
    ZeroGapSevenEightSourceCentre.physical_four_marker_seven_eight_source_centre
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hF78 h9
  refine ⟨hcq, hW, hcg, hN, h78, hnextNine, hk1, htransient,
    v, huv, hv, hne, hstrip, htransfer, hex0, hex1, hsource, hodd, ?_⟩
  intro hL
  exact physical_seven_eight_even_source_centre q L j v ha
    h0 h1 h2 h3 hj0 hj hx hpre hfour
    hc0 hc1 hc2 hsmall hF78 h9 huv hstrip htransfer hL

#print axioms physical_seven_eight_even_source_centre
#print axioms physical_four_marker_seven_eight_even_source_centre

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre
