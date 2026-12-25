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

private theorem source_centre_fibres (F delta a E G p t : Nat)
    (hphase : (F = 7 ∧ (a = 2 ∨ a = 7)) ∨
      (F = 8 ∧ (a = 3 ∨ a = 6)))
    (hlabels : (delta = 0 ∧ (E = 10 ∨ E = 12)) ∨
      (delta = 1 ∧ (E = 14 ∨ E = 15 ∨ E = 17)))
    (htransient : delta = 1 → F = 7)
    (hG : G ≤ 18) (heven : G%2 = 0) (hp : p ≤ 1)
    (ht : t = (G+p)/10) (he : E+9*t = G+a) :
    EvenSourceCentreLift F delta a E G := by
  have htCases : t = 0 ∨ t = 1 := by omega
  rcases hphase with ⟨hF, ha⟩ | ⟨hF, ha⟩
  · rcases ha with ha | ha <;> rcases htCases with ht0 | ht1 <;>
      unfold EvenSourceCentreLift <;> omega
  · rcases ha with ha | ha <;> rcases htCases with ht0 | ht1 <;>
      unfold EvenSourceCentreLift <;> omega

private theorem source_centre_mass_cases
    (F delta a E G R Q j v : Nat)
    (huv : j+2 < v) (hF : F = 7 ∨ F = 8)
    (ha : a = (if (v-j-2)%2 = 0 then F-5 else 9-(F-5)))
    (hlift : EvenSourceCentreLift F delta a E G)
    (hmass : R%9 = (2*(6+(if (v-j-1)%2 = 0 then 0 else F-5))+G)%9)
    (hnext : R%9 = (2*Q)%9) :
    EvenSourceCentreMass F E (R%9) (Q%9) := by
  by_cases hphase : (v-j-2)%2 = 0
  · have htail : (v-j-1)%2 ≠ 0 := by omega
    simp only [if_pos hphase] at ha
    simp only [if_neg htail] at hmass
    unfold EvenSourceCentreLift at hlift
    unfold EvenSourceCentreMass
    rcases hF with hF | hF <;> omega
  · have htail : (v-j-1)%2 = 0 := by omega
    simp only [if_neg hphase] at ha
    simp only [if_pos htail] at hmass
    unfold EvenSourceCentreLift at hlift
    unfold EvenSourceCentreMass
    rcases hF with hF | hF <;> omega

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

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre
