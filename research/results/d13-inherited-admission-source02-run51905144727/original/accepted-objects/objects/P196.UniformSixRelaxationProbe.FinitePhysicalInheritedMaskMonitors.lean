import P196.UniformSixRelaxationProbe.FiniteBinaryLastIntervalCodec
import P196.UniformSixRelaxationProbe.FiniteInheritedNinthMaskCodec
import P196.UniformSixRelaxationProbe.FiniteInheritedTripleZeroMaskCodec
import P196.UniformSixRelaxationProbe.FiniteInheritedHighTailMaskCodec
import P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection
import P196.UniformSixRelaxationProbe.FiniteNinthMaskProjection

/-! Physical nonoccurrence for four original inherited monitor components.
Every token is read from the SAME E and fixed observed column K+d.
The original Binary/Ninth/Triple/High margins are4/6/4/3 throughout the horizon.
Only the accepted finite physical masks are applied. Terminal inlets are free.
No saved reset tuple, parent membership, Entry or realization is asserted. -/
namespace UniformSixRelaxationProbe.FinitePhysicalInheritedMaskMonitors
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

abbrev Token := FiniteFourteenStateEightWordMonitor.Token

theorem fields_binary_family_noWord {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (d : Fin 3) (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (xs : Nat → Token)
    (hphase : ∀ j, j<n → (xs j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → (xs j).value.val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → (xs j).low.val=Fields.inlet E (s+j) (K+d.val)) :
    ∀ v : FiniteBinaryLastIntervalCodec.Variant,
      FinitePrefixMonitor.NoWord 8 (FiniteBinaryLastIntervalCodec.familyPredicate v) xs n := by
  intro v a ha hm
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  have h3 := hm 3 (by decide)
  have h4 := hm 4 (by decide)
  have h5 := hm 5 (by decide)
  have h6 := hm 6 (by decide)
  have h7 := hm 7 (by decide)
  simp [FiniteBinaryLastIntervalCodec.familyPredicate,
    FiniteBinaryLastIntervalCodec.common,FiniteBinaryLastIntervalCodec.prefixValue,
    FiniteBinaryLastIntervalCodec.terminal] at h0 h1 h2 h3 h4 h5 h6 h7
  have hv : ∀ j, j<8 →
      (xs (a+j)).value.val=Fields.column E (s+a+j) (K+d.val) := by
    intro j hj
    simpa only [Nat.add_assoc] using hcolumn (a+j) (by omega)
  have hl : ∀ j, j<8 →
      (xs (a+j)).low.val=Fields.inlet E (s+a+j) (K+d.val) := by
    intro j hj
    simpa only [Nat.add_assoc] using hinlet (a+j) (by omega)
  have heven : (s+a)%2=0 := by
    have hp := hphase a (by omega)
    have hz := h0.2
    omega
  have hmargin : ∀ u, s+a≤u → u≤s+a+7 → origin u+4≤K := by
    intro u hu hu'
    exact ho u (by omega) (by omega)
  have hpre : CoefficientPrefix (coefficients E (s+a) K) d.val := by
    exact ⟨(hv 0 (by decide)).symm.trans h0.1,
      (hv 1 (by decide)).symm.trans h1.1,
      (hv 2 (by decide)).symm.trans h2.1,
      (hv 3 (by decide)).symm.trans h3.1,
      (hv 4 (by decide)).symm.trans h4.1,
      (hv 5 (by decide)).symm.trans h5.1,
      (hv 6 (by decide)).symm.trans h6.1.1⟩
  have hb := FiniteBinaryMaskProjection.fields_binary_interval_mask
    E h (s+a) K (by omega) hK heven hmargin d.val d.isLt hpre
  change 2+4*Fields.inlet E (s+a+6) (K+d.val)≤
      Fields.column E (s+a+7) (K+d.val) ∧
    Fields.column E (s+a+7) (K+d.val)≤
      6+2*Fields.inlet E (s+a+6) (K+d.val) at hb
  have hlow := (hl 6 (by decide)).symm.trans h6.2
  have hlast := hv 7 (by decide)
  rcases h7.2 with hbad | hbad <;> omega

theorem fields_ninth_family_noWord {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (d : Fin 3) (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤K)
    (xs : Nat → Token)
    (hphase : ∀ j, j<n → (xs j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → (xs j).value.val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → (xs j).low.val=Fields.inlet E (s+j) (K+d.val)) :
    ∀ v : FiniteInheritedNinthMaskCodec.Variant,
      FinitePrefixMonitor.NoWord 9 (FiniteInheritedNinthMaskCodec.familyPredicate v) xs n := by
  intro v a ha hm
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  have h3 := hm 3 (by decide)
  have h4 := hm 4 (by decide)
  have h5 := hm 5 (by decide)
  have h6 := hm 6 (by decide)
  have h7 := hm 7 (by decide)
  have h8 := hm 8 (by decide)
  simp [FiniteInheritedNinthMaskCodec.familyPredicate,
    FiniteInheritedNinthMaskCodec.common,FiniteInheritedNinthMaskCodec.commonValue,
    FiniteInheritedNinthMaskCodec.seventh,FiniteInheritedNinthMaskCodec.terminal]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hv : ∀ j, j<9 →
      (xs (a+j)).value.val=Fields.column E (s+a+j) (K+d.val) := by
    intro j hj
    simpa only [Nat.add_assoc] using hcolumn (a+j) (by omega)
  have hl : ∀ j, j<9 →
      (xs (a+j)).low.val=Fields.inlet E (s+a+j) (K+d.val) := by
    intro j hj
    simpa only [Nat.add_assoc] using hinlet (a+j) (by omega)
  have heven : (s+a)%2=0 := by
    have hp := hphase a (by omega)
    have hz := h0.1
    omega
  have hmargin : ∀ u, s+a≤u → u≤s+a+8 → origin u+6≤K := by
    intro u hu hu'
    exact ho u (by omega) (by omega)
  have hmask := FiniteNinthMaskProjection.fields_ninth_mask
    E h (s+a) K (by omega) hK heven hmargin d.val d.isLt
  have hlow6 := (hl 6 (by decide)).symm.trans h6.2
  have hlow7 := (hl 7 (by decide)).symm.trans h7.2.2
  have hlast := hv 8 (by decide)
  by_cases hz : v.val/2=0
  · have a7 : (xs (a+7)).value.val=6 := by
      simpa [hz] using h7.2.1
    have hpre : FiniteNinthMaskProjection.EightPrefix
        (coefficients E (s+a) K) d.val 6 := by
      exact ⟨(hv 0 (by decide)).symm.trans h0.2,
        (hv 1 (by decide)).symm.trans h1.2,
        (hv 2 (by decide)).symm.trans h2.2,
        (hv 3 (by decide)).symm.trans h3.2,
        (hv 4 (by decide)).symm.trans h4.2,
        (hv 5 (by decide)).symm.trans h5.2,
        (hv 6 (by decide)).symm.trans h6.1.2,
        (hv 7 (by decide)).symm.trans a7⟩
    have hb := hmask.1 hpre (by simpa only [hz] using hlow6)
    change Fields.inlet E (s+a+7) (K+d.val)=1 ∧
      13≤Fields.column E (s+a+8) (K+d.val) ∧
      Fields.column E (s+a+8) (K+d.val)≤14 at hb
    have hbad : v.val%2=0 ∨ (xs (a+8)).value.val<13 ∨
        14<(xs (a+8)).value.val := by
      simpa [hz] using h8.2
    omega
  · have hvbound : v.val<4 := v.isLt
    have hone : v.val/2=1 := by omega
    have a7 : (xs (a+7)).value.val=8 := by
      simpa [hz] using h7.2.1
    have hpre : FiniteNinthMaskProjection.EightPrefix
        (coefficients E (s+a) K) d.val 8 := by
      exact ⟨(hv 0 (by decide)).symm.trans h0.2,
        (hv 1 (by decide)).symm.trans h1.2,
        (hv 2 (by decide)).symm.trans h2.2,
        (hv 3 (by decide)).symm.trans h3.2,
        (hv 4 (by decide)).symm.trans h4.2,
        (hv 5 (by decide)).symm.trans h5.2,
        (hv 6 (by decide)).symm.trans h6.1.2,
        (hv 7 (by decide)).symm.trans a7⟩
    have hb := hmask.2 hpre (by simpa only [hone] using hlow6)
    change Fields.inlet E (s+a+7) (K+d.val)=1 ∧
      17≤Fields.column E (s+a+8) (K+d.val) ∧
      Fields.column E (s+a+8) (K+d.val)≤18 at hb
    have hbad : v.val%2=0 ∨ (xs (a+8)).value.val<17 ∨
        18<(xs (a+8)).value.val := by
      simpa [hz] using h8.2
    omega

theorem fields_triple_noWord {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (d : Fin 3) (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (xs : Nat → Token)
    (hphase : ∀ j, j<n → (xs j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → (xs j).value.val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → (xs j).low.val=Fields.inlet E (s+j) (K+d.val)) :
    FinitePrefixMonitor.NoWord 8 FiniteInheritedTripleZeroMaskCodec.predicate xs n := by
  intro a ha hm
  obtain ⟨hp,hpattern⟩ := (FiniteInheritedTripleZeroMaskCodec.matches_iff_mask xs a).mp hm
  have hv : ∀ j, j<8 →
      (xs (a+j)).value.val=Fields.column E (s+a+j) (K+d.val) := by
    intro j hj
    simpa only [Nat.add_assoc] using hcolumn (a+j) (by omega)
  have hl : ∀ j, j<8 →
      (xs (a+j)).low.val=Fields.inlet E (s+a+j) (K+d.val) := by
    intro j hj
    simpa only [Nat.add_assoc] using hinlet (a+j) (by omega)
  have heven : (s+a)%2=0 := by
    have hs := hphase a (by omega)
    have hz := hp 0 (by decide)
    simp only [Nat.add_zero] at hz
    omega
  have hmargin : ∀ u, s+a≤u → u≤s+a+7 → origin u+4≤K := by
    intro u hu hu'
    exact ho u (by omega) (by omega)
  have hno := FiniteTripleZeroMaskProjection.fields_triple_zero_mask
    E h (s+a) K (by omega) hK heven hmargin d.val d.isLt
  apply hno
  rcases hpattern with ⟨a0,a1,a2,a3,a4,a5,a6,a7,l2,l3,l5,l6⟩
  exact ⟨(hv 0 (by decide)).symm.trans a0,
    (hv 1 (by decide)).symm.trans a1,
    (hv 2 (by decide)).symm.trans a2,
    (hv 3 (by decide)).symm.trans a3,
    (hv 4 (by decide)).symm.trans a4,
    (hv 5 (by decide)).symm.trans a5,
    (hv 6 (by decide)).symm.trans a6,
    (hv 7 (by decide)).symm.trans a7,
    (hl 2 (by decide)).symm.trans l2,
    (hl 3 (by decide)).symm.trans l3,
    (hl 5 (by decide)).symm.trans l5,
    (hl 6 (by decide)).symm.trans l6⟩

theorem fields_high_noWord {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (d : Fin 3) (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+3≤K)
    (xs : Nat → Token)
    (hphase : ∀ j, j<n → (xs j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → (xs j).value.val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → (xs j).low.val=Fields.inlet E (s+j) (K+d.val)) :
    FinitePrefixMonitor.NoWord 8 FiniteInheritedHighTailMaskCodec.predicate xs n := by
  intro a ha hm
  obtain ⟨hp,hpattern⟩ := (FiniteInheritedHighTailMaskCodec.matches_iff_mask xs a).mp hm
  have hv : ∀ j, j<8 →
      (xs (a+j)).value.val=Fields.column E (s+a+j) (K+d.val) := by
    intro j hj
    simpa only [Nat.add_assoc] using hcolumn (a+j) (by omega)
  have hl : ∀ j, j<8 →
      (xs (a+j)).low.val=Fields.inlet E (s+a+j) (K+d.val) := by
    intro j hj
    simpa only [Nat.add_assoc] using hinlet (a+j) (by omega)
  have heven : (s+a)%2=0 := by
    have hs := hphase a (by omega)
    have hz := hp 0 (by decide)
    simp only [Nat.add_zero] at hz
    omega
  have hmargin : ∀ u, s+a≤u → u≤s+a+7 → origin u+3≤K := by
    intro u hu hu'
    exact ho u (by omega) (by omega)
  have hno := FiniteElevenSixteenHighTailMaskProjection.fields_eleven_sixteen_high_tail_mask
    E h (s+a) K (by omega) hK heven hmargin d.val d.isLt
  apply hno
  rcases hpattern with ⟨a0,a1,a2,a3,a4,a5,a6,a7,l0,l1,l2⟩
  exact ⟨(hv 0 (by decide)).symm.trans a0,
    (hv 1 (by decide)).symm.trans a1,
    (hv 2 (by decide)).symm.trans a2,
    (hv 3 (by decide)).symm.trans a3,
    (hv 4 (by decide)).symm.trans a4,
    (hv 5 (by decide)).symm.trans a5,
    (hv 6 (by decide)).symm.trans a6,
    (hv 7 (by decide)).symm.trans a7,
    (hl 0 (by decide)).symm.trans l0,
    (hl 1 (by decide)).symm.trans l1,
    (hl 2 (by decide)).symm.trans l2⟩

#print axioms fields_binary_family_noWord
#print axioms fields_ninth_family_noWord
#print axioms fields_triple_noWord
#print axioms fields_high_noWord
end UniformSixRelaxationProbe.FinitePhysicalInheritedMaskMonitors
