import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore

set_option autoImplicit false
set_option Elab.async false

example (p : Fin 4) :
    cycleCut p = witnessCut ⟨p.val, by omega⟩ := rfl

example (p : Fin 10) :
    (witnessCut p).prefix.yLow = 0 ∧
    (witnessCut p).prefix.yBack = 1 :=
  witness_y_ports p

example (p : Fin 4) :
    (cycleCut p).sourceLow = (cycleCut p).sourceBack ↔
    p.val = 0 ∨ p.val = 3 :=
  cycle_source_centre_iff p

example (p : Fin 4) :
    (cycleCut p).prefix.qLow ≠ (cycleCut p).prefix.qBack :=
  cycle_q_centre_mismatch p

example (S P Q Z Y : Nat → Nat) (h : Nat) (p : Fin 4)
    (hCut : sameEarlierCut S P Q Z Y (2 * h) h = cycleCut p) :
    p.val = 0 ∨ p.val = 3 :=
  even_source_centre_phases S P Q Z Y h p hCut

example (S P Q Z Y : Nat → Nat) (h : Nat) (p : Fin 4)
    (hCut : sameEarlierCut S P Q Z Y (2 * h) h = cycleCut p) :
    False :=
  even_cycle_centre_impossible S P Q Z Y h p hCut

example (S P Q Z Y : Nat → Nat) (h : Nat) (p : Fin 10)
    (hCut : sameEarlierCut S P Q Z Y (2 * h + 1) (h + 1) = witnessCut p) :
    False :=
  odd_witness_centre_impossible S P Q Z Y h p hCut

example (Y : Nat → Nat) (h : Nat) (hY : Admissible (2 * h + 1) Y) :
    Y h ≠ 9 :=
  odd_middle_not_nine Y h hY

example (Y : Nat → Nat) (L i : Nat) (hY : Admissible L Y)
    (hi : i < L) (hLow : carry Y i = 0)
    (hBack : backCarry Y L i = 1) (hSmall : Y i ≤ 9) :
    Y i = 9 ∧ carry Y (i + 1) = 0 ∧
    backCarry Y L (i + 1) = 1 :=
  reverse_low_step Y L i hY hi hLow hBack hSmall

example (Y : Nat → Nat) (L a n : Nat) (hY : Admissible L Y)
    (hStart : carry Y a = 0 ∧ backCarry Y L a = 1)
    (hBound : a + n ≤ L)
    (hSmall : ∀ i, a ≤ i → i < a + n → Y i ≤ 9) :
    carry Y (a + n) = 0 ∧ backCarry Y L (a + n) = 1 :=
  reverse_low_strip Y L a n hY hStart hBound hSmall

example (Y : Nat → Nat) (L a : Nat) (hY : Admissible L Y)
    (hRoom : 2 * a ≤ L) (hLow : carry Y a = 0)
    (hBack : backCarry Y L a = 1) :
    ∃ r, a ≤ r ∧ 2 * r < L ∧ 10 ≤ Y r :=
  reverse_zero_one_forces_high Y L a hY hRoom hLow hBack

example (S P Q Z Y A : Nat → Nat) (K a : Nat) (p : Fin 10)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 2 * a ≤ K + 1)
    (hCut : sameEarlierCut S P Q Z Y K a = witnessCut p) :
    ∃ r, a ≤ r ∧ 2 * r < K + 1 ∧ 10 ≤ Y r ∧
    carry Y (r + 1) = 1 ∧
    (∀ q : Fin 10, sameEarlierCut S P Q Z Y K (r + 1) ≠ witnessCut q) :=
  witness_cut_forces_exit S P Q Z Y A K a p hRows hRoom hCut

example (S P Q Z Y A : Nat → Nat) (K a : Nat) (p : Fin 10)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 2 * a ≤ K + 1)
    (hCut : sameEarlierCut S P Q Z Y K a = witnessCut p) :
    ¬ (∀ r, a ≤ r → 2 * r < K + 1 → Y r = 9) :=
  witness_nines_cannot_reach_centre S P Q Z Y A K a p hRows hRoom hCut

example (S v P Q Z Y A : Nat → Nat) (K m a : Nat) (p : Fin 10)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hPorts : SixNineZeroPorts S v K) (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (ha : a ≤ m)
    (hCut : sameEarlierCut S P Q Z Y K a = witnessCut p) :
    (Admissible K S ∧ carry S K = 0 ∧
      (∀ i, i < K → nextColumns S K i = P i) ∧
      SixNineZeroPorts S v K ∧ FourStepRows P Q Z Y A K ∧
      FirstHighCut P K 3 m) ∧
    S 0 = 3 ∧ S 1 = 4 ∧ S 2 = 10 ∧
    (∃ r, a ≤ r ∧ 2 * r < K + 1 ∧ 10 ≤ Y r ∧
      carry Y (r + 1) = 1 ∧
      (∀ q : Fin 10, sameEarlierCut S P Q Z Y K (r + 1) ≠ witnessCut q)) :=
  paired_source_endpoint S v P Q Z Y A K m a p hS hSng hSP hPorts hRows hFirst ha hCut

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.cycleCut
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.witness_y_ports
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.cycle_source_centre_iff
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.cycle_q_centre_mismatch
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.even_source_centre_phases
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.even_cycle_centre_impossible
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.odd_witness_centre_impossible
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.odd_middle_not_nine
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.reverse_low_step
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.reverse_low_strip
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.reverse_zero_one_forces_high
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.witness_cut_forces_exit
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.witness_nines_cannot_reach_centre
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore.paired_source_endpoint
