import P196.Direct196Nongrowth.FirstThreePrefixPredecessors
import P5AfterFiveExclusion

/-! Complete first-three-prefix exclusions, without fourth/fifth-column
hypotheses. The accepted R-after3 cut and incoming-growth theorem are used
directly. Every numeric theorem retains the supplied canonical target,
positive seed, and explicit age bound. -/
namespace P196.Direct196Nongrowth.FirstThreePrefixExclusion
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.FirstThreePrefixPredecessors
open P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing
open P196.Direct196Nongrowth.P5AfterFiveExclusion
set_option autoImplicit false
set_option Elab.async false

/-- All [14,9,5] prefixes are excluded after age4, with no tail condition. -/
theorem numeric_after_four_no_fourteen_nine_five
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (q : Nat → Nat) (L : Nat) (hq : Canonical (orbit n t) q L) :
    ¬ Prefix (columnSum q L) L 14 9 5 := by
  intro hPrefix
  obtain ⟨r,N,hr⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  have hClock : (t-1)+1=t := by omega
  have hqStep : Canonical (step (orbit n (t-1))) q L := by
    change Canonical (orbit n ((t-1)+1)) q L
    rw [hClock]
    exact hq
  obtain ⟨f,hf,hRep⟩ := representation_next (orbit n (t-1)) r (columnSum r N) N
    hr (fun _ _ => rfl)
  have hRaw : Prefix (nextColumns (columnSum r N) N)
      (nextWidth (columnSum r N) N) 14 9 5 :=
    (represented_prefix_iff (step (orbit n (t-1))) f q
      (nextColumns (columnSum r N) N) (nextWidth (columnSum r N) N) L
      14 9 5 hf hqStep hRep).mpr hPrefix
  have hrA : Admissible N (columnSum r N) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) r N hr
  have hInverse := raw_fourteen_nine_five_inverse (columnSum r N) N hrA hRaw
  exact numeric_after_three_no_seven_four_twelve n (t-1) hn (by omega) r N hr hInverse.2.1

/-- The entire [5,4,15] cylinder is excluded after age5. Incoming growth
is supplied by the accepted actual-orbit theorem, not assumed separately. -/
theorem numeric_after_five_no_five_four_fifteen
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (p : Nat → Nat) (L : Nat) (hp : Canonical (orbit n t) p L) :
    ¬ Prefix (columnSum p L) L 5 4 15 := by
  intro hPrefix
  obtain ⟨q,N,hq⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  obtain ⟨_hL5,_hN4,hGrow,_hLN,hWidth,hMap⟩ :=
    five_four_fifteen_incoming_growing n t hn (by omega) q p N L
      hq hp hPrefix.1 hPrefix.2
  have hRaw : Prefix (nextColumns (columnSum q N) N)
      (nextWidth (columnSum q N) N) 5 4 15 :=
    (prefix_transport (nextColumns (columnSum q N) N) (columnSum p L)
      (nextWidth (columnSum q N) N) L 5 4 15 hWidth
      (fun i hi => hMap i (by simpa only [hWidth] using hi))).mpr hPrefix
  have hqA : Admissible N (columnSum q N) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) q N hq
  have hInverse := raw_growing_five_four_fifteen_inverse
    (columnSum q N) N hqA hGrow hRaw
  exact numeric_after_four_no_fourteen_nine_five n (t-1) hn (by omega) q N hq hInverse.1

/-- Literal196 specialization, retaining the caller's full canonical row. -/
theorem decimal196_after_five_no_five_four_fifteen
    (t : Nat) (ht : 5 ≤ t) (p : Nat → Nat) (L : Nat)
    (hp : Canonical (orbit 196 t) p L) :
    ¬ Prefix (columnSum p L) L 5 4 15 :=
  numeric_after_five_no_five_four_fifteen 196 t (by decide) ht p L hp

#print axioms numeric_after_four_no_fourteen_nine_five
#print axioms numeric_after_five_no_five_four_fifteen
#print axioms decimal196_after_five_no_five_four_fifteen
end P196.Direct196Nongrowth.FirstThreePrefixExclusion
