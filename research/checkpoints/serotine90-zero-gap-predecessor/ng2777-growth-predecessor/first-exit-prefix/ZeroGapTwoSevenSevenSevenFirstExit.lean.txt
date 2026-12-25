import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation
import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport

/-!
SOURCE_ONLY_NATIVE_PENDING.

Finite-prefix composition of the existing three-layer cell endpoints.
No local cell classification is reproved. All same-row joins remain fixed
through induction. The first4/14/9 exit remains a live alternative.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def StableNineCell (q r p : Nat → Nat) (L W V i : Nat) : Prop :=
  q i = 9 ∧ r i = 9 ∧ p i = 9 ∧
  carry q (i+1) = 1 ∧ carry q (L-(i+1)) = 0 ∧
  carry r (i+1) = 0 ∧ carry r (W-(i+1)) = 1 ∧
  carry p (i+1) = 1 ∧ carry p (V-(i+1)) = 0

def FourFourteenNineExit (q r p : Nat → Nat) (L W V i : Nat) : Prop :=
  q i = 4 ∧ r i = 14 ∧ p i = 9 ∧
  carry q (i+1) = 0 ∧ carry q (L-(i+1)) ≤ 1 ∧
  carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 1 ∧
  carry p (i+1) = 1 ∧ carry p (V-(i+1)) = 0

def ZeroTenOneMarker (q r p : Nat → Nat) (L W V i : Nat) : Prop :=
  q i = 0 ∧ r i = 10 ∧ p i = 1 ∧
  carry q (i+1) = 0 ∧ carry q (L-(i+1)) ≤ 1 ∧
  carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 1 ∧
  carry p (i+1) = 0 ∧ carry p (V-(i+1)) = 1

def StableNinePrefix (q r p : Nat → Nat) (L W V i j : Nat) : Prop :=
  ∀ k, i ≤ k → k < j → StableNineCell q r p L W V k

def NinePrefixAlternative (q r p : Nat → Nat) (L W V i j : Nat) : Prop :=
  (∃ s, i ≤ s ∧ s < j ∧ StableNinePrefix q r p L W V i s ∧
    FourFourteenNineExit q r p L W V s) ∨
  (StableNinePrefix q r p L W V i j ∧ ZeroTenOneMarker q r p L W V j)

private theorem stable_prefix_cons
    (q r p : Nat → Nat) (L W V i j : Nat)
    (hcell : StableNineCell q r p L W V i)
    (htail : StableNinePrefix q r p L W V (i+1) j) :
    StableNinePrefix q r p L W V i j := by
  intro k hki hkj
  by_cases he : k = i
  · subst k
    exact hcell
  · exact htail k (by omega) hkj

private theorem strip_walk
    (q r p : Nat → Nat) (L W V : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ k, k < W → nextColumns q L k = r k)
    (hV : nextWidth r W = V)
    (hrp : ∀ k, k < V → nextColumns r W k = p k)
    (n : Nat) :
    ∀ (i : Nat), 1 ≤ i → i+n < L →
      q (i-1) = 9 →
      carry q i = 1 → carry q (L-i) = 0 →
      carry r i = 0 → carry r (W-i) = 1 →
      carry p i = 1 → carry p (V-i) = 0 →
      (∀ k, i ≤ k → k < i+n → nextColumns p V k = 9) →
      nextColumns p V (i+n) = 4 →
      NinePrefixAlternative q r p L W V i (i+n) := by
  induction n with
  | zero =>
    intro i hi0 hi hprev hql hqh hrl hrh hpl hph hpre hmarker
    have hiL : i < L := by omega
    have hm : nextColumns p V i = 4 := by
      simpa only [Nat.add_zero] using hmarker
    have hcell := growth_two_nongrowth_nine_strip_four_marker
      q r p L W V i hq hr hp hi0 hiL hqG hrNG hpNG
      hW hqr hV hrp hprev hql hqh hrl hrh hpl hph hm
    refine Or.inr ⟨?_, ?_⟩
    · intro k hki hkj
      omega
    · simpa only [Nat.add_zero, ZeroTenOneMarker] using hcell
  | succ n ih =>
    intro i hi0 hi hprev hql hqh hrl hrh hpl hph hpre hmarker
    have hiL : i < L := by omega
    have h9 : nextColumns p V i = 9 := hpre i (Nat.le_refl i) (by omega)
    have hs := growth_two_nongrowth_nine_strip_step
      q r p L W V i hq hr hp hi0 hiL hqG hrNG hpNG
      hW hqr hV hrp hprev hql hqh hrl hrh hpl hph h9
    have hend : (i+1)+n = i+(n+1) := by omega
    rcases hs with hstable | htwo | hfour
    · have hcell : StableNineCell q r p L W V i := hstable
      rcases hstable with ⟨hq9, _, _, hqlNext, hqhNext,
        hrlNext, hrhNext, hplNext, hphNext⟩
      have hprevNext : q ((i+1)-1) = 9 := by
        simpa only [Nat.add_sub_cancel] using hq9
      have hpreNext : ∀ k, i+1 ≤ k → k < (i+1)+n →
          nextColumns p V k = 9 := by
        intro k hki hkj
        exact hpre k (by omega) (by omega)
      have hmarkerNext : nextColumns p V ((i+1)+n) = 4 := by
        rw [hend]
        exact hmarker
      have htail := ih (i+1) (by omega) (by omega)
        hprevNext hqlNext hqhNext hrlNext hrhNext hplNext hphNext
        hpreNext hmarkerNext
      rcases htail with ⟨s, hslo, hshi, hprefix, hexit⟩ | ⟨hprefix, hmark⟩
      · refine Or.inl ⟨s, by omega, by omega, ?_, hexit⟩
        exact stable_prefix_cons q r p L W V i s hcell hprefix
      · refine Or.inr ⟨?_, ?_⟩
        · have hwhole := stable_prefix_cons q r p L W V i ((i+1)+n)
            hcell hprefix
          simpa only [hend] using hwhole
        · simpa only [hend] using hmark
    · by_cases hlast : i+1 = i+(n+1)
      · have hnext4 : nextColumns p V (i+1) = 4 := by
          rw [hlast]
          exact hmarker
        rcases htwo with ⟨hq2, _, _, hqlNext, _, hrlNext, hrhNext,
          hplNext, hphNext⟩
        have hprevNext : q ((i+1)-1) = 2 := by
          simpa only [Nat.add_sub_cancel] using hq2
        exact False.elim (growth_two_nongrowth_no_four_after_two_exit
          q r p L W V (i+1) hq hr hp (by omega) (by omega)
          hqG hrNG hpNG hW hqr hV hrp hprevNext hqlNext
          hrlNext hrhNext hplNext hphNext hnext4)
      · have hnext9 : nextColumns p V (i+1) = 9 :=
          hpre (i+1) (by omega) (by omega)
        have hc : NineStripNextCases q r p L W V i := Or.inr (Or.inl htwo)
        have hclean := growth_two_nongrowth_nine_strip_lookahead
          q r p L W V i hq hr hp (by omega) hqG hrNG hpNG
          hW hqr hV hrp hc hnext9
        have hq2 : q i = 2 := htwo.1
        rcases hclean with hstable | hfour
        · have hq9 : q i = 9 := hstable.1
          omega
        · have hq4 : q i = 4 := hfour.1
          omega
    · refine Or.inl ⟨i, Nat.le_refl i, by omega, ?_, hfour⟩
      intro k hki hkj
      omega

/-- The entire finite output-nine prefix is retained. Either a first
4/14/9 cell occurs with all earlier cells stable, or the stable strip reaches
the4 marker and has its exact0/10/1 terminal entry. All thirteen coupled
fifth-entry facts remain. No surviving exit is declared impossible. -/
theorem growth_two_nongrowth_nine_prefix_first_exit_or_marker
    (q r p : Nat → Nat) (L W V j : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hj0 : 5 ≤ j) (hj : j < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hrprofile : PrefixCarryProfile r W 2 7 7 7 0 0 0 0 0 0 0 0)
    (hpLow4 : carry p 4 = 1) (hpHigh4 : carry p (V-4) = 0)
    (hpre : ∀ i, 4 ≤ i → i < j → nextColumns p V i = 9)
    (hmarker : nextColumns p V j = 4) :
    (q 3 = 14 ∧ q 4 = 9 ∧ r 4 = 4 ∧ p 4 = 9 ∧
      carry q 4 = 1 ∧ carry q 5 = 1 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = 0 ∧ carry q (L-5) = 0 ∧
      carry r 5 = 0 ∧ carry r (W-5) = 1 ∧
      carry p 5 = 1 ∧ carry p (V-5) = 0) ∧
      NinePrefixAlternative q r p L W V 5 j := by
  have hf := growth_two_nongrowth_nine_fifth_entry
    q r p L W V hq hr hp (by omega) hqG hrNG hpNG
    hW hqr hV hrp hrprofile hpLow4 hpHigh4 (hpre 4 (by decide) (by omega))
  refine ⟨hf, ?_⟩
  rcases hf with ⟨_, hq4, _, _, _, hql5, _, _, hqh5,
    hrl5, hrh5, hpl5, hph5⟩
  have hend : 5+(j-5) = j := by omega
  have hpre5 : ∀ k, 5 ≤ k → k < 5+(j-5) →
      nextColumns p V k = 9 := by
    intro k hk hjk
    exact hpre k (by omega) (by omega)
  have hmark5 : nextColumns p V (5+(j-5)) = 4 := by
    rw [hend]
    exact hmarker
  have hwalk := strip_walk q r p L W V hq hr hp hqG hrNG hpNG
    hW hqr hV hrp (j-5) 5 (by decide) (by omega)
    hq4 hql5 hqh5 hrl5 hrh5 hpl5 hph5 hpre5 hmark5
  simpa only [hend] using hwalk

#print axioms growth_two_nongrowth_nine_prefix_first_exit_or_marker

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit
