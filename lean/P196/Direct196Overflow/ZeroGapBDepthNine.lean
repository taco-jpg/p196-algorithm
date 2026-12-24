import P196.Direct196Overflow.ZeroGapBThirdActual
import P196.Direct196Overflow.RegularLengthFilter
import P196.Direct196Overflow.RegularPrefixGuard

/-! Bind saved prefix inverse languages to actual ordinary time.
A fitting prefix remains long throughout a forward ordinary trajectory.
For nonfull B, the existing numeric width estimate and three forced
same-width steps keep the prefix fitting nine steps earlier. The FwdW3
guard is applied only to that exact earlier canonical word at time>=100.
No numerical NFA table or emptiness assertion is assumed or certified. -/
namespace Direct196Overflow.ZeroGapBDepthNine
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge
open SevenColumnProjection Agent124.PrefixK
open Direct196Overflow.RegularLengthFilter
set_option Elab.async false

private theorem prefix_congr (q r : Nat → Nat) (L k : Nat)
    (hk : k ≤ L) (h : ∀ i, i < L → q i = r i) :
    wordPrefix q k = wordPrefix r k := by
  have he := projectK_congr k q r L h
  simpa only [projectK_long k q L hk, projectK_long k r L hk] using he

/-- Every step of this actual ordinary segment induces the saved exact
LongCompatible preimage relation, because the prefix already fits at the
initial time and widths never decrease. -/
theorem ordinary_prefix_preimages (seed t n k L W : Nat) (d e : Nat → Nat)
    (hstart : Canonical (orbit seed t) d L)
    (hfinish : Canonical (orbit seed (t + n)) e W)
    (hk : 0 < k) (hfit : k ≤ L)
    (P : List Nat → Prop) (hP : P (wordPrefix (columnSum e W) k)) :
    iterate P n (wordPrefix (columnSum d L) k) := by
  induction n generalizing t L d with
  | zero =>
      have hend : Canonical (orbit seed t) e W := by simpa using hfinish
      obtain ⟨hW,hdigits⟩ :=
        SevenColumnKernel.PalindromeBridge.canonical_unique hstart hend
      subst W
      have hcols : ∀ i, i < L → columnSum d L i = columnSum e L i := by
        intro i hi
        simp only [columnSum, reflected]
        rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]
      change P (wordPrefix (columnSum d L) k)
      rw [prefix_congr (columnSum d L) (columnSum e L) L k hfit hcols]
      exact hP
  | succ n ih =>
      let q := columnSum d L
      have ha : Admissible L q := canonical_admissible _ _ _ hstart
      obtain ⟨f,hnext,hrep⟩ :=
        representation_next (orbit seed t) d q L hstart (fun _ _ => rfl)
      change Canonical (orbit seed (t + 1)) f (nextWidth q L) at hnext
      have hend : Canonical (orbit seed ((t + 1) + n)) e W := by
        have htime : (t + 1) + n = t + (n + 1) := by omega
        rw [htime]
        exact hfinish
      have hfitNext : k ≤ nextWidth q L :=
        Nat.le_trans hfit (width_le_nextWidth q L)
      have htail : iterate P n
          (wordPrefix (columnSum f (nextWidth q L)) k) :=
        ih (t := t + 1) (L := nextWidth q L) (d := f) hnext hend hfitNext
      have hprefix := prefix_congr
        (columnSum f (nextWidth q L)) (nextColumns q L)
        (nextWidth q L) k hfitNext hrep
      have hcomp := actual_longCompatible q L k ha hk hfit
      change preimage (iterate P n) (wordPrefix q k)
      refine ⟨wordPrefix (nextColumns q L) k, ?_, hcomp⟩
      rw [← hprefix]
      exact htail

/-- The nonfull B width gap pays for an earlier ordinary source. The final
three actual steps have equal width by the existing B predecessor theorem;
the remaining interval uses the already verified numeric_width_bounds. -/
theorem nonfull_B_earlier_fit (t L m b s : Nat) (d : Nat → Nat)
    (hm : 1 ≤ m) (hs : 3 ≤ s) (hst : s ≤ t) (hbound : s ≤ 2 * m + 8)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hlarge : 2 * m + 8 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m b) :
    ∃ u K, Canonical (orbit 196 (t - s)) u K ∧
      m + 4 ≤ K ∧ 2 * L ≤ 2 * K + s := by
  obtain ⟨_,e,f,g,he,hf,hg,hce,hcf,hcg,hpe,hpf,hpg,hcases⟩ :=
    ZeroGapBThirdActual.previous_three_B_prefixes t L m b d
      (by omega) hm hcan hb (by omega) hp
  obtain ⟨u,K,hu,_,_⟩ := numeric196_width_bounds (t - s)
  obtain ⟨v,W,hv,_,hupper⟩ :=
    numeric_width_bounds (orbit 196 (t - s)) u K (s - 3) hu
  have htime : (t - s) + (s - 3) = t - 3 := by omega
  rw [← LychrelCertificates.orbit_add, htime] at hv
  have hW : W = L :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hv hg).1
  rw [hW] at hupper
  exact ⟨u,K,hu,by omega,by omega⟩

/-- The exact all-gap second inverse seed used by the B regular language. -/
def secondFamily (p : List Nat) : Prop :=
  ∃ m w, w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11 ∧
    p = 2 :: 17 :: w

/-- An actual nonfull B target at t>=109 supplies a fitting length>=8
source word at t-9, in seven exact preimages of the second inverse seed,
whose SAME first-three prefix passes the established FwdW3 invariant.
No complete-B exception is included and no guard is moved to another time. -/
theorem actual_depth9_guard (t L m b : Nat) (d : Nat → Nat)
    (ht : 109 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hlarge : 2 * m + 8 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m b) :
    b = 11 ∧ ∃ u K, Canonical (orbit 196 (t - 9)) u K ∧
      m + 4 ≤ K ∧
      8 ≤ (wordPrefix (columnSum u K) (m + 4)).length ∧
      RegularPrefixGuard.guardLanguage
        (Agent124.Forward.Mem Agent124.FwdW3.fset)
        (wordPrefix (columnSum u K) (m + 4)) ∧
      iterate secondFamily 7 (wordPrefix (columnSum u K) (m + 4)) := by
  obtain ⟨u,K,hu,hfit,_⟩ :=
    nonfull_B_earlier_fit t L m b 9 d (by omega) (by decide)
      (by omega) (by omega) hcan hb hlarge hp
  obtain ⟨hb',e,f,he,hf,hce,hcf,hpe,hlang,hcases⟩ :=
    ZeroGapBSecondActual.previous_two_B_prefixes t L m b d
      (by omega) hcan hb (by omega) hp
  obtain ⟨w,hw,hpf⟩ := hlang
  have hend : Canonical (orbit 196 ((t - 9) + 7)) f L := by
    have htime : (t - 9) + 7 = t - 2 := by omega
    rw [htime]
    exact hf
  have htarget : secondFamily (wordPrefix (columnSum f L) (m + 4)) :=
    ⟨m,w,hw,hpf⟩
  have hinverse := ordinary_prefix_preimages 196 (t - 9) 7 (m + 4)
    K L u f hu hend (by omega) hfit secondFamily htarget
  have hlen : 8 ≤ (wordPrefix (columnSum u K) (m + 4)).length := by
    simp only [wordPrefix_eq_range_map, List.length_map, List.length_range]
    omega
  have hfirst : (wordPrefix (columnSum u K) (m + 4)).take 3 =
      wordPrefix (columnSum u K) 3 := by
    simp only [wordPrefix_eq_range_map, ← List.map_take, List.take_range,
      Nat.min_eq_left (by omega : 3 ≤ m + 4)]
  have hguard := RegularPrefixGuard.late_canonical_guard (t - 9) K u
    (wordPrefix (columnSum u K) (m + 4)) hu (by omega) (by omega) hfirst
  exact ⟨hb',u,K,hu,hfit,hlen,
    (RegularPrefixGuard.guard_language_iff
      (Agent124.Forward.Mem Agent124.FwdW3.fset)
      (wordPrefix (columnSum u K) (m + 4))).mpr hguard,hinverse⟩

#print axioms ordinary_prefix_preimages
#print axioms nonfull_B_earlier_fit
#print axioms actual_depth9_guard
end Direct196Overflow.ZeroGapBDepthNine
