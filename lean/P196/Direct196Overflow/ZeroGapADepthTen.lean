import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ZeroGapBDepthNine
namespace Direct196Overflow.ZeroGapADepthTen
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge
open SevenColumnProjection Agent124.PrefixK
open Direct196Overflow.RegularLengthFilter
set_option Elab.async false

/-- The saved A second seed includes both followers and all gap lengths. -/
def secondFamily (p : List Nat) : Prop :=
  ∃ m, p ∈ ZeroGapASecond.rowsZero m ∨ p ∈ ZeroGapASecond.rowsEleven m

private theorem previous_second (t L m b : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hL : m + 6 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b) :
    ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      (wordPrefix (columnSum f (L - 1)) (m + 5) ∈ ZeroGapASecond.rowsZero m ∨
       wordPrefix (columnSum f (L - 1)) (m + 5) ∈ ZeroGapASecond.rowsEleven m) := by
  obtain ⟨e,he,_,hsource,_⟩ :=
    ZeroGap196Strong.previous_A_prefix t L m b d (by omega) hcan hb (by omega) hp
  have hex : ∃ a, (a = 10 ∨ a = 15) ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m a := by
    rcases hsource with h | h
    · exact ⟨10,Or.inl rfl,h.2⟩
    · exact ⟨15,Or.inr rfl,h.2⟩
  obtain ⟨a,ha,hpa⟩ := hex
  obtain ⟨f,hf,hcarry,_,hrows⟩ :=
    ZeroGapASecondActual.previous_source_prefix (t - 1) L m a e
      (by omega) hm hL he ha hpa
  rw [show (t - 1) - 1 = t - 2 by omega] at hf
  refine ⟨f,hf,hcarry,?_⟩
  rcases hrows with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- The known final two steps have widths L-1,L,L. Existing numeric width
bounds on the earlier interval keep the nonfull A prefix fitting. -/
theorem nonfull_A_earlier_fit (t L m b s : Nat) (d : Nat → Nat)
    (hm : 1 ≤ m) (hs : 3 ≤ s) (hst : s ≤ t) (hbound : s ≤ 2 * m + 5)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hlarge : 2 * m + 9 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b) :
    ∃ u K, Canonical (orbit 196 (t - s)) u K ∧
      m + 5 ≤ K ∧ 2 * L ≤ 2 * K + s + 3 := by
  obtain ⟨f,hf,_,_⟩ :=
    previous_second t L m b d (by omega) hm hcan hb (by omega) hp
  obtain ⟨u,K,hu,_,_⟩ := numeric196_width_bounds (t - s)
  obtain ⟨v,W,hv,_,hupper⟩ :=
    numeric_width_bounds (orbit 196 (t - s)) u K (s - 2) hu
  have htime : (t - s) + (s - 2) = t - 2 := by omega
  rw [← LychrelCertificates.orbit_add, htime] at hv
  have hW : W = L - 1 :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hv hf).1
  rw [hW] at hupper
  exact ⟨u,K,hu,by omega,by omega⟩

/-- An actual nonfull A target at t>=110 yields a fitting length>=9
canonical source at t-10, in eight exact preimages of the audited seed.
The FwdW3 guard applies to that SAME source, not to another time. -/
theorem actual_depth10_guard (t L m b : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hlarge : 2 * m + 9 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b) :
    ∃ u K, Canonical (orbit 196 (t - 10)) u K ∧
      m + 5 ≤ K ∧
      9 ≤ (wordPrefix (columnSum u K) (m + 5)).length ∧
      RegularPrefixGuard.guardLanguage
        (Agent124.Forward.Mem Agent124.FwdW3.fset)
        (wordPrefix (columnSum u K) (m + 5)) ∧
      iterate secondFamily 8 (wordPrefix (columnSum u K) (m + 5)) := by
  obtain ⟨u,K,hu,hfit,_⟩ :=
    nonfull_A_earlier_fit t L m b 10 d (by omega) (by decide)
      (by omega) (by omega) hcan hb hlarge hp
  obtain ⟨f,hf,_,hrows⟩ :=
    previous_second t L m b d (by omega) (by omega) hcan hb (by omega) hp
  have hend : Canonical (orbit 196 ((t - 10) + 8)) f (L - 1) := by
    have htime : (t - 10) + 8 = t - 2 := by omega
    rw [htime]
    exact hf
  have htarget : secondFamily (wordPrefix (columnSum f (L - 1)) (m + 5)) :=
    ⟨m,hrows⟩
  have hinverse := ZeroGapBDepthNine.ordinary_prefix_preimages
    196 (t - 10) 8 (m + 5) K (L - 1) u f hu hend (by omega)
      hfit secondFamily htarget
  have hlen : 9 ≤ (wordPrefix (columnSum u K) (m + 5)).length := by
    simp only [wordPrefix_eq_range_map, List.length_map, List.length_range]
    omega
  have hfirst : (wordPrefix (columnSum u K) (m + 5)).take 3 =
      wordPrefix (columnSum u K) 3 := by
    simp only [wordPrefix_eq_range_map, ← List.map_take, List.take_range,
      Nat.min_eq_left (by omega : 3 ≤ m + 5)]
  have hguard := RegularPrefixGuard.late_canonical_guard (t - 10) K u
    (wordPrefix (columnSum u K) (m + 5)) hu (by omega) (by omega) hfirst
  exact ⟨u,K,hu,hfit,hlen,
    (RegularPrefixGuard.guard_language_iff
      (Agent124.Forward.Mem Agent124.FwdW3.fset)
      (wordPrefix (columnSum u K) (m + 5))).mpr hguard,hinverse⟩

#print axioms nonfull_A_earlier_fit
#print axioms actual_depth10_guard
end Direct196Overflow.ZeroGapADepthTen
