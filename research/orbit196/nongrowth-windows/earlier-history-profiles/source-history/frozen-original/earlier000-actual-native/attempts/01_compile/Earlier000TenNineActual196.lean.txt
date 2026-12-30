import P196.Direct196Nongrowth.Earlier000TenNineThirdColumn
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
Literal196 transport of the complete raw000 second/third-column result.
The SAME supplied p at T-6 and g at T-3 determine the actual width and
every active output coefficient. T>=7 supplies positive age for U.
The accepted one-six delay theorem gives U2>=4 without a new163
obstruction; the physical bound U2<=4 then forces U2=4.
No center, finite-ray, original24, incoming-growth, or extra history
assumption is added. This is not a proof of the196 conjecture.
-/
namespace P196.Direct196Nongrowth.Earlier000TenNineActual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000TenNineThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem parent_width (t K : Nat) (h : t + 11 ≤ 4 * K) :
    3 ≤ K := by omega
private theorem previous_clock (t : Nat) (ht : 1 ≤ t) :
    t - 1 + 1 = t := by omega
private theorem earlier_clock (T : Nat) (hT : 7 ≤ T) :
    T - 6 + 3 = T - 3 := by omega
private theorem earlier_positive (T : Nat) (hT : 7 ≤ T) :
    1 ≤ T - 6 := by omega
private theorem zero_lt (L : Nat) (hL : 3 ≤ L) : 0 < L := by omega
private theorem one_lt (L : Nat) (hL : 3 ≤ L) : 1 < L := by omega
private theorem two_lt (L : Nat) (hL : 3 ≤ L) : 2 < L := by omega
private theorem two_le (L : Nat) (hL : 3 ≤ L) : 2 ≤ L := by omega
private theorem binary_nonzero (c : Nat) (hc : c ≤ 1) (hn : c ≠ 0) :
    c = 1 := by omega
private theorem one_head_conflict (a : Nat) (ha : a = 1) (hb : 2 ≤ a) :
    False := by omega
private theorem delayed_lower (a b c : Nat) (hb : 4 ≤ b)
    (hc : c = a + b) : 4 ≤ c := by omega
private theorem excludes_two (a : Nat) (ha : 4 ≤ a) : a ≠ 2 := by omega
private theorem excludes_three (a : Nat) (ha : 4 ≤ a) : a ≠ 3 := by omega

private theorem iterPairs000 (u : Nat → Nat) (L : Nat)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0) :
    iterPairs u L 3 =
      (L, nextColumns (nextColumns (nextColumns u L) L) L) := by
  simp only [iterPairs, nextWidth, hcU, hcV, hcR, if_true]

theorem positive_age_one_six_third_lower_bound
    (t L : Nat) (p : Nat → Nat)
    (ht : 1 ≤ t)
    (hp : Canonical (orbit 196 t) p L)
    (hL : 3 ≤ L)
    (h0 : columnSum p L 0 = 1)
    (h1 : columnSum p L 1 = 6) :
    4 ≤ columnSum p L 2 := by
  obtain ⟨d, K, hd, hLower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 1)
  have hK : 3 ≤ K := parent_width (t - 1) K hLower
  let q := columnSum d K
  have ha : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ hd
  obtain ⟨e, he, hm⟩ := representation_next
    (orbit 196 (t - 1)) d q K hd (fun _ _ => rfl)
  have hTime : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit 196 (t - 1 + 1) = orbit 196 t
    rw [previous_clock t ht]
  rw [hTime] at he
  have hPrefix :
      DecimalPrefixObstruction.Prefix (nextColumns q K) (nextWidth q K)
        1 6 (columnSum p L 2) :=
    (DecimalPrefixObstruction.represented_prefix_iff
      (orbit 196 t) e p (nextColumns q K) (nextWidth q K) L
      1 6 (columnSum p L 2) he hp hm).mpr ⟨hL, h0, h1, rfl⟩
  have hBound : carry q K ≤ 1 :=
    carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have hNotFlat : carry q K ≠ 0 := by
    intro hz
    exact one_head_conflict (nextColumns q K 0) hPrefix.2.1
      (DecimalPrefixObstruction.no_overflow_outer_ge_two q K ha hz)
  have hc : carry q K = 1 := binary_nonzero (carry q K) hBound hNotFlat
  have hDelay : 4 ≤ extended q K (K - 2) :=
    (DecimalPrefixObstruction.overflow_one_six_forces_large_delay
      q K ha hK hc hPrefix.2.1 hPrefix.2.2.1).2.2
  have hEmission := folded_emission_overflow q K 2 (two_lt K hK) hc
  have hThird : nextColumns q K 2 = columnSum p L 2 := hPrefix.2.2.2
  rw [hThird] at hEmission
  exact delayed_lower ((q 2 + carry q 2) % 10)
    (extended q K (K - 2)) (columnSum p L 2) hDelay hEmission

theorem actual196000_ten_nine_third_profiles
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 7 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 1)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0)
    (hG : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9) :
    let u := columnSum p L
    W = L ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    ((let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     v 0 = 2 ∧ r 0 = 5 ∧
     carry u 1 = 0 ∧ carry v 1 = 0 ∧ carry r 1 = 0 ∧
     carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
     carry r (L - 1) = g 0 - 10 ∧
     nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L ∧
     carry u 2 = 0 ∧ carry v 2 = v 1 / 10 ∧ carry r 2 = r 1 / 10 ∧
     0 = (u 1 + carry u (L - 2)) / 10 ∧
     1 = (v 1 + carry v (L - 2)) / 10 ∧
     g 0 = 10 + (r 1 + carry r (L - 2)) / 10 ∧
     SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) ∧
     SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := columnSum g W
     ThirdProfiles (u 2) (v 2) (r 2) (g 2)
       (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) ∧
     ((2 ≤ u 2 ∧ u 2 ≤ 4) ∧ g 2 ≤ 17) ∧
     (u 2 ≠ 2 → u 2 ≠ 3 →
      u 2 = 4 ∧
      ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
        r 2 = 17 + carry v (L - 3) ∧
        g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
       (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
        r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
      (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17)))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     u 1 = 6 ∧ u 2 = 4 ∧
     ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
       r 2 = 17 + carry v (L - 3) ∧
       columnSum g W 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
      (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
       r 2 = 9 ∧ carry r (L - 3) = 1 ∧ columnSum g W 2 = 9)) ∧
     (columnSum g W 2 = 9 ∨ columnSum g W 2 = 14 ∨
      columnSum g W 2 = 15 ∨ columnSum g W 2 = 16 ∨
      columnSum g W 2 = 17)) := by
  let u := columnSum p L
  let v := nextColumns u L
  let r := nextColumns v L
  let gRaw := nextColumns r L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible _ _ _ hp
  have hIter : iterPairs u L 3 = (L, gRaw) :=
    iterPairs000 u L hcU hcV hcR
  obtain ⟨d, hd, hm⟩ := iterPairs_representation
    (orbit 196 (T - 6)) p u L 3 hp (fun _ _ => rfl)
  rw [hIter] at hd hm
  have hTime : orbit (orbit 196 (T - 6)) 3 = orbit 196 (T - 3) := by
    rw [← LychrelCertificates.orbit_add, earlier_clock T hT]
  rw [hTime] at hd
  obtain ⟨hWidth, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (T - 3)) d g L W hd hg
  have hMap : ∀ i, i < W → gRaw i = columnSum g W i := by
    intro i hi
    have hiL : i < L := by simpa only [hWidth] using hi
    exact (hm i hiL).symm.trans (hSame i hiL)
  have hW : 3 ≤ W := by simpa only [hWidth] using hL
  have hZeroW : 0 < W := zero_lt W hW
  have hOneW : 1 < W := one_lt W hW
  have hTwoW : 2 < W := two_lt W hW
  have hRaw : gRaw 0 = 10 := (hMap 0 hZeroW).trans hG
  have hRaw1 : gRaw 1 = 9 := (hMap 1 hOneW).trans hG1
  have hPhysical := physical000_ten_nine_third_profiles
    u L hu hL hu0 hcU hcV hcR hRaw hRaw1
  have hPorts := physical000_ten_nine_profile
    u L hu (two_le L hL) hu0 hcU hcV hcR hRaw hRaw1
  have hU1 : u 1 = 6 := hPorts.1
  have hLower : 4 ≤ u 2 := positive_age_one_six_third_lower_bound
    (T - 6) L p (earlier_positive T hT) hp hL hu0 hU1
  have hNotTwo : u 2 ≠ 2 := excludes_two (u 2) hLower
  have hNotThree : u 2 ≠ 3 := excludes_three (u 2) hLower
  have hResolved := hPhysical.2.2.2 hNotTwo hNotThree
  dsimp only at hPhysical hResolved
  rw [hMap 0 hZeroW, hMap 1 hOneW, hMap 2 hTwoW] at hPhysical
  rw [hMap 2 hTwoW] at hResolved
  refine ⟨hWidth.symm, ?_, hPhysical, hU1, hResolved⟩
  intro i hi
  rw [hIter]
  exact hMap i hi

#print axioms positive_age_one_six_third_lower_bound
#print axioms actual196000_ten_nine_third_profiles

end P196.Direct196Nongrowth.Earlier000TenNineActual196
