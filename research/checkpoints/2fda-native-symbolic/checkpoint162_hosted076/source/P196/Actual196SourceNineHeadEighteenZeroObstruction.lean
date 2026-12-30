import P196.Actual196SourceNineHeadEighteenZeroCertificate
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Actual elimination of the complete fourth-zero head-eighteen six-column arm.
Each step uses the SAME canonical predecessor returned by previous_columns.
The complete prefix rules out width six, so the next local predecessor step
adds no age or width assumption. The finite certificate is native-pending.
The actual_six_predecessor helper is copied exactly from source a57f194e,
with zero helper novelty and no imported acceptance claim for that source.
-/
namespace Actual196SourceNineHeadEighteenZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SourceNineHeadEighteenZeroCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_six_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      wordPrefix (columnSum e K) 6 ∈ prefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 6 ≤ K := by omega
  have hcols : wordPrefix (nextColumns q K) 6 = wordPrefix (columnSum d L) 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 6 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hw,hmap,hmem⟩

private theorem actual_six_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p)
    (hbad : BreaksSixReflection p) : 7 ≤ L := by
  by_cases hlarge : 7 ≤ L
  · exact hlarge
  · have hLeq : L = 6 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
    have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
    change columnSum d L 0 = p.getD 0 0 at h0
    change columnSum d L 1 = p.getD 1 0 at h1
    change columnSum d L 2 = p.getD 2 0 at h2
    change columnSum d L 3 = p.getD 3 0 at h3
    change columnSum d L 4 = p.getD 4 0 at h4
    change columnSum d L 5 = p.getD 5 0 at h5
    have hi0 : L-1-0 = 5 := by omega
    have hi1 : L-1-1 = 4 := by omega
    have hi2 : L-1-2 = 3 := by omega
    rw [hi0,h0,h5] at hs0
    rw [hi1,h1,h4] at hs1
    rw [hi2,h2,h3] at hs2
    rcases hbad with hbad0 | hbad1 | hbad2
    · exact False.elim (hbad0 hs0)
    · exact False.elim (hbad1 hs1)
    · exact False.elim (hbad2 hs2)

private theorem actual_level4_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p) (hmember : p ∈ level4) :
    False := by
  obtain ⟨_e,_K,_he,_hK,_hw,_hmap,hmem⟩ := actual_six_predecessor t L d p hL hd hp
  have hempty := head_eighteen_czero_sixth_certificate.2.2.2.2.1 p hmember
  rw [hempty] at hmem
  simp only [List.not_mem_nil] at hmem

private theorem actual_level3_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p) (hmember : p ∈ level3) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_six_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 6 ∈ level4 :=
    head_eighteen_czero_sixth_certificate.2.2.2.1 p hmember _ hmem
  have hbad := head_eighteen_czero_sixth_certificate.2.2.2.2.2.2.2.2.2 _ hnext
  have hK7 := actual_six_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 6) hK he rfl hbad
  exact actual_level4_impossible (t-1) K e
    (wordPrefix (columnSum e K) 6) hK7 he rfl hnext

private theorem actual_level2_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p) (hmember : p ∈ level2) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_six_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 6 ∈ level3 :=
    head_eighteen_czero_sixth_certificate.2.2.1 p hmember _ hmem
  have hbad := head_eighteen_czero_sixth_certificate.2.2.2.2.2.2.2.2.1 _ hnext
  have hK7 := actual_six_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 6) hK he rfl hbad
  exact actual_level3_impossible (t-1) K e
    (wordPrefix (columnSum e K) 6) hK7 he rfl hnext

private theorem actual_level1_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p) (hmember : p ∈ level1) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_six_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 6 ∈ level2 :=
    head_eighteen_czero_sixth_certificate.2.1 p hmember _ hmem
  have hbad := head_eighteen_czero_sixth_certificate.2.2.2.2.2.2.2.1 _ hnext
  have hK7 := actual_six_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 6) hK he rfl hbad
  exact actual_level2_impossible (t-1) K e
    (wordPrefix (columnSum e K) 6) hK7 he rfl hnext

private theorem actual_level0_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p) (hmember : p ∈ level0) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_six_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 6 ∈ level1 :=
    head_eighteen_czero_sixth_certificate.1 p hmember _ hmem
  have hbad := head_eighteen_czero_sixth_certificate.2.2.2.2.2.2.1 _ hnext
  have hK7 := actual_six_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 6) hK he rfl hbad
  exact actual_level1_impossible (t-1) K e
    (wordPrefix (columnSum e K) 6) hK7 he rfl hnext

theorem actual_source_nine_head_eighteen_zero_impossible
    (t L p G : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hpbit : p < 2) (hG : G = 1 ∨ G = 2 ∨ G = 9 ∨ G = 10 ∨ G = 11)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [18,2+9*p,12,9,6,G]) :
    False := by
  have hpCases : p = 0 ∨ p = 1 := by omega
  have hmember : [18,2+9*p,12,9,6,G] ∈ level0 := by
    rcases hpCases with rfl | rfl <;>
      rcases hG with rfl | rfl | rfl | rfl | rfl <;> decide
  have hbad := head_eighteen_czero_sixth_certificate.2.2.2.2.2.1 _ hmember
  have hL7 := actual_six_nonreflection_width
    t L d [18,2+9*p,12,9,6,G] hL hd hp hbad
  exact actual_level0_impossible t L d [18,2+9*p,12,9,6,G] hL7 hd hp hmember

#print axioms actual_source_nine_head_eighteen_zero_impossible

end Actual196SourceNineHeadEighteenZeroObstruction
