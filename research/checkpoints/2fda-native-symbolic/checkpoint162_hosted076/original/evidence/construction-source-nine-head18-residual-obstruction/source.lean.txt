import P196.Actual196SourceNineHeadEighteenResidualCertificate
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Three actual head18 exclusions needed by the retained c=1 source-nine
history. Every local predecessor is the SAME canonical witness supplied by
previous_columns. Complete seven-column reflection excludes width seven
before each step; no original age or additional width premise is added.
The predecessor/level framework is adapted explicitly from source76323526
at length six. No earlier certificate or actual proof is repeated.
This new seven-column certificate and its consumers are native-pending.
-/
namespace Actual196SourceNineHeadEighteenResidualObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SourceNineHeadEighteenResidualCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_seven_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      wordPrefix (columnSum e K) 7 ∈ prefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 7 ≤ K := by omega
  have hcols : wordPrefix (nextColumns q K) 7 = wordPrefix (columnSum d L) 7 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 7 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hw,hmap,hmem⟩

private theorem actual_seven_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p)
    (hbad : BreaksSevenReflection p) : 8 ≤ L := by
  by_cases hlarge : 8 ≤ L
  · exact hlarge
  · have hLeq : L = 7 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
    have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
    have h6 := congrArg (fun s : List Nat => s.getD 6 0) hp
    change columnSum d L 0 = p.getD 0 0 at h0
    change columnSum d L 1 = p.getD 1 0 at h1
    change columnSum d L 2 = p.getD 2 0 at h2
    change columnSum d L 4 = p.getD 4 0 at h4
    change columnSum d L 5 = p.getD 5 0 at h5
    change columnSum d L 6 = p.getD 6 0 at h6
    have hi0 : L-1-0 = 6 := by omega
    have hi1 : L-1-1 = 5 := by omega
    have hi2 : L-1-2 = 4 := by omega
    rw [hi0,h0,h6] at hs0
    rw [hi1,h1,h5] at hs1
    rw [hi2,h2,h4] at hs2
    rcases hbad with hbad0 | hbad1 | hbad2
    · exact False.elim (hbad0 hs0)
    · exact False.elim (hbad1 hs1)
    · exact False.elim (hbad2 hs2)

private theorem actual_level4_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) (hmember : p ∈ level4) :
    False := by
  obtain ⟨_e,_K,_he,_hK,_hw,_hmap,hmem⟩ := actual_seven_predecessor t L d p hL hd hp
  have hempty := head_eighteen_residual_seventh_certificate.2.2.2.2.1 p hmember
  rw [hempty] at hmem
  simp only [List.not_mem_nil] at hmem

private theorem actual_level3_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) (hmember : p ∈ level3) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_seven_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 7 ∈ level4 :=
    head_eighteen_residual_seventh_certificate.2.2.2.1 p hmember _ hmem
  have hbad := head_eighteen_residual_seventh_certificate.2.2.2.2.2.2.2.2.2 _ hnext
  have hK8 := actual_seven_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 7) hK he rfl hbad
  exact actual_level4_impossible (t-1) K e
    (wordPrefix (columnSum e K) 7) hK8 he rfl hnext

private theorem actual_level2_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) (hmember : p ∈ level2) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_seven_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 7 ∈ level3 :=
    head_eighteen_residual_seventh_certificate.2.2.1 p hmember _ hmem
  have hbad := head_eighteen_residual_seventh_certificate.2.2.2.2.2.2.2.2.1 _ hnext
  have hK8 := actual_seven_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 7) hK he rfl hbad
  exact actual_level3_impossible (t-1) K e
    (wordPrefix (columnSum e K) 7) hK8 he rfl hnext

private theorem actual_level1_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) (hmember : p ∈ level1) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_seven_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 7 ∈ level2 :=
    head_eighteen_residual_seventh_certificate.2.1 p hmember _ hmem
  have hbad := head_eighteen_residual_seventh_certificate.2.2.2.2.2.2.2.1 _ hnext
  have hK8 := actual_seven_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 7) hK he rfl hbad
  exact actual_level2_impossible (t-1) K e
    (wordPrefix (columnSum e K) 7) hK8 he rfl hnext

private theorem actual_level0_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p) (hmember : p ∈ level0) :
    False := by
  obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ := actual_seven_predecessor t L d p hL hd hp
  have hnext : wordPrefix (columnSum e K) 7 ∈ level1 :=
    head_eighteen_residual_seventh_certificate.1 p hmember _ hmem
  have hbad := head_eighteen_residual_seventh_certificate.2.2.2.2.2.2.1 _ hnext
  have hK8 := actual_seven_nonreflection_width
    (t-1) K e (wordPrefix (columnSum e K) 7) hK he rfl hbad
  exact actual_level1_impossible (t-1) K e
    (wordPrefix (columnSum e K) 7) hK8 he rfl hnext

theorem actual_eighteen_eleven_three_eight_tail_impossible
    (t L s u v w : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hs : s < 2) (hu : u < 2) (hv : v < 2) (hw : w < 2)
    (hvu : v ≤ u) (hvw : v ≤ w)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 =
      [18,11,3,8+9*s,8+9*u,9*v,9+9*w]) : False := by
  have hsCases : s = 0 ∨ s = 1 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  have hwCases : w = 0 ∨ w = 1 := by omega
  have hmember : [18,11,3,8+9*s,8+9*u,9*v,9+9*w] ∈ level0 := by
    by_cases hv0 : v = 0
    · subst v
      rcases hsCases with rfl | rfl <;>
        rcases huCases with rfl | rfl <;>
        rcases hwCases with rfl | rfl <;> decide +kernel
    · have hv1 : v = 1 := by omega
      have hu1 : u = 1 := by omega
      have hw1 : w = 1 := by omega
      subst v
      subst u
      subst w
      rcases hsCases with rfl | rfl <;> decide +kernel
  have hbad := head_eighteen_residual_seventh_certificate.2.2.2.2.2.1 _ hmember
  have hL8 := actual_seven_nonreflection_width t L d
    [18,11,3,8+9*s,8+9*u,9*v,9+9*w] hL hd hp hbad
  exact actual_level0_impossible t L d
    [18,11,3,8+9*s,8+9*u,9*v,9+9*w] hL8 hd hp hmember

theorem actual_eighteen_eleven_twelve_six_tail_impossible
    (t L g : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hg : g = 3 ∨ g = 4 ∨ g = 12 ∨ g = 13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = [18,11,12,17,9,6,g]) :
    False := by
  have hmember : [18,11,12,17,9,6,g] ∈ level0 := by
    rcases hg with rfl | rfl | rfl | rfl <;> decide +kernel
  have hbad := head_eighteen_residual_seventh_certificate.2.2.2.2.2.1 _ hmember
  have hL8 := actual_seven_nonreflection_width
    t L d [18,11,12,17,9,6,g] hL hd hp hbad
  exact actual_level0_impossible t L d [18,11,12,17,9,6,g] hL8 hd hp hmember

theorem actual_eighteen_eleven_three_eight_last_impossible
    (t L g : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hg : g = 1 ∨ g = 10)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = [18,11,3,17,9,8,g]) :
    False := by
  have hmember : [18,11,3,17,9,8,g] ∈ level0 := by
    rcases hg with rfl | rfl <;> decide +kernel
  have hbad := head_eighteen_residual_seventh_certificate.2.2.2.2.2.1 _ hmember
  have hL8 := actual_seven_nonreflection_width
    t L d [18,11,3,17,9,8,g] hL hd hp hbad
  exact actual_level0_impossible t L d [18,11,3,17,9,8,g] hL8 hd hp hmember

#print axioms actual_eighteen_eleven_three_eight_tail_impossible
#print axioms actual_eighteen_eleven_twelve_six_tail_impossible
#print axioms actual_eighteen_eleven_three_eight_last_impossible

end Actual196SourceNineHeadEighteenResidualObstruction
