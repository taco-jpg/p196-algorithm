import P196.Actual196SourceNineE8ThirdTwelveCertificate
import P196.Actual196SourceNineE8TwoThreeFifthObstruction

/-!
The complete correlated third-twelve seven-column family is restricted on
the SAME actual canonical row. Eleven closed roots are removed; nine remain.
Both predecessor modes, source-nine exceptions, and all original bit guards
remain in the exact executable relation. Width-seven reflection supplies
the local width-eight step; no additional age premise is assumed.
The two private actual-width/predecessor helpers below are exact attributed
copies from accepted0b6fdf7f, with zero helper novelty. Their private visibility
prevents direct invocation. Accepted providers remain import-only, and no
previous finite row decision is reevaluated.
-/
namespace Actual196SourceNineE8ThirdTwelveRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelveCertificate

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

theorem seven_ancestor_dead_actual_impossible {p : List Nat} (hdead : SevenAncestorDead p) :
    ∀ (t L : Nat) (d : Nat → Nat), 7≤L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) 7=p → False := by
  induction hdead with
  | @step p hbad _hprevious ih =>
    intro t L d hL hd hp
    have hL8 := actual_seven_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ :=
      actual_seven_predecessor t L d p hL8 hd hp
    exact ih (wordPrefix (columnSum e K) 7) hmem (t-1) K e hK he rfl

theorem actual_eighteen_third_twelve_seven_restriction
    (t L p a b v w : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hp : p<2) (ha : a<2) (hb : b<2) (hv : v<2) (hw : w<2)
    (hvb : v≤b) (hvw : v≤w)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 7 =
      [18,2+9*p,12,8+9*a,8+9*b,9*v,9+9*w]) :
    v=0 ∧ a≤p ∧ p≤a+b ∧ w≤p+b := by
  have hpCases : p=0 ∨ p=1 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  have hwCases : w=0 ∨ w=1 := by omega
  rcases hpCases with rfl | rfl <;>
    rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · have hdead := third_twelve_bad_seven_certificate [18,2,12,8,8,0,18] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,2,12,8,8,0,18] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact False.elim (by omega)
  · have hdead := third_twelve_bad_seven_certificate [18,2,12,8,17,9,18] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,2,12,8,17,9,18] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · have hdead := third_twelve_bad_seven_certificate [18,2,12,17,8,0,9] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,2,12,17,8,0,9] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · have hdead := third_twelve_bad_seven_certificate [18,2,12,17,8,0,18] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,2,12,17,8,0,18] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · have hdead := third_twelve_bad_seven_certificate [18,2,12,17,17,0,9] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,2,12,17,17,0,9] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · have hdead := third_twelve_bad_seven_certificate [18,2,12,17,17,0,18] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,2,12,17,17,0,18] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · exact False.elim (by omega)
  · have hdead := third_twelve_bad_seven_certificate [18,2,12,17,17,9,18] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,2,12,17,17,9,18] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · have hdead := third_twelve_bad_seven_certificate [18,11,12,8,8,0,9] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,11,12,8,8,0,9] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · have hdead := third_twelve_bad_seven_certificate [18,11,12,8,8,0,18] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,11,12,8,8,0,18] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact False.elim (by omega)
  · have hdead := third_twelve_bad_seven_certificate [18,11,12,8,17,9,18] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,11,12,8,17,9,18] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact False.elim (by omega)
  · exact False.elim (by omega)
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact ⟨rfl,by decide,by decide,by decide⟩
  · exact False.elim (by omega)
  · have hdead := third_twelve_bad_seven_certificate [18,11,12,17,17,9,18] (by decide +kernel)
    have hpLiteral : wordPrefix (columnSum d L) 7 = [18,11,12,17,17,9,18] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hprefix
    exact False.elim (seven_ancestor_dead_actual_impossible hdead t L d hL hd hpLiteral)

#print axioms seven_ancestor_dead_actual_impossible
#print axioms actual_eighteen_third_twelve_seven_restriction

end Actual196SourceNineE8ThirdTwelveRestriction
