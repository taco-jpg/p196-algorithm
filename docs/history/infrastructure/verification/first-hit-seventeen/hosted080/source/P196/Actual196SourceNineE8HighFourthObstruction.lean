import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
The exact finite predecessor certificate excludes the entire high-fourth
E8 root at every actual age and every width at least six. Reflection raises
each current width from six to at least seven before the next true previous
canonical row is taken. No extra age premise or accumulated width bound is
assumed. The six-column predecessor/reflection proof adapts the accepted
seven-column proof in 0b6fdf7f and receives no separate helper novelty.
-/
namespace Actual196SourceNineE8HighFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SourceNineE8HighFourthCertificate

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
  · have hLeq : L=6 := by omega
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
    have hi0 : L-1-0=5 := by omega
    have hi1 : L-1-1=4 := by omega
    have hi2 : L-1-2=3 := by omega
    rw [hi0,h0,h5] at hs0
    rw [hi1,h1,h4] at hs1
    rw [hi2,h2,h3] at hs2
    rcases hbad with hbad0 | hbad1 | hbad2
    · exact False.elim (hbad0 hs0)
    · exact False.elim (hbad1 hs1)
    · exact False.elim (hbad2 hs2)


theorem six_ancestor_dead_actual_impossible {p : List Nat} (hdead : SixAncestorDead p) :
    ∀ (t L : Nat) (d : Nat → Nat), 6≤L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) 6=p → False := by
  induction hdead with
  | @step p hbad _hprevious ih =>
    intro t L d hL hd hp
    have hL7 := actual_six_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ :=
      actual_six_predecessor t L d p hL7 hd hp
    exact ih (wordPrefix (columnSum e K) 6) hmem (t-1) K e hK he rfl

theorem actual_eighteen_two_three_high_fourth_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,2,3,17,8,0]) : False := by
  exact six_ancestor_dead_actual_impossible high_fourth_ancestor_certificate t L d hL hd hp

theorem actual_eighteen_two_three_fourth_bit_zero
    (t L a : Nat) (d : Nat → Nat) (hL : 6≤L) (ha : a<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,2,3,8+9*a,8,0]) : a=0 := by
  by_cases hzero : a=0
  · exact hzero
  · have hone : a=1 := by omega
    have hhigh : wordPrefix (columnSum d L) 6=[18,2,3,17,8,0] := by
      simpa only [hone,Nat.mul_one,Nat.reduceAdd] using hp
    exact False.elim (actual_eighteen_two_three_high_fourth_impossible t L d hL hd hhigh)

#print axioms six_ancestor_dead_actual_impossible
#print axioms actual_eighteen_two_three_high_fourth_impossible
#print axioms actual_eighteen_two_three_fourth_bit_zero

end Actual196SourceNineE8HighFourthObstruction
