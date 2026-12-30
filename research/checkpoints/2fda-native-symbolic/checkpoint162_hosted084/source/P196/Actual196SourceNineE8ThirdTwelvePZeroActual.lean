import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelveRestriction
import P196.Actual196OneGrowthFirstHitSeventeenLowFixedObstructions
import P196.Actual196ThirteenFifteenThirteenObstruction
import P196.Actual196ThreeTwoObstruction

/-!
The exact terminal alternatives use existing public actual196 obstructions.
All explicit time guards follow from the retained width at that SAME row.
The two private width/predecessor helpers are exact attributed copies from
accepted6a3ccbe2f81cac61040c03c6022c23fad0b6043a, with zero helper novelty.
The inductive interpretation keeps both full predecessor modes and the
actual canonical witness; no new original entrance or age is assumed.
-/
namespace Actual196SourceNineE8ThirdTwelvePZeroActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelvePZeroFramework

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

private theorem known_three_prefix_actual_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=p)
    (hknown : KnownThreePrefix p) : False := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d L 0=p.getD 0 0 at h0
  change columnSum d L 1=p.getD 1 0 at h1
  change columnSum d L 2=p.getD 2 0 at h2
  have hp3 : wordPrefix (columnSum d L) 3 =
      [p.getD 0 0,p.getD 1 0,p.getD 2 0] := by
    change [columnSum d L 0,columnSum d L 1,columnSum d L 2] =
      [p.getD 0 0,p.getD 1 0,p.getD 2 0]
    rw [h0,h1,h2]
  have ht3 := Actual196FourteenSourceNineReturnSlice.actual_width_five_three
    t L d (by omega) hd
  unfold KnownThreePrefix at hknown
  rcases hknown with h12 | h38 | h32 | h1t | h1large | h3large
  · rcases h12 with ⟨ha,hb,hv⟩
    have hs : wordPrefix (columnSum d L) 3=[1,2,p.getD 2 0] := by
      simpa only [ha,hb] using hp3
    exact Actual196OneGrowthFirstHitSeventeenLowFixedObstructions.actual_one_two_large_impossible
      t L (p.getD 2 0) d (by omega) hv hd hs
  · rcases h38 with ⟨ha,hb,hv⟩
    have hs : wordPrefix (columnSum d L) 3=[3,8,p.getD 2 0] := by
      simpa only [ha,hb] using hp3
    exact Actual196ThirteenFifteenThirteenObstruction.actual_three_eight_large_impossible
      t L (p.getD 2 0) d (by omega) hv hd hs
  · rcases h32 with ⟨ha,hb⟩
    have hs : wordPrefix (columnSum d L) 3=[3,2,p.getD 2 0] := by
      simpa only [ha,hb] using hp3
    exact Actual196TwoFourteenOuterOneZero.actual_three_two_width_five_impossible
      t L (p.getD 2 0) d (by omega) hd hs
  · rcases h1t with ⟨ha,hb,hv⟩
    have hs : wordPrefix (columnSum d L) 3=[1,10,p.getD 2 0] := by
      simpa only [ha,hb] using hp3
    exact Actual196FourteenSourceEighteenZeroRestriction.actual_one_ten_small_impossible
      t L (p.getD 2 0) d (by omega) hv hd hs
  · rcases h1large with ⟨ha,hb⟩
    exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
      t L d (by omega) (by omega) hd (h0.trans ha) (by rw [h1]; exact hb)
  · rcases h3large with ⟨ha,hb⟩
    exact Actual196FourteenSourceNineReturnSlice.actual_three_large_impossible
      t L d (by omega) (by omega) hd (h0.trans ha) (by rw [h1]; exact hb)

theorem pzero_ancestor_dead_actual_impossible {p : List Nat}
    (hdead : PZeroAncestorDead p) :
    ∀ (t L : Nat) (d : Nat → Nat), 7≤L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) 7=p → False := by
  induction hdead with
  | @known p hknown =>
    intro t L d hL hd hp
    exact known_three_prefix_actual_impossible t L d p hL hd hp hknown
  | @step p hbad _hprevious ih =>
    intro t L d hL hd hp
    have hL8 := actual_seven_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,_hw,_hmap,hmem⟩ :=
      actual_seven_predecessor t L d p hL8 hd hp
    exact ih (wordPrefix (columnSum e K) 7) hmem (t-1) K e hK he rfl

#print axioms pzero_ancestor_dead_actual_impossible

end Actual196SourceNineE8ThirdTwelvePZeroActual
