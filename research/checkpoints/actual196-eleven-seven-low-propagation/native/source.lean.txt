import P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion

/-! Source checkpoint. Native compilation/replay/audit status is recorded separately.
Unrestricted-time exclusions with explicit own-width hypotheses.
Existing actual21615, actual51311, and actual148-middle exclusions are reused. -/
namespace P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_five_thirteen_twelve_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,13,12]) : False := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,next,join⟩ := ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  change nextWidth q K=W at next
  have room : 4≤K := by omega
  have image := (image_three q K W d (by omega) join).trans hprefix
  have mem := actual_mem_prefixPredecessors q K 3 ad (by decide) (by omega)
  rw [image] at mem
  have computed : prefixPredecessors [5,13,12]=
      [[2,16,15],[14,8,4],[14,8,13],[14,17,4],[14,17,13]] := by decide
  rw [computed] at mem
  have five (a b c : Nat) (word : wordPrefix q 3=[a,b,c]) (hne : b≠c) : 5≤K := by
    by_cases large : 5≤K
    · exact large
    · exfalso
      have four : K=4 := by omega
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
      have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
      change q 1=b at h1
      change q 2=c at h2
      have sym := ad.2.2.2.1 1 (by omega)
      have eq : q 1=q 2 := by simpa only [four,Nat.reduceSub] using sym
      exact hne (by omega)
  have killGrowing (p z : Nat) (hp : p<2) (hz : z<2)
      (word : wordPrefix q 3=[14,8+9*p,4+9*z]) : False := by
    have hK := five 14 (8+9*p) (4+9*z) word (by omega)
    exact Actual196FourteenSourceNineReturnSlice.actual_fourteen_eight_middle_impossible
      (k-1) K 4 p z e hK (by decide) (by decide) hp hz can word
  rcases List.mem_cons.mp mem with low | mem
  · exact ElevenSevenThreeExclusion.actual196_two_sixteen_fifteen_impossible
      (k-1) K e (five 2 16 15 low (by decide)) can low
  · rcases List.mem_cons.mp mem with first | mem
    · exact killGrowing 0 0 (by decide) (by decide) first
    · rcases List.mem_cons.mp mem with second | mem
      · exact killGrowing 0 1 (by decide) (by decide) second
      · rcases List.mem_cons.mp mem with third | mem
        · exact killGrowing 1 0 (by decide) (by decide) third
        · exact killGrowing 1 1 (by decide) (by decide) (List.mem_singleton.mp mem)

theorem actual196_eleven_seven_four_through_six_impossible
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W) (hvlo : 4≤v) (hvhi : v≤6)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[11,7,v]) : False := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,next,join⟩ := ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  change nextWidth q K=W at next
  have room : 4≤K := by omega
  have image := (image_three q K W d (by omega) join).trans hprefix
  have head := congrArg (fun xs : List Nat => xs.getD 0 0) image
  change nextColumns q K 0=11 at head
  have zero := forward_head_gt_ten_nongrowing q K ad (by omega)
  have same : K=W := by simpa [nextWidth,zero] using next
  have relation := nongrowing_prefix q K 3 [11,7,v] ad (by omega) zero image
  have mem := relation.mem_noOverflowPred
  have computed : noOverflowPred [11,7,v] 0 0=
      if v=4 then [[5,13,11]] else [[5,13,12]] := by
    have casesV : v=4 ∨ v=5 ∨ v=6 := by omega
    rcases casesV with rfl | rfl | rfl <;> decide
  rw [computed] at mem
  by_cases four : v=4
  · rw [if_pos four] at mem
    exact ElevenSevenThreeExclusion.actual196_five_thirteen_eleven_impossible
      (k-1) K e (by omega) can (List.mem_singleton.mp mem)
  · rw [if_neg four] at mem
    exact actual196_five_thirteen_twelve_impossible
      (k-1) K e (by omega) can (List.mem_singleton.mp mem)

end P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation.actual196_five_thirteen_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenLowPropagation.actual196_eleven_seven_four_through_six_impossible
