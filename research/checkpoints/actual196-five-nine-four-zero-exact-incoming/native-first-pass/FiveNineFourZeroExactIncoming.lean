import P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
import P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection

/-! Actual H5940 fifth9/14 incoming trichotomy, joining the verified
complementary modes on the SAME original selected predecessor. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineFourZeroExactIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def IncomingHistory (t L X : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 5=[5,9,4,0,X] ∧
  ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((X=9 ∧ SameNongrowingFour t L K d e ∧
       wordPrefix (columnSum e K) 5=[2,14,11,9,14] ∧
       DecimalDigits.carry (columnSum e K) (K-5)=0) ∨
     (X=14 ∧ SameNongrowingFour t L K d e ∧
       wordPrefix (columnSum e K) 5=[2,14,11,9,16] ∧
       DecimalDigits.carry (columnSum e K) (K-5)=1) ∨
     (X=9 ∧ SameGrowingFour t L K d e ∧
       wordPrefix (columnSum e K) 5=[14,13,9,9,18]))

private theorem extend_four (q : Nat → Nat) (a b c u : Nat)
    (word : wordPrefix q 4=[a,b,c,u]) :
    wordPrefix q 5=[a,b,c,u,q 4] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=u at h3
  change [q 0,q 1,q 2,q 3,q 4]=[a,b,c,u,q 4]
  rw [h0,h1,h2,h3]

theorem actual_five_nine_four_zero_fifth_incoming
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[5,9,4,0,X])
    (choice : X=9 ∨ X=14) : IncomingHistory t L X d := by
  have four := congrArg (List.take 4) word
  change wordPrefix (columnSum d L) 4=[5,9,4,0] at four
  have fifth := congrArg (fun s : List Nat => s.getD 4 0) word
  change columnSum d L 4=X at fifth
  have ht := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,oldCan,next,map⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ oldCan
  change nextWidth q K=L at next
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 4≤K := by omega
  have modes : DecimalDigits.carry q K=0 ∨ DecimalDigits.carry q K=1 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    omega
  refine ⟨word,e,K,oldCan,room,next,map,?_⟩
  rcases modes with zero | one
  · have join : K=L := by simpa [nextWidth,zero] using next
    have same : SameNongrowingFour t L K d e :=
      ⟨can,oldCan,join,room,next,map,zero,four⟩
    have target : columnSum d L 4=9 ∨ columnSum d L 4=14 := by
      rw [fifth]
      exact choice
    obtain ⟨_keep,source,selected⟩ :=
      same_nongrowing_fifth_selected t L K d e same target
    have extended := extend_four q 2 14 11 9 source
    rcases selected with ⟨nine,x,cut⟩ | ⟨fourteen,x,cut⟩
    · exact Or.inl ⟨fifth.symm.trans nine,same,by simpa only [q,x] using extended,cut⟩
    · exact Or.inr (Or.inl
        ⟨fifth.symm.trans fourteen,same,by simpa only [q,x] using extended,cut⟩)
  · have join : K+1=L := by simpa [nextWidth,one] using next
    have same : SameGrowingFour t L K d e :=
      ⟨can,oldCan,room,join,next,map,one,four⟩
    rcases choice with nine | fourteen
    · have target : columnSum d L 4=9 := fifth.trans nine
      have selected := same_growing_fifth_nine_source t L K d e same target
      exact Or.inr (Or.inr ⟨nine,selected⟩)
    · exact False.elim (same_growing_fifth_fourteen_impossible t L K d e same
        (fifth.trans fourteen))

#print axioms actual_five_nine_four_zero_fifth_incoming
end P196.Actual196NongrowthAdjacency.FiveNineFourZeroExactIncoming
