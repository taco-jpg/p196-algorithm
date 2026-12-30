import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk21

/-!
Bounded exact saved-graph certificate, chunk 22.
Each complete predecessor equality is an original saved row, with all ordered
outputs retained. Known leaves use only the six named public terminal guards.
The conjunction export exposes all local proof terms without adding row-by-row
public endpoints. No accepted proof or earlier chunk is recomputed here.
-/
namespace Actual196SourceNineE8ThirdTwelvePZeroCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelvePZeroFramework

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem node0704 : PZeroAncestorDead [13,6,6,5,8,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,15,5] = [[6,13,2,12,13,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk21_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0705 : PZeroAncestorDead [1,13,5,2,18,8,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0706 : PZeroAncestorDead [3,6,11,5,16,18,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,18,2] = [[1,13,5,2,18,8,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0705

private theorem node0707 : PZeroAncestorDead [6,13,2,12,13,17,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,17,6] = [[3,6,11,5,16,18,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0706

private theorem node0708 : PZeroAncestorDead [13,6,6,5,8,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,15,14] = [[6,13,2,12,13,17,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0707

private theorem node0709 : PZeroAncestorDead [6,13,2,12,18,2,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,2,12] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0710 : PZeroAncestorDead [13,6,6,5,17,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,6,5] = [[6,13,2,12,18,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0709

private theorem node0711 : PZeroAncestorDead [6,13,2,12,18,2,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,2,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0712 : PZeroAncestorDead [13,6,6,5,17,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,6,14] = [[6,13,2,12,18,2,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0711

private theorem node0713 : PZeroAncestorDead [6,13,2,12,18,7,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,7,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0714 : PZeroAncestorDead [13,6,6,5,17,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,15,5] = [[6,13,2,12,18,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0713

private theorem node0715 : PZeroAncestorDead [6,13,2,12,18,7,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,18,7,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0716 : PZeroAncestorDead [13,6,6,5,17,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,17,15,14] = [[6,13,2,12,18,7,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0715

private theorem node0717 : PZeroAncestorDead [1,13,5,4,0,18,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0718 : PZeroAncestorDead [3,6,11,8,1,16,10] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,16,10] = [[1,13,5,4,0,18,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0717

private theorem node0719 : PZeroAncestorDead [6,13,2,17,3,13,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,13,2] = [[3,6,11,8,1,16,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0718

private theorem node0720 : PZeroAncestorDead [13,6,6,14,8,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,6,5] = [[6,13,2,17,3,13,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0719

private theorem node0721 : PZeroAncestorDead [1,13,5,4,0,18,5] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0722 : PZeroAncestorDead [3,6,11,8,1,16,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,16,12] = [[1,13,5,4,0,18,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0721

private theorem node0723 : PZeroAncestorDead [6,13,2,17,3,13,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,13,6] = [[3,6,11,8,1,16,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0722

private theorem node0724 : PZeroAncestorDead [13,6,6,14,8,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,6,14] = [[6,13,2,17,3,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0723

private theorem node0725 : PZeroAncestorDead [3,6,11,8,1,18,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,18,15] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0726 : PZeroAncestorDead [6,13,2,17,3,17,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,17,12] = [[3,6,11,8,1,18,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0725

private theorem node0727 : PZeroAncestorDead [13,6,6,14,8,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,15,5] = [[6,13,2,17,3,17,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0726

private theorem node0728 : PZeroAncestorDead [3,6,11,8,1,18,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,1,18,17] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0729 : PZeroAncestorDead [6,13,2,17,3,17,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,3,17,16] = [[3,6,11,8,1,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0728

private theorem node0730 : PZeroAncestorDead [13,6,6,14,8,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,8,15,14] = [[6,13,2,17,3,17,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0729

private theorem node0731 : PZeroAncestorDead [1,13,5,4,2,0,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0732 : PZeroAncestorDead [3,6,11,8,4,1,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,8,4,1,11] = [[1,13,5,4,2,0,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0731

private theorem node0733 : PZeroAncestorDead [6,13,2,17,8,3,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,17,8,3,2] = [[3,6,11,8,4,1,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0732

private theorem node0734 : PZeroAncestorDead [13,6,6,14,17,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,14,17,6,5] = [[6,13,2,17,8,3,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0733

private theorem node0735 : PZeroAncestorDead [1,13,5,4,2,0,16] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

theorem pzero_chunk22_certificate :
    PZeroAncestorDead [13,6,6,5,8,15,5] ∧
    PZeroAncestorDead [1,13,5,2,18,8,11] ∧
    PZeroAncestorDead [3,6,11,5,16,18,2] ∧
    PZeroAncestorDead [6,13,2,12,13,17,6] ∧
    PZeroAncestorDead [13,6,6,5,8,15,14] ∧
    PZeroAncestorDead [6,13,2,12,18,2,12] ∧
    PZeroAncestorDead [13,6,6,5,17,6,5] ∧
    PZeroAncestorDead [6,13,2,12,18,2,17] ∧
    PZeroAncestorDead [13,6,6,5,17,6,14] ∧
    PZeroAncestorDead [6,13,2,12,18,7,2] ∧
    PZeroAncestorDead [13,6,6,5,17,15,5] ∧
    PZeroAncestorDead [6,13,2,12,18,7,7] ∧
    PZeroAncestorDead [13,6,6,5,17,15,14] ∧
    PZeroAncestorDead [1,13,5,4,0,18,4] ∧
    PZeroAncestorDead [3,6,11,8,1,16,10] ∧
    PZeroAncestorDead [6,13,2,17,3,13,2] ∧
    PZeroAncestorDead [13,6,6,14,8,6,5] ∧
    PZeroAncestorDead [1,13,5,4,0,18,5] ∧
    PZeroAncestorDead [3,6,11,8,1,16,12] ∧
    PZeroAncestorDead [6,13,2,17,3,13,6] ∧
    PZeroAncestorDead [13,6,6,14,8,6,14] ∧
    PZeroAncestorDead [3,6,11,8,1,18,15] ∧
    PZeroAncestorDead [6,13,2,17,3,17,12] ∧
    PZeroAncestorDead [13,6,6,14,8,15,5] ∧
    PZeroAncestorDead [3,6,11,8,1,18,17] ∧
    PZeroAncestorDead [6,13,2,17,3,17,16] ∧
    PZeroAncestorDead [13,6,6,14,8,15,14] ∧
    PZeroAncestorDead [1,13,5,4,2,0,15] ∧
    PZeroAncestorDead [3,6,11,8,4,1,11] ∧
    PZeroAncestorDead [6,13,2,17,8,3,2] ∧
    PZeroAncestorDead [13,6,6,14,17,6,5] ∧
    PZeroAncestorDead [1,13,5,4,2,0,16] := by
  exact ⟨node0704,node0705,node0706,node0707,node0708,node0709,node0710,node0711,node0712,node0713,node0714,node0715,node0716,node0717,node0718,node0719,node0720,node0721,node0722,node0723,node0724,node0725,node0726,node0727,node0728,node0729,node0730,node0731,node0732,node0733,node0734,node0735⟩

#print axioms pzero_chunk22_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
