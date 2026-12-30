import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk00
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk01
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk14
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk16
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk17
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk18
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk19
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk20

/-!
Bounded exact saved-graph certificate, chunk 21.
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

private theorem node0672 : PZeroAncestorDead [13,15,15,14,6,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,6,12,8] = [[6,17,17,6,13,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0673 : PZeroAncestorDead [3,8,18,12,16,2,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0674 : PZeroAncestorDead [6,17,17,6,13,5,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,13,5,18] = [[3,8,18,12,16,2,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0673

private theorem node0675 : PZeroAncestorDead [13,15,15,14,6,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,6,12,17] = [[6,17,17,6,13,5,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0674

private theorem node0676 : PZeroAncestorDead [3,8,18,12,18,5,1] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0677 : PZeroAncestorDead [6,17,17,6,17,11,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,17,11,3] = [[3,8,18,12,18,5,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0676

private theorem node0678 : PZeroAncestorDead [13,15,15,14,15,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,15,3,8] = [[6,17,17,6,17,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0677

private theorem node0679 : PZeroAncestorDead [3,8,18,12,18,5,4] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0680 : PZeroAncestorDead [6,17,17,6,17,11,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,17,11,8] = [[3,8,18,12,18,5,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0679

private theorem node0681 : PZeroAncestorDead [13,15,15,14,15,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,15,3,17] = [[6,17,17,6,17,11,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0680

private theorem node0682 : PZeroAncestorDead [3,8,18,12,18,7,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0683 : PZeroAncestorDead [6,17,17,6,17,15,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,17,15,13] = [[3,8,18,12,18,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0682

private theorem node0684 : PZeroAncestorDead [13,15,15,14,15,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,15,12,8] = [[6,17,17,6,17,15,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0683

private theorem node0685 : PZeroAncestorDead [3,8,18,12,18,7,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0686 : PZeroAncestorDead [6,17,17,6,17,15,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,17,15,18] = [[3,8,18,12,18,7,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0685

private theorem node0687 : PZeroAncestorDead [13,15,15,14,15,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,15,12,17] = [[6,17,17,6,17,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0686

private theorem node0688 : PZeroAncestorDead [4,10,12,11,11,9,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,11,11,9,11] = [[2,5,6,5,15,14,5],[13,6,6,5,6,3,8],[13,6,6,5,6,3,17],[13,6,6,5,6,12,8],[13,6,6,5,6,12,17],[13,6,6,5,15,3,8],[13,6,6,5,15,3,17],[13,6,6,5,15,12,8],[13,6,6,5,15,12,17],[13,6,6,14,6,3,8],[13,6,6,14,6,3,17],[13,6,6,14,6,12,8],[13,6,6,14,6,12,17],[13,6,6,14,15,3,8],[13,6,6,14,15,3,17],[13,6,6,14,15,12,8],[13,6,6,14,15,12,17],[13,6,15,5,6,3,8],[13,6,15,5,6,3,17],[13,6,15,5,6,12,8],[13,6,15,5,6,12,17],[13,6,15,5,15,3,8],[13,6,15,5,15,3,17],[13,6,15,5,15,12,8],[13,6,15,5,15,12,17],[13,6,15,14,6,3,8],[13,6,15,14,6,3,17],[13,6,15,14,6,12,8],[13,6,15,14,6,12,17],[13,6,15,14,15,3,8],[13,6,15,14,15,3,17],[13,6,15,14,15,12,8],[13,6,15,14,15,12,17],[13,15,6,5,6,3,8],[13,15,6,5,6,3,17],[13,15,6,5,6,12,8],[13,15,6,5,6,12,17],[13,15,6,5,15,3,8],[13,15,6,5,15,3,17],[13,15,6,5,15,12,8],[13,15,6,5,15,12,17],[13,15,6,14,6,3,8],[13,15,6,14,6,3,17],[13,15,6,14,6,12,8],[13,15,6,14,6,12,17],[13,15,6,14,15,3,8],[13,15,6,14,15,3,17],[13,15,6,14,15,12,8],[13,15,6,14,15,12,17],[13,15,15,5,6,3,8],[13,15,15,5,6,3,17],[13,15,15,5,6,12,8],[13,15,15,5,6,12,17],[13,15,15,5,15,3,8],[13,15,15,5,15,3,17],[13,15,15,5,15,12,8],[13,15,15,5,15,12,17],[13,15,15,14,6,3,8],[13,15,15,14,6,3,17],[13,15,15,14,6,12,8],[13,15,15,14,6,12,17],[13,15,15,14,15,3,8],[13,15,15,14,15,3,17],[13,15,15,14,15,12,8],[13,15,15,14,15,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk00_certificate.2.1
    · exact pzero_chunk00_certificate.2.2.2.2.2.1
    · exact pzero_chunk00_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk00_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk00_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk00_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk00_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk00_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk00_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.1
    · exact pzero_chunk01_certificate.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk01_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk14_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk16_certificate.2.2.2.2.1
    · exact pzero_chunk16_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk16_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk16_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk16_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk17_certificate.2.2.1
    · exact pzero_chunk17_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk17_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk17_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk17_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk17_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk17_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk17_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk18_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk19_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk20_certificate.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk20_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node0672
    · exact node0675
    · exact node0678
    · exact node0681
    · exact node0684
    · exact node0687

private theorem node0689 : PZeroAncestorDead [9,1,6,4,4,0,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,4,4,0,4] = [[4,10,12,11,11,9,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0688

private theorem node0690 : PZeroAncestorDead [18,2,12,8,8,0,9] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [18,2,12,8,8,0,9] = [[9,1,6,4,4,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0689

private theorem node0691 : PZeroAncestorDead [1,2,13,2,8,8,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0692 : PZeroAncestorDead [2,5,6,5,16,16,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,5,6,5,16,16,15] = [[1,2,13,2,8,8,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0691

private theorem node0693 : PZeroAncestorDead [1,13,5,2,18,7,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0694 : PZeroAncestorDead [3,6,11,5,16,15,15] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,15,15] = [[1,13,5,2,18,7,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0693

private theorem node0695 : PZeroAncestorDead [6,13,2,12,13,12,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,12,12] = [[3,6,11,5,16,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0694

private theorem node0696 : PZeroAncestorDead [13,6,6,5,8,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,6,5] = [[6,13,2,12,13,12,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0695

private theorem node0697 : PZeroAncestorDead [1,13,5,2,18,7,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0698 : PZeroAncestorDead [3,6,11,5,16,15,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,15,17] = [[1,13,5,2,18,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0697

private theorem node0699 : PZeroAncestorDead [6,13,2,12,13,12,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,12,16] = [[3,6,11,5,16,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0698

private theorem node0700 : PZeroAncestorDead [13,6,6,5,8,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,6,14] = [[6,13,2,12,13,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0699

private theorem node0701 : PZeroAncestorDead [1,13,5,2,18,8,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0702 : PZeroAncestorDead [3,6,11,5,16,18,0] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,18,0] = [[1,13,5,2,18,8,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0701

private theorem node0703 : PZeroAncestorDead [6,13,2,12,13,17,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,17,2] = [[3,6,11,5,16,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0702

theorem pzero_chunk21_certificate :
    PZeroAncestorDead [13,15,15,14,6,12,8] ∧
    PZeroAncestorDead [3,8,18,12,16,2,9] ∧
    PZeroAncestorDead [6,17,17,6,13,5,18] ∧
    PZeroAncestorDead [13,15,15,14,6,12,17] ∧
    PZeroAncestorDead [3,8,18,12,18,5,1] ∧
    PZeroAncestorDead [6,17,17,6,17,11,3] ∧
    PZeroAncestorDead [13,15,15,14,15,3,8] ∧
    PZeroAncestorDead [3,8,18,12,18,5,4] ∧
    PZeroAncestorDead [6,17,17,6,17,11,8] ∧
    PZeroAncestorDead [13,15,15,14,15,3,17] ∧
    PZeroAncestorDead [3,8,18,12,18,7,6] ∧
    PZeroAncestorDead [6,17,17,6,17,15,13] ∧
    PZeroAncestorDead [13,15,15,14,15,12,8] ∧
    PZeroAncestorDead [3,8,18,12,18,7,9] ∧
    PZeroAncestorDead [6,17,17,6,17,15,18] ∧
    PZeroAncestorDead [13,15,15,14,15,12,17] ∧
    PZeroAncestorDead [4,10,12,11,11,9,11] ∧
    PZeroAncestorDead [9,1,6,4,4,0,4] ∧
    PZeroAncestorDead [18,2,12,8,8,0,9] ∧
    PZeroAncestorDead [1,2,13,2,8,8,7] ∧
    PZeroAncestorDead [2,5,6,5,16,16,15] ∧
    PZeroAncestorDead [1,13,5,2,18,7,7] ∧
    PZeroAncestorDead [3,6,11,5,16,15,15] ∧
    PZeroAncestorDead [6,13,2,12,13,12,12] ∧
    PZeroAncestorDead [13,6,6,5,8,6,5] ∧
    PZeroAncestorDead [1,13,5,2,18,7,8] ∧
    PZeroAncestorDead [3,6,11,5,16,15,17] ∧
    PZeroAncestorDead [6,13,2,12,13,12,16] ∧
    PZeroAncestorDead [13,6,6,5,8,6,14] ∧
    PZeroAncestorDead [1,13,5,2,18,8,10] ∧
    PZeroAncestorDead [3,6,11,5,16,18,0] ∧
    PZeroAncestorDead [6,13,2,12,13,17,2] := by
  exact ⟨node0672,node0673,node0674,node0675,node0676,node0677,node0678,node0679,node0680,node0681,node0682,node0683,node0684,node0685,node0686,node0687,node0688,node0689,node0690,node0691,node0692,node0693,node0694,node0695,node0696,node0697,node0698,node0699,node0700,node0701,node0702,node0703⟩

#print axioms pzero_chunk21_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
