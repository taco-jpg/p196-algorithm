import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk21
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk22
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk23
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk29
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk32
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk33
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk34
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk35
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk36

/-!
Bounded exact saved-graph certificate, chunk 37.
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

private theorem node1184 : PZeroAncestorDead [6,17,17,6,14,2,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,2,17] = [[3,8,18,12,16,10,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node1185 : PZeroAncestorDead [13,15,15,14,8,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,6,14] = [[6,17,17,6,14,2,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1184

private theorem node1186 : PZeroAncestorDead [3,8,18,12,16,13,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1187 : PZeroAncestorDead [6,17,17,6,14,7,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,7,2] = [[3,8,18,12,16,13,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1186

private theorem node1188 : PZeroAncestorDead [13,15,15,14,8,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,15,5] = [[6,17,17,6,14,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1187

private theorem node1189 : PZeroAncestorDead [3,8,18,12,16,13,3] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1190 : PZeroAncestorDead [6,17,17,6,14,7,7] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,14,7,7] = [[3,8,18,12,16,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1189

private theorem node1191 : PZeroAncestorDead [13,15,15,14,8,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,8,15,14] = [[6,17,17,6,14,7,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1190

private theorem node1192 : PZeroAncestorDead [3,8,18,12,18,15,15] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1193 : PZeroAncestorDead [6,17,17,6,18,12,12] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,12,12] = [[3,8,18,12,18,15,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1192

private theorem node1194 : PZeroAncestorDead [13,15,15,14,17,6,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,6,5] = [[6,17,17,6,18,12,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1193

private theorem node1195 : PZeroAncestorDead [3,8,18,12,18,15,17] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1196 : PZeroAncestorDead [6,17,17,6,18,12,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,12,16] = [[3,8,18,12,18,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1195

private theorem node1197 : PZeroAncestorDead [13,15,15,14,17,6,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,6,14] = [[6,17,17,6,18,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1196

private theorem node1198 : PZeroAncestorDead [3,8,18,12,18,18,0] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1199 : PZeroAncestorDead [6,17,17,6,18,17,2] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,17,2] = [[3,8,18,12,18,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1198

private theorem node1200 : PZeroAncestorDead [13,15,15,14,17,15,5] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,15,5] = [[6,17,17,6,18,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1199

private theorem node1201 : PZeroAncestorDead [3,8,18,12,18,18,2] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1202 : PZeroAncestorDead [6,17,17,6,18,17,6] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,17,6,18,17,6] = [[3,8,18,12,18,18,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1201

private theorem node1203 : PZeroAncestorDead [13,15,15,14,17,15,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,15,14,17,15,14] = [[6,17,17,6,18,17,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1202

private theorem node1204 : PZeroAncestorDead [4,10,12,11,13,14,11] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,10,12,11,13,14,11] = [[2,5,6,5,16,16,15],[13,6,6,5,8,6,5],[13,6,6,5,8,6,14],[13,6,6,5,8,15,5],[13,6,6,5,8,15,14],[13,6,6,5,17,6,5],[13,6,6,5,17,6,14],[13,6,6,5,17,15,5],[13,6,6,5,17,15,14],[13,6,6,14,8,6,5],[13,6,6,14,8,6,14],[13,6,6,14,8,15,5],[13,6,6,14,8,15,14],[13,6,6,14,17,6,5],[13,6,6,14,17,6,14],[13,6,6,14,17,15,5],[13,6,6,14,17,15,14],[13,6,15,5,8,6,5],[13,6,15,5,8,6,14],[13,6,15,5,8,15,5],[13,6,15,5,8,15,14],[13,6,15,5,17,6,5],[13,6,15,5,17,6,14],[13,6,15,5,17,15,5],[13,6,15,5,17,15,14],[13,6,15,14,8,6,5],[13,6,15,14,8,6,14],[13,6,15,14,8,15,5],[13,6,15,14,8,15,14],[13,6,15,14,17,6,5],[13,6,15,14,17,6,14],[13,6,15,14,17,15,5],[13,6,15,14,17,15,14],[13,15,6,5,8,6,5],[13,15,6,5,8,6,14],[13,15,6,5,8,15,5],[13,15,6,5,8,15,14],[13,15,6,5,17,6,5],[13,15,6,5,17,6,14],[13,15,6,5,17,15,5],[13,15,6,5,17,15,14],[13,15,6,14,8,6,5],[13,15,6,14,8,6,14],[13,15,6,14,8,15,5],[13,15,6,14,8,15,14],[13,15,6,14,17,6,5],[13,15,6,14,17,6,14],[13,15,6,14,17,15,5],[13,15,6,14,17,15,14],[13,15,15,5,8,6,5],[13,15,15,5,8,6,14],[13,15,15,5,8,15,5],[13,15,15,5,8,15,14],[13,15,15,5,17,6,5],[13,15,15,5,17,6,14],[13,15,15,5,17,15,5],[13,15,15,5,17,15,14],[13,15,15,14,8,6,5],[13,15,15,14,8,6,14],[13,15,15,14,8,15,5],[13,15,15,14,8,15,14],[13,15,15,14,17,6,5],[13,15,15,14,17,6,14],[13,15,15,14,17,15,5],[13,15,15,14,17,15,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pzero_chunk21_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk21_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk21_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.1
    · exact pzero_chunk22_certificate.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk22_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk23_certificate.2.2.1
    · exact pzero_chunk29_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk32_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk32_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk32_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk33_certificate.2.2.2.1
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk33_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk34_certificate.2.2.2.1
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.1
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk34_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.1
    · exact pzero_chunk35_certificate.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk35_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact pzero_chunk36_certificate.2.1
    · exact pzero_chunk36_certificate.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact pzero_chunk36_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact node1185
    · exact node1188
    · exact node1191
    · exact node1194
    · exact node1197
    · exact node1200
    · exact node1203

private theorem node1205 : PZeroAncestorDead [9,1,6,4,8,10,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,1,6,4,8,10,4] = [[4,10,12,11,13,14,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1204

private theorem node1206 : PZeroAncestorDead [1,2,13,2,8,8,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1207 : PZeroAncestorDead [2,5,6,5,16,16,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,5,6,5,16,16,16] = [[1,2,13,2,8,8,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1206

private theorem node1208 : PZeroAncestorDead [3,6,11,5,16,15,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,15,16] = [[1,13,5,2,18,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk21_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem node1209 : PZeroAncestorDead [6,13,2,12,13,12,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,12,13] = [[3,6,11,5,16,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1208

private theorem node1210 : PZeroAncestorDead [13,6,6,5,8,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,6,8] = [[6,13,2,12,13,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1209

private theorem node1211 : PZeroAncestorDead [1,13,5,2,18,7,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node1212 : PZeroAncestorDead [3,6,11,5,16,15,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,15,18] = [[1,13,5,2,18,7,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1211

private theorem node1213 : PZeroAncestorDead [6,13,2,12,13,12,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,2,12,13,12,18] = [[3,6,11,5,16,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1212

private theorem node1214 : PZeroAncestorDead [13,6,6,5,8,6,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,6,5,8,6,17] = [[6,13,2,12,13,12,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node1213

private theorem node1215 : PZeroAncestorDead [3,6,11,5,16,18,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,11,5,16,18,1] = [[1,13,5,2,18,8,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk21_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pzero_chunk37_certificate :
    PZeroAncestorDead [6,17,17,6,14,2,17] ∧
    PZeroAncestorDead [13,15,15,14,8,6,14] ∧
    PZeroAncestorDead [3,8,18,12,16,13,0] ∧
    PZeroAncestorDead [6,17,17,6,14,7,2] ∧
    PZeroAncestorDead [13,15,15,14,8,15,5] ∧
    PZeroAncestorDead [3,8,18,12,16,13,3] ∧
    PZeroAncestorDead [6,17,17,6,14,7,7] ∧
    PZeroAncestorDead [13,15,15,14,8,15,14] ∧
    PZeroAncestorDead [3,8,18,12,18,15,15] ∧
    PZeroAncestorDead [6,17,17,6,18,12,12] ∧
    PZeroAncestorDead [13,15,15,14,17,6,5] ∧
    PZeroAncestorDead [3,8,18,12,18,15,17] ∧
    PZeroAncestorDead [6,17,17,6,18,12,16] ∧
    PZeroAncestorDead [13,15,15,14,17,6,14] ∧
    PZeroAncestorDead [3,8,18,12,18,18,0] ∧
    PZeroAncestorDead [6,17,17,6,18,17,2] ∧
    PZeroAncestorDead [13,15,15,14,17,15,5] ∧
    PZeroAncestorDead [3,8,18,12,18,18,2] ∧
    PZeroAncestorDead [6,17,17,6,18,17,6] ∧
    PZeroAncestorDead [13,15,15,14,17,15,14] ∧
    PZeroAncestorDead [4,10,12,11,13,14,11] ∧
    PZeroAncestorDead [9,1,6,4,8,10,4] ∧
    PZeroAncestorDead [1,2,13,2,8,8,8] ∧
    PZeroAncestorDead [2,5,6,5,16,16,16] ∧
    PZeroAncestorDead [3,6,11,5,16,15,16] ∧
    PZeroAncestorDead [6,13,2,12,13,12,13] ∧
    PZeroAncestorDead [13,6,6,5,8,6,8] ∧
    PZeroAncestorDead [1,13,5,2,18,7,9] ∧
    PZeroAncestorDead [3,6,11,5,16,15,18] ∧
    PZeroAncestorDead [6,13,2,12,13,12,18] ∧
    PZeroAncestorDead [13,6,6,5,8,6,17] ∧
    PZeroAncestorDead [3,6,11,5,16,18,1] := by
  exact ⟨node1184,node1185,node1186,node1187,node1188,node1189,node1190,node1191,node1192,node1193,node1194,node1195,node1196,node1197,node1198,node1199,node1200,node1201,node1202,node1203,node1204,node1205,node1206,node1207,node1208,node1209,node1210,node1211,node1212,node1213,node1214,node1215⟩

#print axioms pzero_chunk37_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
