import Splice

/-! The matching profile passes the two normalization carries and
at most one crossing digit. This suffices even for two different
ambient rows, with a marker appended to both. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 350000

theorem core_low {Y : List Nat} {b : Nat} (hb : 2*b < Y.length) (d : Nat) :
    digitAt Y b :: coreAt (b+1) (Y ++ [d]) = coreAt b Y := by
  have h : b < Y.length := by omega
  rw [coreAt,coreAt,List.length_append,List.length_singleton,
    List.drop_append_of_le_length (show b+1 ≤ Y.length by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.drop_eq_getElem_cons h,digitAt_at h,
    show Y.length-b-b = Y.length+1-(b+1)-(b+1)+1 by omega,
    List.take_succ_cons]

theorem core_high {Y : List Nat} {b : Nat} (hpos : 0 < b)
    (hb : 2*b < Y.length) (d : Nat) :
    coreAt b (Y ++ [d]) = coreAt b Y ++ [digitAt Y (Y.length-b)] := by
  have h : Y.length-b-b < (Y.drop b).length := by rw [List.length_drop];omega
  have he : digitAt (Y.drop b) (Y.length-b-b) = digitAt Y (Y.length-b) := by
    rw [digitAt,List.getElem?_drop,show b+(Y.length-b-b)=Y.length-b by omega]
    rfl
  rw [coreAt,coreAt,List.length_append,List.length_singleton,
    List.drop_append_of_le_length (show b ≤ Y.length by omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega),
    show Y.length+1-b-b = Y.length-b-b+1 by omega,
    List.take_succ_eq_append_getElem h,← digitAt_at h,he]

theorem splice_low {X Y : List Nat} {a b : Nat} (ha : a < X.length)
    (hb : 2*b < Y.length) (he : digitAt X a = digitAt Y b) (d : Nat) :
    splice (a+1) (b+1) (X ++ [d]) (Y ++ [d]) = splice a b X Y ++ [d] := by
  rw [splice,List.length_append,List.length_singleton,
    show X.length+1-(a+1)=X.length-a by omega,
    List.take_append_of_le_length ha,List.drop_append_of_le_length (by omega),
    List.take_succ_eq_append_getElem ha,← digitAt_at ha,he,
    List.append_assoc (X.take a),List.singleton_append,core_low hb,splice,
    List.append_assoc _ (X.drop (X.length-a))]

theorem splice_high {X Y : List Nat} {a b : Nat} (ha : 0 < a) (ha' : a ≤ X.length)
    (hb : 0 < b) (hb' : 2*b < Y.length)
    (he : digitAt X (X.length-a) = digitAt Y (Y.length-b)) (d : Nat) :
    splice a b (X ++ [d]) (Y ++ [d]) = splice a b X Y ++ [d] := by
  have hx : X.length-a < X.length := by omega
  rw [splice,List.length_append,List.length_singleton,
    show X.length+1-a=X.length-a+1 by omega,
    List.take_append_of_le_length ha',List.drop_append_of_le_length (by omega),
    core_high hb hb',← he,digitAt_at hx,splice,List.drop_eq_getElem_cons hx]
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

theorem splice_marker (i : Nat) {X Y : List Nat} {a b : Nat}
    (ha : 0 < a) (ha' : a < X.length) (hb : 0 < b) (hb' : 2*b < Y.length)
    (he : lag i X a = lag i Y b) :
    splice (a + moveAt i) (b + moveAt i) (X ++ marker (phaseIter 0 i))
      (Y ++ marker (phaseIter 0 i)) = splice a b X Y ++ marker (phaseIter 0 i) := by
  have hl := P8ReturnReachability.marker_phaseIter_zero_length i
  cases hm : marker (phaseIter 0 i) with
  | nil =>
    rw [hm,List.length_nil] at hl
    have h : i%4 ≠ 0 := by split at hl <;> omega
    simp only [moveAt,if_neg h,List.append_nil,Nat.add_zero]
  | cons d xs =>
    rw [hm,List.length_cons] at hl
    have hi : i%2 = 0 := by split at hl <;> omega
    have hx : xs = [] := by
      apply List.length_eq_zero_iff.mp
      rw [if_pos hi] at hl
      omega
    subst xs
    simp only [lag,if_pos hi] at he
    by_cases h : i%4 = 0
    · simp only [if_pos h] at he
      rw [moveAt,if_pos h]
      exact splice_low ha' hb' he d
    · simp only [if_neg h] at he
      rw [moveAt,if_neg h,Nat.add_zero,Nat.add_zero]
      exact splice_high ha (by omega) hb hb' he d

theorem inside_splice (i : Nat) {X Y : List Nat} {a b : Nat}
    (ha : 0 < a) (ha' : a < X.length) (hb : 0 < b) (hb' : 2*b < Y.length)
    (he : record i a X = record i b Y) :
    inside (phaseIter 0 i) (splice a b X Y) =
      splice (a+moveAt i) (b+moveAt i)
        (inside (phaseIter 0 i) X) (inside (phaseIter 0 i) Y) := by
  simp only [record,W20Spatial.Port.mk.injEq] at he
  rw [inside,splice_norm (by omega) (by omega) he.1 he.2.1,
    ← splice_marker i ha (by rw [norm_length]; omega) hb (by rw [norm_length];omega) he.2.2,
    inside,inside]
  apply splice_pairs
  · rw [List.length_append,norm_length]
    unfold moveAt
    split <;> omega
  · rw [List.length_append,norm_length,P8ReturnReachability.marker_phaseIter_zero_length]
    unfold moveAt
    split <;> split <;> omega

end Rec0Rotation
