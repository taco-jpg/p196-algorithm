import PeriodicExterior

namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def replaceCore (a : Nat) (X C : List Nat) := X.take a ++ C ++ X.drop (X.length-a)

theorem replaceCore_splice (a : Nat) (X C : List Nat) :
    replaceCore a X C = splice a 0 X C := by
  simp [replaceCore,splice,coreAt]

theorem replace_pairs {a : Nat} {X C : List Nat} (ha : a ≤ X.length) :
    pairs (replaceCore a X C) = replaceCore a (pairs X) (pairs C) := by
  rw [replaceCore_splice,replaceCore_splice]
  exact splice_pairs ha (by omega)

theorem replace_norm {c a : Nat} {X C D : List Nat}
    (ha : a ≤ X.length)
    (h : norm 10 C (entering c X a) = (D,entering c X (X.length-a))) :
    norm 10 (replaceCore a X C) c = (replaceCore a (norm 10 X c).1 D,(norm 10 X c).2) := by
  have h1 := (norm_split_at c ha).1
  have h2 := (norm_split_at c (X := X) (p:=X.length-a) (by omega)).2
  rw [replaceCore,List.append_assoc,norm_append]
  change ((norm 10 (X.take a) c).1 ++ (norm 10 (C ++ X.drop (X.length-a)) (entering c X a)).1,
      (norm 10 (C ++ X.drop (X.length-a)) (entering c X a)).2) = _
  rw [norm_append,h,h2,← h1,replaceCore,norm_length,List.append_assoc]

theorem replace_low {X D : List Nat} {a : Nat} (ha : a < X.length)
    (hd : D.head? = some (digitAt X a)) (m : Nat) :
    replaceCore (a+1) (X ++ [m]) D.tail = replaceCore a X D ++ [m] := by
  have hD : digitAt X a :: D.tail = D := by
    cases D with
    | nil => simp at hd
    | cons d ds => simp only [List.head?_cons,Option.some.injEq] at hd; simp [hd]
  rw [replaceCore,List.length_append,List.length_singleton,
    show X.length+1-(a+1)=X.length-a by omega,
    List.take_append_of_le_length ha,List.drop_append_of_le_length (by omega),
    List.take_succ_eq_append_getElem ha,← digitAt_at ha,
    List.append_assoc (X.take a),List.singleton_append,hD,replaceCore]
  simp only [List.append_assoc]

theorem replace_high {X D : List Nat} {a : Nat} (ha : 0 < a) (ha' : a ≤ X.length) (m : Nat) :
    replaceCore a (X ++ [m]) (D ++ [digitAt X (X.length-a)]) = replaceCore a X D ++ [m] := by
  have hx : X.length-a < X.length := by omega
  rw [replaceCore,List.length_append,List.length_singleton,
    show X.length+1-a=X.length-a+1 by omega,
    List.take_append_of_le_length ha',List.drop_append_of_le_length (by omega),replaceCore,
    List.drop_eq_getElem_cons hx,← digitAt_at hx]
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

def coreDigits (i a : Nat) (X C : List Nat) : List Nat :=
  (norm 10 C (entering (lowCarry (phaseIter 0 i)) X a)).1

def coreCompatible (i a : Nat) (X C : List Nat) : Prop :=
  (norm 10 C (entering (lowCarry (phaseIter 0 i)) X a)).2 =
    entering (lowCarry (phaseIter 0 i)) X (X.length-a) ∧
  (i%4 = 0 → (coreDigits i a X C).head? =
    some (lag i (norm 10 X (lowCarry (phaseIter 0 i))).1 a))

def coreNext (i a : Nat) (X C : List Nat) : List Nat :=
  let D := coreDigits i a X C
  let L := lag i (norm 10 X (lowCarry (phaseIter 0 i))).1 a
  pairs (if i%4=0 then D.tail else if i%2=0 then D++[L] else D)

theorem replace_inside {i a : Nat} {X C : List Nat} (ha : 0 < a) (ha' : a < X.length)
    (h : coreCompatible i a X C) :
    inside (phaseIter 0 i) (replaceCore a X C) =
      replaceCore (a+moveAt i) (inside (phaseIter 0 i) X) (coreNext i a X C) := by
  let c := lowCarry (phaseIter 0 i)
  let N := (norm 10 X c).1
  let D := coreDigits i a X C
  have hn : norm 10 C (entering c X a) = (D,entering c X (X.length-a)) := Prod.ext rfl h.1
  unfold inside coreNext
  rw [replace_norm (by omega) hn]
  change pairs (replaceCore a N D ++ marker (phaseIter 0 i)) =
    replaceCore (a+moveAt i) (pairs (N ++ marker (phaseIter 0 i)))
      (pairs (if i%4=0 then D.tail else if i%2=0 then D++[lag i N a] else D))
  have hl := P8ReturnReachability.marker_phaseIter_zero_length i
  have hN : N.length = X.length := norm_length _ _ _
  cases hm : marker (phaseIter 0 i) with
  | nil =>
    rw [hm,List.length_nil] at hl
    have hi : i%2 ≠ 0 := by split at hl <;> omega
    have hj : i%4 ≠ 0 := by omega
    simp only [List.append_nil,moveAt,if_neg hj,if_neg hi,Nat.add_zero]
    exact replace_pairs (by omega)
  | cons m ms =>
    rw [hm,List.length_cons] at hl
    have hi : i%2=0 := by split at hl <;> omega
    have hs : ms=[] := by
      apply List.length_eq_zero_iff.mp
      rw [if_pos hi] at hl
      omega
    subst ms
    by_cases hj : i%4=0
    · have hd := h.2 hj
      change D.head? = some (lag i N a) at hd
      simp only [lag,if_pos hi,if_pos hj] at hd
      simp only [moveAt,if_pos hj]
      rw [← replace_low (by omega) hd m,replace_pairs (by simp only [List.length_append,List.length_singleton]; omega)]
    · simp only [lag,if_pos hi,if_neg hj,moveAt,Nat.add_zero]
      rw [← replace_high (by omega) (by omega) m,replace_pairs (by simp only [List.length_append,List.length_singleton]; omega)]

end Rec0Rotation
