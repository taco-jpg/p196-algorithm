import Excision

/-! When a marker is appended, the reflected excision moves on just one
side. A single matched digit is needed there. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def digitAt (X : List Nat) (i : Nat) := X[i]?.getD 0

theorem exc_shift {X : List Nat} {a b : Nat}
    (ha : a < X.length) (hb : b < X.length)
    (he : digitAt X a = digitAt X b) :
    exc (a+1) (b+1) X = exc a b X := by
  have hd : X[a] = X[b] := by
    simpa only [digitAt,List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb,Option.getD_some] using he
  rw [exc,List.take_succ_eq_append_getElem ha,exc,
    List.drop_eq_getElem_cons hb,hd,List.append_assoc,List.singleton_append]

theorem digit_before {X : List Nat} {j c d : Nat}
    (hj : j < c) (hc : c ≤ X.length) : digitAt (exc c d X) j = digitAt X j := by
  have h : j < (X.take c).length := by rw [List.length_take];omega
  simp only [digitAt,exc,List.getElem?_append_left h,List.getElem?_take_of_lt hj]

theorem marker_left {X : List Nat} {a b : Nat} (hab : a ≤ b)
    (hb : 2*b < X.length) (he : digitAt X a = digitAt X b) (d : Nat) :
    shave (a+1) (b+1) (X ++ [d]) = shave a b X ++ [d] := by
  have hlen := exc_length (X:=X) (a:=X.length-b) (b:=X.length-a)
    (by omega) (by omega)
  rw [shave,List.length_append,List.length_singleton,
    show X.length+1-(b+1) = X.length-b by omega,
    show X.length+1-(a+1) = X.length-a by omega,
    exc_right (by omega) (by omega),exc_right (by omega) (by omega)]
  have he' : digitAt (exc (X.length-b) (X.length-a) X) a =
      digitAt (exc (X.length-b) (X.length-a) X) b := by
    rw [digit_before (by omega) (by omega),digit_before (by omega) (by omega)]
    exact he
  rw [exc_shift (by omega) (by omega) he']
  rfl

theorem marker_right {X : List Nat} {a b : Nat} (ha : 0 < a) (hab : a ≤ b)
    (hb : 2*b < X.length)
    (he : digitAt X (X.length-a) = digitAt X (X.length-b)) (d : Nat) :
    shave a b (X ++ [d]) = shave a b X ++ [d] := by
  have hlen := exc_length (X:=X) (a:=X.length-b) (b:=X.length-a)
    (by omega) (by omega)
  rw [shave,List.length_append,List.length_singleton,
    show X.length+1-b = X.length-b+1 by omega,
    show X.length+1-a = X.length-a+1 by omega,
    exc_right (by omega) (by omega),exc_shift (by omega) (by omega) he.symm,
    exc_right (by omega) (by omega)]
  rfl

def moveAt (i : Nat) := if i%4 = 0 then 1 else 0

def lag (i : Nat) (X : List Nat) (p : Nat) :=
  if i%2 = 0 then
    if i%4 = 0 then digitAt X p else digitAt X (X.length-p)
  else 0

theorem shave_marker (i : Nat) {X : List Nat} {a b : Nat}
    (ha : 0 < a) (hab : a ≤ b) (hb : 2*b < X.length)
    (he : lag i X a = lag i X b) :
    shave (a + moveAt i) (b + moveAt i) (X ++ marker (phaseIter 0 i)) =
      shave a b X ++ marker (phaseIter 0 i) := by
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
      exact marker_left hab hb he d
    · simp only [if_neg h] at he
      rw [moveAt,if_neg h,Nat.add_zero,Nat.add_zero]
      exact marker_right ha hab hb he d

theorem inside_shave (i : Nat) {X : List Nat} {a b : Nat}
    (ha : 0 < a) (hab : a ≤ b) (hb : 2*b < X.length)
    (hl : entering (lowCarry (phaseIter 0 i)) X a = entering (lowCarry (phaseIter 0 i)) X b)
    (hh : entering (lowCarry (phaseIter 0 i)) X (X.length-a) =
          entering (lowCarry (phaseIter 0 i)) X (X.length-b))
    (hd : lag i (norm 10 X (lowCarry (phaseIter 0 i))).1 a =
          lag i (norm 10 X (lowCarry (phaseIter 0 i))).1 b) :
    inside (phaseIter 0 i) (shave a b X) =
      shave (a+moveAt i) (b+moveAt i) (inside (phaseIter 0 i) X) := by
  rw [inside,shave_norm hab (by omega) hl hh,
    ← shave_marker i ha hab (by rw [norm_length];omega) hd,inside]
  apply shave_pairs (by omega)
  rw [List.length_append,norm_length,P8ReturnReachability.marker_phaseIter_zero_length]
  unfold moveAt
  split <;> split <;> omega

end Rec0Rotation
