import ShortSeed

/-! Delete equal reflected intervals before normalizing. The cuts are
defined on whole lists, including odd or even middles of arbitrary size. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def exc (a b : Nat) (X : List Nat) := X.take a ++ X.drop b

def shave (a b : Nat) (X : List Nat) :=
  exc a b (exc (X.length-b) (X.length-a) X)

theorem exc_right {X : List Nat} {a b : Nat} (ha : a ≤ X.length)
    (hb : b ≤ X.length) (Z : List Nat) :
    exc a b (X ++ Z) = exc a b X ++ Z := by
  rw [exc,List.take_append_of_le_length ha,List.drop_append_of_le_length hb,
    exc,List.append_assoc]

theorem exc_left (X Y : List Nat) (a b : Nat) :
    exc (X.length+a) (X.length+b) (X ++ Y) = X ++ exc a b Y := by
  rw [exc,List.take_append,List.drop_append,exc,List.append_assoc]

theorem exc_length {X : List Nat} {a b : Nat} (ha : a ≤ X.length)
    (hb : b ≤ X.length) : (exc a b X).length = X.length - b + a := by
  simp only [exc,List.length_append,List.length_take,List.length_drop]
  omega

theorem exc_take {X : List Nat} {a c d : Nat} (ha : a ≤ c) (hc : c ≤ X.length) :
    (exc c d X).take a = X.take a := by
  rw [exc,List.take_append_of_le_length (by rw [List.length_take];omega),
    List.take_take,Nat.min_eq_left ha]

theorem shave_repr {X : List Nat} {a b : Nat} (hab : a ≤ b)
    (hb : 2*b ≤ X.length) :
    shave a b X = X.take a ++ (X.drop b).take (X.length-b-b) ++ X.drop (X.length-a) := by
  have he : b ≤ (X.take (X.length-b)).length := by rw [List.length_take]; omega
  rw [shave,exc,exc_take (by omega) (by omega),exc,
    List.drop_append_of_le_length he,List.drop_take,List.append_assoc]

theorem shave_length {X : List Nat} {a b : Nat} (hab : a ≤ b)
    (hb : 2*b ≤ X.length) :
    (shave a b X).length = X.length - 2*(b-a) := by
  rw [shave_repr hab hb]
  simp only [List.length_append,List.length_take,List.length_drop]
  omega

theorem shave_frame (k : Nat) {C : List Nat} {a b : Nat} (hab : a ≤ b)
    (hb : 2*b ≤ C.length) :
    shave (20*k+a) (20*k+b) (frame k C) = frame k (shave a b C) := by
  let A := rp (tile 0) k
  let Z := rp (tile 0).reverse k
  have ha : A.length = 20*k := by
    simp only [A,length_rp,(phase_bounds (0 : Fin 8)).2.1]
  have h1 : (frame k C).length - (20*k+b) = A.length + (C.length-b) := by
    rw [frame_length,ha];omega
  have h2 : (frame k C).length - (20*k+a) = A.length + (C.length-a) := by
    rw [frame_length,ha];omega
  rw [shave,h1,h2]
  change exc (20*k+a) (20*k+b)
    (exc (A.length+(C.length-b)) (A.length+(C.length-a)) (A ++ C ++ Z)) =
      A ++ shave a b C ++ Z
  rw [List.append_assoc,exc_left,exc_right (X:=C) (by omega) (by omega),← ha,exc_left]
  have hx := exc_length (X:=C) (a:=C.length-b) (b:=C.length-a) (by omega) (by omega)
  rw [exc_right (by omega) (by omega),← List.append_assoc]
  rfl

theorem reverse_shave {X : List Nat} {a b : Nat} (hab : a ≤ b)
    (hb : 2*b ≤ X.length) : (shave a b X).reverse = shave a b X.reverse := by
  rw [shave_repr hab hb,shave_repr hab (by rw [List.length_reverse];omega)]
  simp only [List.reverse_append,List.reverse_take,List.reverse_drop,List.length_drop,
    List.length_reverse,List.drop_take,List.append_assoc]
  rw [show X.length - (X.length - a) = a by omega,
    show X.length - b - (X.length - b - b) = b by omega]

theorem exc_zip (a b : Nat) {X Y : List Nat} (h : X.length = Y.length) :
    exc a b (List.zipWith (· + ·) X Y) =
      List.zipWith (· + ·) (exc a b X) (exc a b Y) := by
  simp only [exc,List.take_zipWith,List.drop_zipWith]
  rw [List.zipWith_append (by simp only [List.length_take,h])]

theorem shave_pairs {X : List Nat} {a b : Nat} (hab : a ≤ b)
    (hb : 2*b ≤ X.length) : pairs (shave a b X) = shave a b (pairs X) := by
  have hl : (exc (X.length-b) (X.length-a) X).length =
      (exc (X.length-b) (X.length-a) X.reverse).length := by
    simp only [exc,List.length_append,List.length_take,List.length_drop,List.length_reverse]
  rw [pairs,reverse_shave hab hb]
  simp only [shave,length_pairs,pairs,List.length_zipWith,List.length_reverse,Nat.min_self]
  rw [exc_zip _ _ (List.length_reverse.symm),exc_zip _ _ hl]

def entering (c : Nat) (X : List Nat) (a : Nat) :=
  (norm 10 (X.take a) c).2

theorem exc_norm {X : List Nat} {c a b : Nat} (ha : a ≤ X.length)
    (hb : b ≤ X.length) (hc : entering c X a = entering c X b) :
    norm 10 (exc a b X) c = (exc a b (norm 10 X c).1,(norm 10 X c).2) := by
  have he (i : Nat) :
      norm 10 X c = ((norm 10 (X.take i) c).1 ++
        (norm 10 (X.drop i) (entering c X i)).1,
        (norm 10 (X.drop i) (entering c X i)).2) := by
    exact (congrArg (fun Z => norm 10 Z c) (List.take_append_drop i X).symm).trans
      (norm_append 10 _ _ c)
  have ht : (norm 10 X c).1.take a = (norm 10 (X.take a) c).1 := by
    have hl : (norm 10 (X.take a) c).1.length = a := by
      rw [norm_length,List.length_take,Nat.min_eq_left ha]
    rw [he a]
    exact (congrArg (fun n => List.take n ((norm 10 (X.take a) c).1 ++
      (norm 10 (X.drop a) (entering c X a)).1)) hl.symm).trans List.take_left
  have hd : (norm 10 X c).1.drop b = (norm 10 (X.drop b) (entering c X b)).1 := by
    have hl : (norm 10 (X.take b) c).1.length = b := by
      rw [norm_length,List.length_take,Nat.min_eq_left hb]
    rw [he b]
    exact (congrArg (fun n => List.drop n ((norm 10 (X.take b) c).1 ++
      (norm 10 (X.drop b) (entering c X b)).1)) hl.symm).trans List.drop_left
  rw [exc,norm_append,exc,ht,hd]
  unfold entering at hc
  rw [hc]
  exact congrArg (fun n => ((norm 10 (X.take a) c).1 ++
    (norm 10 (X.drop b) (entering c X b)).1,n)) (congrArg Prod.snd (he b)).symm

theorem shave_norm {X : List Nat} {c a b : Nat} (hab : a ≤ b)
    (hb : 2*b ≤ X.length) (hl : entering c X a = entering c X b)
    (hh : entering c X (X.length-a) = entering c X (X.length-b)) :
    (norm 10 (shave a b X) c).1 = shave a b (norm 10 X c).1 := by
  let Y := exc (X.length-b) (X.length-a) X
  have hy : Y.length = X.length - (X.length-a) + (X.length-b) :=
    exc_length (by omega) (by omega)
  have hd : entering c Y a = entering c Y b := by
    unfold entering Y
    rw [exc_take (by omega) (by omega),exc_take (by omega) (by omega)]
    exact hl
  rw [shave,exc_norm (X:=Y) (by omega) (by omega) hd]
  unfold Y
  rw [exc_norm (by omega) (by omega) hh.symm,shave,norm_length]

end Rec0Rotation
