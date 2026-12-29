import Column

/-! Splice two independent raw words at paired cuts. The entire
middle comes from the second input, the two outside strips from the
first. Their lengths and midpoint parities need not agree. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 350000

def coreAt (b : Nat) (Y : List Nat) := (Y.drop b).take (Y.length-b-b)

def splice (a b : Nat) (X Y : List Nat) :=
  X.take a ++ coreAt b Y ++ X.drop (X.length-a)

theorem splice_length {X Y : List Nat} {a b : Nat}
    (ha : a ≤ X.length) (hb : 2*b ≤ Y.length) :
    (splice a b X Y).length + 2*b = Y.length + 2*a := by
  simp only [splice,coreAt,List.length_append,List.length_take,List.length_drop]
  omega

theorem splice_frame (k : Nat) {X Y : List Nat} {a b : Nat}
    (ha : a ≤ X.length) (hb : 2*b ≤ Y.length) :
    splice (20*k+a) (20*k+b) (frame k X) (frame k Y) = frame k (splice a b X Y) := by
  let A := rp (tile 0) k
  let Z := rp (tile 0).reverse k
  have hl : A.length = 20*k := by
    simp only [A,length_rp,(phase_bounds (0 : Fin 8)).2.1]
  have h1 : (frame k X).length - (20*k+a) = A.length + (X.length-a) := by
    rw [frame_length,hl];omega
  have h2 : (frame k Y).length - (20*k+b) - (20*k+b) = Y.length-b-b := by
    rw [frame_length];omega
  rw [splice,coreAt,h1,h2]
  change (A ++ X ++ Z).take (20*k+a) ++
    ((A ++ Y ++ Z).drop (20*k+b)).take (Y.length-b-b) ++
    (A ++ X ++ Z).drop (A.length+(X.length-a)) =
    A ++ splice a b X Y ++ Z
  rw [← hl,List.append_assoc A X,List.append_assoc A Y,List.take_append,List.drop_append,
    List.drop_append,List.take_append_of_le_length ha,
    List.drop_append_of_le_length (show b ≤ Y.length by omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega),
    List.drop_append_of_le_length (show X.length-a ≤ X.length by omega)]
  simp only [splice,coreAt,List.append_assoc]

theorem splice_pairs {X Y : List Nat} {a b : Nat}
    (ha : a ≤ X.length) (hb : 2*b ≤ Y.length) :
    pairs (splice a b X Y) = splice a b (pairs X) (pairs Y) := by
  have rev : (splice a b X Y).reverse = splice a b X.reverse Y.reverse := by
    simp only [splice,coreAt,List.reverse_append,List.reverse_drop,List.reverse_take,
      List.length_reverse,List.length_drop,List.drop_take,List.append_assoc]
    rw [show X.length-(X.length-a) = a by omega,
      show Y.length-b-(Y.length-b-b) = b by omega]
  rw [pairs,rev]
  have hl : (X.take a ++ coreAt b Y).length =
      (X.reverse.take a ++ coreAt b Y.reverse).length := by
    simp only [coreAt,List.length_append,List.length_take,List.length_drop,List.length_reverse]
  simp only [splice]
  rw [List.zipWith_append hl,List.zipWith_append (by simp only [List.length_take,List.length_reverse])]
  simp only [coreAt,pairs,List.length_zipWith,List.length_reverse,Nat.min_self,
    List.take_zipWith,List.drop_zipWith]

theorem norm_split_at (c : Nat) {X : List Nat} {p : Nat} (hp : p ≤ X.length) :
    (norm 10 X c).1.take p = (norm 10 (X.take p) c).1 ∧
    norm 10 (X.drop p) (entering c X p) = ((norm 10 X c).1.drop p,(norm 10 X c).2) := by
  have he := (congrArg (fun Z => norm 10 Z c) (List.take_append_drop p X).symm).trans
    (norm_append 10 _ _ c)
  have hl : (norm 10 (X.take p) c).1.length = p := by
    rw [norm_length,List.length_take,Nat.min_eq_left hp]
  rw [he]
  let R := (norm 10 (X.drop p) (entering c X p)).1
  let L := (norm 10 (X.take p) c).1
  constructor
  · exact (congrArg (fun n => List.take n (L ++ R)) hl.symm).trans List.take_left
  · apply Prod.ext
    · exact ((congrArg (fun n => List.drop n (L ++ R)) hl.symm).trans List.drop_left).symm
    · rfl

theorem norm_core (c : Nat) {Y : List Nat} {b : Nat} (hb : 2*b ≤ Y.length) :
    norm 10 (coreAt b Y) (entering c Y b) =
      (coreAt b (norm 10 Y c).1,entering c Y (Y.length-b)) := by
  have hx : b ≤ (Y.take (Y.length-b)).length := by rw [List.length_take];omega
  have he := (norm_split_at c hx).2
  have he' : entering c (Y.take (Y.length-b)) b = entering c Y b := by
    rw [entering,List.take_take,Nat.min_eq_left (by omega),entering]
  rw [he',← (norm_split_at c (X:=Y) (p:=Y.length-b) (by omega)).1,
    List.drop_take,List.drop_take] at he
  rw [coreAt,coreAt,norm_length]
  exact he

theorem splice_norm {X Y : List Nat} {a b c : Nat}
    (ha : a ≤ X.length) (hb : 2*b ≤ Y.length)
    (hl : entering c X a = entering c Y b)
    (hh : entering c X (X.length-a) = entering c Y (Y.length-b)) :
    norm 10 (splice a b X Y) c =
      (splice a b (norm 10 X c).1 (norm 10 Y c).1,(norm 10 X c).2) := by
  rw [splice,List.append_assoc,norm_append]
  change ((norm 10 (X.take a) c).1 ++
      (norm 10 (coreAt b Y ++ X.drop (X.length-a)) (entering c X a)).1,
    (norm 10 (coreAt b Y ++ X.drop (X.length-a)) (entering c X a)).2) = _
  rw [hl,norm_append,norm_core c hb,← hh,
    (norm_split_at c (X:=X) (p:=X.length-a) (by omega)).2,
    splice,norm_length,(norm_split_at c ha).1,List.append_assoc]

end Rec0Rotation
