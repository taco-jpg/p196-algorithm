import Ports
import W20Spatial.Inverse

/-! Transfer a single moving rec0 column to the checked local
W20Spatial.Step relation, without imposing either endpoint predicate. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 350000

theorem digitAt_at {X : List Nat} {p : Nat} (h : p < X.length) :
    digitAt X p = X[p] := by
  rw [digitAt,List.getElem?_eq_getElem h]
  rfl

theorem cell_carry {X : List Nat} (c : Nat) {p : Nat} (hp : p < X.length) :
    (digitAt X p + entering c X p)/10 = entering c X (p+1) ∧
    (digitAt X p + entering c X p)%10 = digitAt (norm 10 X c).1 p := by
  rw [digitAt_at hp]
  constructor
  · unfold entering
    rw [List.take_succ_eq_append_getElem hp,norm_append]
    rfl
  · have he := (congrArg (fun Z => norm 10 Z c) (List.take_append_drop p X).symm).trans
      (norm_append 10 _ _ c)
    have hl : (norm 10 (X.take p) c).1.length = p := by
      rw [norm_length,List.length_take,Nat.min_eq_left (Nat.le_of_lt hp)]
    rw [he,List.drop_eq_getElem_cons hp,norm_cons]
    simp only [digitAt,List.getElem?_append_right (Nat.le_of_eq hl),hl,
      Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
    rfl

theorem digitAt_pairs {Z : List Nat} {p : Nat} (hp : p < Z.length) :
    digitAt (pairs Z) p = digitAt Z p + digitAt Z (Z.length-1-p) := by
  have hq : Z.length-1-p < Z.length := by omega
  simp only [digitAt,pairs,List.getElem?_zipWith,List.getElem?_reverse hp,
    List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq,Option.getD_some]

theorem digitAt_append {Z : List Nat} {p : Nat} (hp : p < Z.length) (R : List Nat) :
    digitAt (Z ++ R) p = digitAt Z p := by
  rw [digitAt,List.getElem?_append_left hp]
  rfl

def mirrored (i p n : Nat) :=
  n + (if i%2 = 0 then 1 else 0) - 1 - (p + moveAt i)

theorem inside_at {X : List Nat} (i p : Nat) (hp : 0 < p) (hp' : p+1 < X.length) :
    let Y := (norm 10 X (lowCarry (phaseIter 0 i))).1
    digitAt (inside (phaseIter 0 i) X) (p+moveAt i) =
      digitAt Y (p+moveAt i) + digitAt Y (mirrored i p X.length) := by
  let Y := (norm 10 X (lowCarry (phaseIter 0 i))).1
  let R := marker (phaseIter 0 i)
  have hy : Y.length = X.length := norm_length _ _ _
  have hl : (Y ++ R).length = X.length + (if i%2 = 0 then 1 else 0) := by
    rw [List.length_append,hy,P8ReturnReachability.marker_phaseIter_zero_length]
  have h1 : p+moveAt i < Y.length := by unfold moveAt; split <;> omega
  have h2 : mirrored i p X.length < Y.length := by
    unfold mirrored
    split <;> omega
  unfold mirrored at h2
  change digitAt (pairs (Y ++ R)) (p+moveAt i) = _
  rw [digitAt_pairs (by rw [List.length_append]; omega),hl,
    digitAt_append h1,digitAt_append h2]
  rfl

theorem physical_digits (Y : List Nat) (t i p : Nat) (ht : i = t%8) :
    let y := digitAt Y (p+moveAt i) + digitAt Y (mirrored i p Y.length)
    W20Spatial.Emit t (lag i Y p) (digitAt Y p) (digitAt Y (Y.length-(p+1))) y ∧
    W20Spatial.Bind t (digitAt Y (Y.length-(p+1))) y (lag i Y (p+1)) := by
  have ht2 : t%2 = i%2 := by omega
  have ht4 : t%4 = i%4 := by omega
  by_cases ha : i%4 = 0
  · have hg : i%2 = 0 := by omega
    simp [W20Spatial.Emit,W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance,
      ht2,ht4,lag,mirrored,moveAt,ha,hg,Nat.add_comm]
  by_cases hg : i%2 = 0
  · simp [W20Spatial.Emit,W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance,
      ht2,ht4,lag,mirrored,moveAt,ha,hg]
  · simp [W20Spatial.Emit,W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance,
      ht2,ht4,lag,mirrored,moveAt,ha,hg,Nat.sub_sub,Nat.add_comm]

theorem digitAt_bound {X : List Nat} (hb : Bounded X) (p : Nat) :
    digitAt X p ≤ 18 := by
  unfold digitAt
  cases h : X[p]? with
  | none => decide
  | some v => exact hb v (List.mem_of_getElem? h)

theorem column_step (t i p : Nat) (ht : i = t%8) {X : List Nat}
    (hb : Bounded X) (hs : X.reverse = X) (hp : 0 < p) (hp' : p+1 < X.length) :
    W20Spatial.Step t (record i p X) (digitAt X p)
      (digitAt (inside (phaseIter 0 i) X) (p+moveAt i)) (record i (p+1) X) := by
  let c := lowCarry (phaseIter 0 i)
  let Y := (norm 10 X c).1
  have hy : Y.length = X.length := norm_length _ _ _
  let a := X.length-(p+1)
  have ha : a < X.length := by unfold a; omega
  have hae : a+1 = X.length-p := by unfold a; omega
  have hr : digitAt X.reverse p = digitAt X a := by
    unfold digitAt a
    rw [List.getElem?_reverse (by omega),show X.length-1-p = X.length-(p+1) by omega]
  rw [hs] at hr
  have low := cell_carry (X:=X) c (p:=p) (by omega)
  have high := cell_carry c ha
  rw [← hr,hae] at high
  refine ⟨record_valid t i p ht hb,digitAt_bound hb _,digitAt_bound (inside_bound _ _) _,
    low.1,high.1,?_⟩
  have hd := physical_digits Y t i p ht
  rw [hy] at hd
  rw [inside_at i p hp hp']
  change W20Spatial.Emit t (lag i Y p) ((digitAt X p + entering c X p)%10)
    ((digitAt X p + entering c X a)%10) _ ∧
    W20Spatial.Bind t ((digitAt X p + entering c X a)%10) _ (lag i Y (p+1))
  rw [low.2,high.2]
  exact hd

end Rec0Rotation
