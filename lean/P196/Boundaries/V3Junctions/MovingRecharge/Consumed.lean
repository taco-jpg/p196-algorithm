import P196.Boundaries.V3Junctions.MovingRecharge.Mirror

/-! A single14 packet between opposed neutral sectors is consumed.
This is a finite conversion, not a regenerating reserve or a cap cycle.
The elementary4/14 production mechanism predates this module. -/
namespace V3MovingRecharge.Consumed
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.Recharge
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem norm_nine_zero (k : Nat) :
    norm 10 (List.replicate k 9) 0 = (List.replicate k 9, 0) := by
  simpa using norm_replicate_neutral 10 (by decide) k 0 (by decide)

private theorem norm_nine_one (k : Nat) :
    norm 10 (List.replicate k 9) 1 = (List.replicate k 0, 1) := by
  simpa using norm_replicate_neutral 10 (by decide) k 1 (by decide)

theorem packet_source_exit (t k : Nat) (L : List Nat)
    (hlo : lowCarry t L = 0) : lowCarry t (word L (k + 1) [14]) = 1 := by
  change (norm 10 L (mwcU 10 (B t) (U t))).2 = 0 at hlo
  simp [lowCarry, word, norm_append, hlo, norm_nine_zero, norm_cons, norm_nil]

theorem packet_even (t k : Nat) (L : List Nat)
    (hlo : lowCarry t L = 0) :
    leftEven t (word L (k + 1) [14]) 1 0 =
      leftEven t L 0 1 ++ (List.replicate k 9 ++ [4,4]) := by
  have hlow := low_normalization t L [14] (k + 1) 0 (by decide) hlo
  simp only [norm_cons, norm_nil, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] at hlow
  have hhigh : norm 10 (word L (k + 1) [14]).reverse 0 =
      ([4] ++ (List.replicate (k + 1) 0 ++ (norm 10 L.reverse 1).1),
        (norm 10 L.reverse 1).2) := by
    simp [word, List.reverse_append, List.reverse_replicate, norm_append,
      norm_cons, norm_nil, norm_nine_one]
  have hlists :
      ((norm 10 L (mwcU 10 (B t) (U t))).1 ++
        (List.replicate (k + 1) 9 ++ [4])) ++ [0] =
      ((norm 10 L (mwcU 10 (B t) (U t))).1 ++ [9]) ++
        (List.replicate k 9 ++ [4,0]) := by
    simp [List.replicate_succ, List.append_assoc]
  have hhlist :
      (norm 10 (U t).reverse (norm 10 L.reverse 1).2).1.headD 0 ::
        ((norm 10 L.reverse 1).1.reverse ++ (List.replicate (k + 1) 0 ++ [4])) =
      ((norm 10 (U t).reverse (norm 10 L.reverse 1).2).1.headD 0 ::
        (norm 10 L.reverse 1).1.reverse) ++
          (List.replicate k 0 ++ [0,4]) := by
    rw [List.replicate_succ']
    simp [List.append_assoc]
  unfold leftEven
  rw [hlow, hhigh]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.sub_zero, Nat.mul_one,
    List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc]
  have hlists' :
      (norm 10 L (mwcU 10 (B t) (U t))).1 ++
        (List.replicate (k + 1) 9 ++ ([4] ++ [0])) =
      ((norm 10 L (mwcU 10 (B t) (U t))).1 ++ [9]) ++
        (List.replicate k 9 ++ [4,0]) := by
    calc
      _ = ((norm 10 L (mwcU 10 (B t) (U t))).1 ++
        (List.replicate (k + 1) 9 ++ [4])) ++ [0] := by simp [List.append_assoc]
      _ = _ := hlists
  rw [hlists', hhlist]
  rw [List.zipWith_append (by simp [norm_length]),
    List.zipWith_append (by simp)]
  simp [List.zipWith_replicate]

theorem packet_middle_exit (t k : Nat) (L : List Nat)
    (hlo : lowCarry t L = 1) : lowCarry t (word L k [4,4]) = 0 := by
  change (norm 10 L (mwcU 10 (B t) (U t))).2 = 1 at hlo
  simp [lowCarry, word, norm_append, hlo, norm_nine_one, norm_cons, norm_nil]

theorem packet_odd_high_exit (k : Nat) (L : List Nat) :
    (norm 10 (word L k [4,4]).reverse 1).2 = (norm 10 L.reverse 0).2 := by
  simp [word, List.reverse_append, List.reverse_replicate, norm_append,
    norm_cons, norm_nil, norm_nine_zero]

theorem packet_odd (t k : Nat) (L : List Nat)
    (hlo : lowCarry t L = 1) :
    leftOdd t (word L k [4,4]) 1 =
      leftOdd t L 0 ++ List.replicate (k + 2) 9 := by
  have hlow := low_normalization t L [4,4] k 1 (by decide) hlo
  simp only [norm_cons, norm_nil, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv,
    Nat.sub_self, Nat.mul_zero] at hlow
  have hhigh : norm 10 (word L k [4,4]).reverse 1 =
      ([5,4] ++ (List.replicate k 9 ++ (norm 10 L.reverse 0).1),
        (norm 10 L.reverse 0).2) := by
    simp [word, List.reverse_append, List.reverse_replicate, norm_append,
      norm_cons, norm_nil, norm_nine_zero]
  unfold leftOdd
  rw [hlow, hhigh]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc]
  rw [List.zipWith_append (by simp [norm_length]),
    List.zipWith_append (by simp)]
  have hrep : List.replicate k 9 ++ [9,9] = List.replicate (k + 2) 9 := by
    rw [show k + 2 = (k + 1) + 1 from rfl, List.replicate_succ', List.replicate_succ']
    simp [List.append_assoc]
  simpa [List.zipWith_replicate] using congrArg
    (fun X => List.zipWith (· + ·)
      (norm 10 L (mwcU 10 (B t) (U t))).1 (norm 10 L.reverse 0).1.reverse ++ X) hrep

def mirrorLeft (P : List Nat) (w y : Nat) : List Nat := P ++ [w,y,4]
def returnedMirror (t : Nat) (P : List Nat) (w : Nat) : List Nat :=
  leftOdd (t + 1) (leftPrefix t P w) 1 ++
    [7 + lowCarry (t + 1) (leftPrefix t P w),4]

theorem consumed_pair (t k : Nat) (P : List Nat) (w y : Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hw : w = 6 ∨ w = 15) (hy : y = 7 ∨ y = 16) :
    lowCarry t (word (mirrorLeft P w y) (k + 1) [14]) = 1 ∧
      lowCarry (t + 1)
        (leftEven t (word (mirrorLeft P w y) (k + 1) [14]) 1 0) = 0 ∧
      leftOdd (t + 1)
        (leftEven t (word (mirrorLeft P w y) (k + 1) [14]) 1 0) 1 =
          returnedMirror t P w ++ List.replicate (k + 3) 9 ∧
      lowCarry (t + 2) (returnedMirror t P w) = 0 := by
  have hm := Mirror.paired_left_recharge t P w y hP hw hy
  have he := packet_even t k (mirrorLeft P w y) hm.1
  refine ⟨packet_source_exit t k (mirrorLeft P w y) hm.1, ?_, ?_,
    Mirror.returned_low_exit t P w⟩
  · rw [he]
    exact packet_middle_exit (t + 1) k _ hm.2.1
  · rw [he]
    change leftOdd (t + 1) (word (leftEven t (P ++ [w,y,4]) 0 1) k [4,4]) 1 = _
    rw [packet_odd (t + 1) k _ hm.2.1]
    have hr := Mirror.recharge_counter_identity t P w y (k + 2) hP hw hy
    simpa only [mirrorLeft, returnedMirror, Nat.add_assoc, Nat.reduceAdd] using hr

#print axioms packet_source_exit
#print axioms packet_even
#print axioms packet_middle_exit
#print axioms packet_odd_high_exit
#print axioms packet_odd
#print axioms consumed_pair
end V3MovingRecharge.Consumed
