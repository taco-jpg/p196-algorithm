import P196.Boundaries.V3Junctions.NeutralChannel.RightCap
import P196.Boundaries.V3Junctions.NeutralChannel.RechargeClass
import P196.Boundaries.V3Junctions.NeutralChannel.PairedPrefix

/-! Two complete original splices with one neutral cell restored.
The remaining right-cap carries, right ports, and odd left port are actual
finite-word conditions. This theorem supplies no cap return or invariant. -/
namespace V3NeutralChannel.Recharge
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def sourceLeft (P : List Nat) (w y : Nat) : List Nat := P ++ [w,y,14]

def middleLeft (t : Nat) (P : List Nat) (w y : Nat) : List Nat :=
  leftEven t (sourceLeft P w y) 1 0

def returnedLeft (t : Nat) (P : List Nat) (w : Nat) : List Nat :=
  leftOdd (t + 1) (leftPrefix t P w) 0 ++
    [10 + lowCarry (t + 1) (leftPrefix t P w),14]

/-- Uniform in every neutral-run length. The first splice consumes one
neutral cell, while the second restores it. All three remaining port
equalities refer to the same computed caps and cannot be chosen separately. -/
theorem glued_pair (t q w y x : Nat) (P R : List Nat)
    (ht : t % 2 = 0) (hP : ∀ v ∈ P, v ≤ 18)
    (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11)
    (hR : ∀ v ∈ R ++ [x], v ≤ 18)
    (hd0 : highCarry t (R ++ [x]) = 0)
    (hr0 : capPort t (R ++ [x]) = V (t + 1))
    (hd1 : highCarry (t + 1) (capNext t (R ++ [x])) = 1)
    (hr1 : capPort (t + 1) (capNext t (R ++ [x])) = V (t + 2))
    (hl1 : leftPort (t + 1)
      (norm 10 (middleLeft t P w y).reverse 1).2 = U (t + 2)) :
    mwNextJ 10 (B t) (U t)
        (word (sourceLeft P w y) (q + 1) (R ++ [x])) (V t) (C t) =
      U (t + 1) ++
        (word (middleLeft t P w y) q (capNext t (R ++ [x])) ++ V (t + 1)) ∧
    mwNextJ 10 (B (t + 1)) (U (t + 1))
        (word (middleLeft t P w y) q (capNext t (R ++ [x])))
        (V (t + 1)) (C (t + 1)) =
      U (t + 2) ++
        (word (returnedLeft t P w) (q + 1)
          (capNext (t + 1) (capNext t (R ++ [x]))) ++ V (t + 2)) := by
  have hA : ∀ v ∈ sourceLeft P w y, v ≤ 18 := by
    intro v hv
    simp only [sourceLeft, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    rcases hv with hv | rfl | rfl | rfl
    · exact hP v hv
    all_goals omega
  have hJ : ∀ v ∈ word (sourceLeft P w y) (q + 1) (R ++ [x]), v ≤ 18 := by
    intro v hv
    simp only [word, List.mem_append] at hv
    rcases hv with hv | hv | hv
    · exact hA v hv
    · have hv9 := (List.mem_replicate.mp hv).2
      omega
    · exact hR v (List.mem_append.mpr hv)
  have hc := paired_left_recharge t P w y hP hw hy
  have heq : capIn t (R ++ [x]) = 1 := by simp [capIn, hd0]
  have hop : lowCarry t (sourceLeft P w y) + highCarry t (R ++ [x]) = 1 := by
    simpa only [sourceLeft, hd0, Nat.add_zero] using hc.1
  have hfirst := cap_even_transport t (sourceLeft P w y) R q x ht hJ hop
  rw [heq, hd0, hr0] at hfirst
  change mwNextJ 10 (B t) (U t)
      (word (sourceLeft P w y) (q + 1) (R ++ [x])) (V t) (C t) =
    U (t + 1) ++
      (middleLeft t P w y ++ (List.replicate q 9 ++
        (capNext t (R ++ [x]) ++ V (t + 1)))) at hfirst
  have hfirst' : mwNextJ 10 (B t) (U t)
      (word (sourceLeft P w y) (q + 1) (R ++ [x])) (V t) (C t) =
    U (t + 1) ++
      (word (middleLeft t P w y) q (capNext t (R ++ [x])) ++ V (t + 1)) := by
    simpa only [word, List.append_assoc] using hfirst
  have hjword : word (sourceLeft P w y) (q + 1) (R ++ [x]) =
      word (sourceLeft P w y) (q + 1) R ++ [x] := by
    simp only [word, List.append_assoc]
  have hjbound : ∀ v ∈ word (sourceLeft P w y) (q + 1) R ++ [x], v ≤ 18 := by
    simpa only [← hjword] using hJ
  have hmiddle := hfirst'
  rw [hjword] at hmiddle
  have hm := ((even_splice_iff t (word (sourceLeft P w y) (q + 1) R)
    (word (middleLeft t P w y) q (capNext t (R ++ [x]))) x ht hjbound).mp hmiddle).2
  have hwhole := (PairedPrefix.evenWhole_eq_middle t
    (word (sourceLeft P w y) (q + 1) R) x hjbound).trans hm
  have hJ1 : ∀ v ∈ word (middleLeft t P w y) q (capNext t (R ++ [x])), v ≤ 18 := by
    rw [← hwhole]
    exact PairedPrefix.evenWhole_bounded _ _
  have hop1 : lowCarry (t + 1) (middleLeft t P w y) +
      highCarry (t + 1) (capNext t (R ++ [x])) = 1 := by
    simpa only [middleLeft, sourceLeft, hd1, Nat.zero_add] using
      congrArg (fun z : Nat => z + 1) hc.2.1
  have ht1 : (t + 1) % 2 = 1 := by omega
  have hsecond := cap_odd_transport (t + 1) (middleLeft t P w y)
    (capNext t (R ++ [x])) q ht1 hJ1 hop1
  rw [hd1, hl1, hr1] at hsecond
  have hrestore : leftOdd (t + 1) (middleLeft t P w y) 1 ++ List.replicate q 9 =
      returnedLeft t P w ++ List.replicate (q + 1) 9 := by
    exact recharge_counter_identity t P w y q hP hw hy
  refine ⟨hfirst', ?_⟩
  simpa only [word, ← List.append_assoc, hrestore] using hsecond

#print axioms glued_pair
end V3NeutralChannel.Recharge
