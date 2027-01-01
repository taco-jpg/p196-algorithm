import P196.DigitCarry.RunDynamics.CarrySwitch.Balance

/-!
Exact finite prefix counts for the original list carry scan.
Every interval keeps the carry exiting its actual preceding prefix.
The reflected count is reindexed in the outward folded order, including
empty halves. The center remains explicit in the conditional budget.
No uniform switch bound on an orbit or temporal frame is asserted.
SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchPrefixSum
open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.CarrySwitchBalance

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem sum_range_reindex (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum =
      ((List.range n).map (fun i => f (n - 1 - i))).sum := by
  have hPerm :
      (((List.range n).map f).reverse).foldr (fun x y : Nat => x + y) 0 =
        ((List.range n).map f).foldr (fun x y : Nat => x + y) 0 :=
    (List.reverse_perm ((List.range n).map f)).foldr_eq'
      (fun x _ y _ z => by omega) 0
  have hReverse : (List.range n).reverse =
      (List.range n).map (fun i => n - 1 - i) := by
    simpa only [List.range_eq_range', Nat.zero_add] using
      (List.reverse_range' (s := 0) (n := n))
  have hSum : ((List.range n).reverse.map f).sum =
      ((List.range n).map f).sum := by
    simpa only [List.sum, List.map_reverse] using hPerm
  simpa only [hReverse, List.map_map, Function.comp_def] using hSum.symm

/-- The recursive switch count equals the sum of its actual prefix transitions.
No coefficient bound or carry-bit restriction is needed for this identity. -/
theorem carrySwitches_eq_prefix_sum (A : List Nat) (c : Nat) :
    carrySwitches A c =
      ((List.range A.length).map (fun j =>
        changeBit (exitCarry (A.take j) c)
          (exitCarry (A.take (j + 1)) c))).sum := by
  induction A generalizing c with
  | nil => rfl
  | cons x A ih =>
      simpa only [carrySwitches, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        List.take_zero, List.take_succ_cons, exitCarry] using
        congrArg (fun n : Nat => changeBit c ((x + c) / 10) + n)
          (ih ((x + c) / 10))

/-- An indexed interval uses the carry after the same actual preceding prefix.
The length hypothesis only specifies an untruncated interval. -/
theorem carrySwitches_interval_eq_prefix_sum (A : List Nat)
    (c a n : Nat) (hLength : a + n ≤ A.length) :
    carrySwitches ((A.drop a).take n) (exitCarry (A.take a) c) =
      ((List.range n).map (fun j =>
        changeBit (exitCarry (A.take (a + j)) c)
          (exitCarry (A.take (a + j + 1)) c))).sum := by
  have hn : n ≤ (A.drop a).length := by
    rw [List.length_drop]
    omega
  have hLen : ((A.drop a).take n).length = n :=
    List.length_take_of_le hn
  have hExit (k : Nat) :
      exitCarry ((A.drop a).take k) (exitCarry (A.take a) c) =
        exitCarry (A.take (a + k)) c := by
    rw [List.take_add, exit_append]
  rw [carrySwitches_eq_prefix_sum, hLen]
  apply congrArg (fun xs : List Nat => xs.sum)
  apply List.map_congr_left
  intro j hj
  have hjn : j < n := List.mem_range.mp hj
  have hjle : j ≤ n := by omega
  have hjNext : j + 1 ≤ n := by omega
  simp only [List.take_take, Nat.min_eq_left hjle,
    Nat.min_eq_left hjNext, hExit, Nat.add_assoc]

/-- The center-out reflected scan is the outward high-track count.
At outward index i the compared carries have consumed length-i and
length-(i+1) reflected cells. The reindexing is length-1-i. -/
theorem carrySwitches_reverse_eq_outward_sum (A : List Nat) (h : Nat) :
    carrySwitches A.reverse h =
      ((List.range A.length).map (fun i =>
        changeBit (exitCarry (A.reverse.take (A.length - i)) h)
          (exitCarry (A.reverse.take (A.length - (i + 1))) h))).sum := by
  rw [carrySwitches_eq_prefix_sum, List.length_reverse, sum_range_reindex]
  apply congrArg (fun xs : List Nat => xs.sum)
  apply List.map_congr_left
  intro i hi
  have hiLength : i < A.length := List.mem_range.mp hi
  have hLow : A.length - 1 - i = A.length - (i + 1) := by omega
  have hHigh : A.length - (i + 1) + 1 = A.length - i := by omega
  have hSwap (x y : Nat) : changeBit x y = changeBit y x := by
    by_cases he : x = y
    · rw [he]
    · have hne : y ≠ x := fun e => he e.symm
      simp only [changeBit, if_neg he, if_neg hne]
  simpa only [hLow, hHigh] using
    hSwap (exitCarry (A.reverse.take (A.length - (i + 1))) h)
      (exitCarry (A.reverse.take (A.length - i)) h)

/-- The existing symmetric-word budget stated in literal indexed counts.
The high inlet is the exit through the same low half and center word.
The sum counts the two halves; it does not add internal center transitions. -/
theorem symmetric_word_indexed_budget (A center : List Nat) (B : Nat)
    (hA : ∀ x ∈ A, x ≤ 18) (hCenter : ∀ x ∈ center, x ≤ 18)
    (hLow : ((List.range A.length).map (fun j =>
      changeBit (exitCarry (A.take j) 0)
        (exitCarry (A.take (j + 1)) 0))).sum ≤ B) :
    let h := exitCarry (A ++ center) 0
    let low := ((List.range A.length).map (fun j =>
      changeBit (exitCarry (A.take j) 0)
        (exitCarry (A.take (j + 1)) 0))).sum
    let high := ((List.range A.length).map (fun i =>
      changeBit (exitCarry (A.reverse.take (A.length - i)) h)
        (exitCarry (A.reverse.take (A.length - (i + 1))) h))).sum
    exitCarry (A ++ center ++ A.reverse) 0 = exitCarry A.reverse h ∧
    low + changeBit (exitCarry A 0) h =
      high + changeBit (exitCarry A.reverse h) 0 ∧
    high ≤ B + 1 ∧ low + high ≤ 2 * B + 1 := by
  have hCount : carrySwitches A 0 ≤ B := by
    rw [carrySwitches_eq_prefix_sum]
    exact hLow
  have hBudget := symmetric_word_switch_budget A center B hA hCenter hCount
  have hForward := carrySwitches_eq_prefix_sum A 0
  have hBackward := carrySwitches_reverse_eq_outward_sum A
    (exitCarry (A ++ center) 0)
  dsimp only at hBudget ⊢
  rw [hForward, hBackward] at hBudget
  exact hBudget

end N152CarrySeparation.CarrySwitchPrefixSum

#print axioms N152CarrySeparation.CarrySwitchPrefixSum.carrySwitches_eq_prefix_sum
#print axioms N152CarrySeparation.CarrySwitchPrefixSum.carrySwitches_interval_eq_prefix_sum
#print axioms N152CarrySeparation.CarrySwitchPrefixSum.carrySwitches_reverse_eq_outward_sum
#print axioms N152CarrySeparation.CarrySwitchPrefixSum.symmetric_word_indexed_budget
