import P196.DigitCarry.RunDynamics.CarrySwitch.DifferencePropagation
import P196.DigitCarry.RunDynamics.CarrySwitch.SeedBounds
import P196.DigitCarry.RunDynamics.CarrySwitch.ForwardCones

/-! Exact conditional finite-boundary composition. Original row equations,
carry tracks, final bounds, and modulus saturation remain explicit hypotheses.
The existing maximal-run definition is not copied or replaced. -/
namespace N152CarrySeparation.CarrySwitchFiniteBoundary
open N152CarrySeparation.CarrySwitchDifferencePropagation
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchForwardCones
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def concreteSeeds (low high : Nat → Nat → Nat)
    (width : Nat → Nat) (isF : Nat → Bool) (t : Nat) : List Nat :=
  differenceSeeds (transitionSupport (width t) (low t))
    (transitionSupport (width t) (high t)) (width t) (!(isF t))

private theorem nodup_length_le_cover (xs ys : List Nat)
    (hNodup : xs.Nodup) (hCover : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
      obtain ⟨hNot,hTail⟩ := List.nodup_cons.mp hNodup
      have ha : a ∈ ys := hCover a List.mem_cons_self
      have hRest : ∀ b, b ∈ xs → b ∈ ys.erase a := by
        intro b hb
        have hba : b ≠ a := by
          intro he
          subst b
          exact hNot hb
        exact (List.mem_erase_of_ne hba).mpr
          (hCover b (List.mem_cons_of_mem a hb))
      have hLength := ih (ys.erase a) hTail hRest
      have hErase := List.length_erase_of_mem ha
      have hPositive : 0 < ys.length := by
        cases ys with
        | nil => cases ha
        | cons b ys => simp
      simp only [List.length_cons]
      omega

/-- The filtered range counts each nonconstant internal boundary once.
The covering list may contain repeated or out-of-range entries. -/
theorem boundary_count_le_cover (q : Nat → Nat) (m : Nat) (cover : List Nat)
    (hCover : ∀ i, 1 ≤ i → i < m → q i ≠ q (i-1) → i ∈ cover) :
    (transitionSupport (m-1) q).length ≤ cover.length := by
  have hNodup : (transitionSupport (m-1) q).Nodup := by
    exact List.Pairwise.filter
      (fun j => decide (q j ≠ q (j+1)))
      (List.nodup_range (n := m-1))
  have hSubset : ∀ j, j ∈ transitionSupport (m-1) q →
      j ∈ cover.map (fun i => i-1) := by
    intro j hj
    obtain ⟨hjRange,hChange⟩ :=
      (transitionSupport_mem_iff (m-1) q j).mp hj
    have hNext : j+1 < m := by omega
    have hDifferent : q (j+1) ≠ q ((j+1)-1) := by
      simpa only [Nat.add_sub_cancel] using Ne.symm hChange
    have hCut := hCover (j+1) (by omega) hNext hDifferent
    exact List.mem_map.mpr ⟨j+1,hCut,by omega⟩
  have hLength := nodup_length_le_cover
    (transitionSupport (m-1) q) (cover.map (fun i => i-1)) hNodup hSubset
  simpa only [List.length_map] using hLength

/-- All seed obligations are supplied by the proved switch translations
and the two G-only birth indices. -/
theorem concrete_evolution (rows low high : Nat → Nat → Nat)
    (width : Nat → Nat) (isF : Nat → Bool) (modulus : Nat → Int) (K : Nat)
    (hRow : ∀ t, t < K →
      RowStep (rows t) (rows (t+1)) (low t) (high t)
        (width t) (width (t+1)) (isF t))
    (hZero : modulus 0 = 1)
    (hF : ∀ t, t < K → isF t = true → modulus (t+1) = 2*modulus t)
    (hG : ∀ t, t < K → isF t = false → modulus (t+1) = modulus t) :
    Evolution rows low high width isF modulus
      (concreteSeeds low high width isF) K := by
  refine ⟨hRow,hZero,hF,hG,?_,?_⟩
  · intro t ht j hj hSwitch
    exact (differenceSeeds_cover (width t) (low t) (high t) (!(isF t))).1
      j hj hSwitch
  · intro t ht hg
    have hGrowth : (!(isF t)) = true := congrArg Bool.not hg
    exact (differenceSeeds_cover (width t) (low t) (high t) (!(isF t))).2 hGrowth

/-- Conditional twelve-step boundary bound. No actual-orbit switch budget
or physical realization is asserted by this statement. -/
theorem twelve_step_boundary_count (rows low high : Nat → Nat → Nat)
    (width : Nat → Nat) (isF : Nat → Bool) (modulus : Nat → Int) (B : Nat)
    (hRow : ∀ t, t < 12 →
      RowStep (rows t) (rows (t+1)) (low t) (high t)
        (width t) (width (t+1)) (isF t))
    (hZero : modulus 0 = 1)
    (hF : ∀ t, t < 12 → isF t = true → modulus (t+1) = 2*modulus t)
    (hG : ∀ t, t < 12 → isF t = false → modulus (t+1) = modulus t)
    (hLow : ∀ t, t < 12 → (transitionSupport (width t) (low t)).length ≤ B)
    (hHigh : ∀ t, t < 12 → (transitionSupport (width t) (high t)).length ≤ B+1)
    (hBound : ∀ j, j < width 12 → rows 12 j ≤ 18)
    (h32 : (32 : Int) ∣ modulus 12) :
    (transitionSupport (width 12-1) (rows 12)).length ≤ 78*(6*B+5) ∧
    (∀ i, 1 ≤ i → i < width 12 →
      i ∉ cone (concreteSeeds low high width isF) 12 →
      rows 12 i = rows 12 (i-1)) := by
  classical
  have hData := concrete_evolution rows low high width isF modulus 12
    hRow hZero hF hG
  have hPropagation := bad_divisibility_support rows low high width isF
    modulus (concreteSeeds low high width isF) 12 hData
  have hSize : ∀ t, t < 12 →
      (concreteSeeds low high width isF t).length ≤ 6*B+5 := by
    intro t ht
    exact differenceSeeds_length_le
      (transitionSupport (width t) (low t))
      (transitionSupport (width t) (high t))
      (width t) B (!(isF t)) (hLow t ht) (hHigh t ht)
  obtain ⟨hCover,hLength⟩ := propagation_cover_twelve
    (concreteSeeds low high width isF)
    (badDivisibility rows width modulus) (6*B+5)
    hPropagation.1 hPropagation.2 hSize
  have hGood : ∀ i, 1 ≤ i → i < width 12 →
      i ∉ cone (concreteSeeds low high width isF) 12 →
      rows 12 i = rows 12 (i-1) := by
    intro i hi hiWidth hiOutside
    apply adjacent_equal_of_not_bad rows width modulus 12 i hi hiWidth hBound h32
    intro hBad
    exact hiOutside (hCover i hBad)
  have hNonconstant : ∀ i, 1 ≤ i → i < width 12 →
      rows 12 i ≠ rows 12 (i-1) →
      i ∈ cone (concreteSeeds low high width isF) 12 := by
    intro i hi hiWidth hDifferent
    by_cases hMem : i ∈ cone (concreteSeeds low high width isF) 12
    · exact hMem
    · exact False.elim (hDifferent (hGood i hi hiWidth hMem))
  have hCount := boundary_count_le_cover (rows 12) (width 12)
    (cone (concreteSeeds low high width isF) 12) hNonconstant
  exact ⟨Nat.le_trans hCount hLength,hGood⟩

end N152CarrySeparation.CarrySwitchFiniteBoundary

#print axioms N152CarrySeparation.CarrySwitchFiniteBoundary.boundary_count_le_cover
#print axioms N152CarrySeparation.CarrySwitchFiniteBoundary.concrete_evolution
#print axioms N152CarrySeparation.CarrySwitchFiniteBoundary.twelve_step_boundary_count
