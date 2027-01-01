import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! An actual carry obstruction for a shifted zero-prefix word.
The entire source and output prefixes remain present. -/
namespace UniformCapLeftTailDynamics.ShiftedZeroPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def word (P : List Nat) (p : Nat) : List Nat :=
  List.zipWith (· + ·) (digits P 0 ++ [0])
    (p :: (digits P.reverse 0).reverse)

/-- Source exit one forces output exit zero, at arbitrary prefix width.
The leading output border is arbitrary; its contribution is retained in
the explicitly bounded full output word. -/
theorem source_one_target_zero (P : List Nat) (p : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hone : exitCarry P 0 = 1)
    (hB : ∀ x ∈ word P p, x ≤ 18) :
    exitCarry (word P p) 0 = 0 := by
  have aux : ∀ (R : List Nat) (p : Nat),
      (∀ x ∈ R.reverse, x ≤ 18) →
      exitCarry R.reverse 0 = 1 →
      (∀ x ∈ word R.reverse p, x ≤ 18) →
      exitCarry (word R.reverse p) 0 = 0 := by
    intro R
    induction R with
    | nil =>
      intro p hb ho hW
      simp [exitCarry] at ho
    | cons x R ih =>
      intro p hb ho hW
      simp only [List.reverse_cons] at hb ho hW ⊢
      have hR : ∀ y ∈ R.reverse, y ≤ 18 := by
        intro y hy
        exact hb y (List.mem_append_left _ hy)
      have hx : x ≤ 18 := hb x (by simp)
      let c := exitCarry R.reverse 0
      have hc : c ≤ 1 := exit_bound R.reverse 0 (by decide) hR
      have hxc : (x+c)/10 = 1 := by
        simpa only [exit_append,exitCarry] using ho
      have hx9 : 9 ≤ x := by omega
      have hlow : digits (R.reverse ++ [x]) 0 =
          digits R.reverse 0 ++ [(x+c)%10] := by
        rw [digits_append]
        rfl
      by_cases hn : x = 9
      · subst x
        have hc1 : c = 1 := by omega
        have hm : (9+c)%10 = 0 := by omega
        have hhigh : digits (R.reverse ++ [9]).reverse 0 =
            9 :: digits R 0 := by
          simp [List.reverse_append,digits]
        have hw : word (R.reverse ++ [9]) p =
            word R.reverse p ++ [9] := by
          unfold word
          rw [hlow,hhigh,hm]
          simp only [List.reverse_cons,List.reverse_reverse]
          have hlen : (digits R.reverse 0 ++ [0]).length =
              (p :: (digits R 0).reverse).length := by
            simp [digits_length]
          have hzip := List.zipWith_append (f := fun a b : Nat => a+b)
            (l₁' := [0]) (l₂' := [9]) hlen
          simpa [List.cons_append,List.append_assoc] using hzip
        have hshort : ∀ y ∈ word R.reverse p, y ≤ 18 := by
          intro y hy
          exact hW y (by rw [hw]; exact List.mem_append_left _ hy)
        have hi := ih p hR hc1 hshort
        rw [hw,exit_append,hi]
        rfl
      · have hx10 : 10 ≤ x := by omega
        have hd : x/10 = 1 := by omega
        have hm : x%10 ≤ 8 := by omega
        have hhigh : digits (R.reverse ++ [x]).reverse 0 =
            (x%10) :: digits R 1 := by
          simp [List.reverse_append,digits,hd]
        let C := List.zipWith (· + ·)
          (digits R.reverse 0 ++ [(x+c)%10])
          (p :: (digits R 1).reverse)
        have hw : word (R.reverse ++ [x]) p = C ++ [x%10] := by
          unfold word
          rw [hlow,hhigh]
          simp only [List.reverse_cons]
          have hlen : (digits R.reverse 0 ++ [(x+c)%10]).length =
              (p :: (digits R 1).reverse).length := by
            simp [digits_length]
          have hzip := List.zipWith_append (f := fun a b : Nat => a+b)
            (l₁' := [0]) (l₂' := [x%10]) hlen
          simpa [C,List.cons_append,List.append_assoc] using hzip
        have hC : ∀ y ∈ C, y ≤ 18 := by
          intro y hy
          exact hW y (by rw [hw]; exact List.mem_append_left _ hy)
        have he : exitCarry C 0 ≤ 1 := exit_bound C 0 (by decide) hC
        rw [hw,exit_append]
        change (x%10 + exitCarry C 0)/10 = 0
        omega
  simpa only [List.reverse_reverse] using
    aux P.reverse p
      (by simpa only [List.reverse_reverse] using hP)
      (by simpa only [List.reverse_reverse] using hone)
      (by simpa only [List.reverse_reverse] using hB)

#print axioms source_one_target_zero
end UniformCapLeftTailDynamics.ShiftedZeroPrefix
