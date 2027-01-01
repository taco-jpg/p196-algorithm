import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse

/-! A positive carry invariant for a shifted nine-prefix word.
The high scan has inlet one; the entire bounded output prefix is retained. -/
namespace UniformCapLeftTailDynamics.ShiftedNinePrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def word (P : List Nat) (p : Nat) : List Nat :=
  List.zipWith (·+·) (digits P 0++[9])
    (p::(digits P.reverse 1).reverse)

theorem source_zero_target_one (P : List Nat) (p : Nat)
    (hP : ∀ x∈P,x≤18) (hzero : exitCarry P 0=0)
    (hB : ∀ x∈word P p,x≤18) :
    exitCarry (word P p) 1=1 := by
  have aux : ∀ (R : List Nat) (p : Nat),
      (∀ x∈R.reverse,x≤18) →
      exitCarry R.reverse 0=0 →
      (∀ x∈word R.reverse p,x≤18) →
      exitCarry (word R.reverse p) 1=1 := by
    intro R
    induction R with
    | nil =>
      intro p hb ho hW
      have hp : 9+p≤18 := hW (9+p) (by simp [word,digits])
      change (9+p+1)/10=1
      omega
    | cons x R ih =>
      intro p hb ho hW
      simp only [List.reverse_cons] at hb ho hW ⊢
      have hR : ∀ y∈R.reverse,y≤18 := by
        intro y hy
        exact hb y (List.mem_append_left _ hy)
      let c := exitCarry R.reverse 0
      have hc : c≤1 := exit_bound R.reverse 0 (by decide) hR
      have hxc : (x+c)/10=0 := by
        simpa only [exit_append,exitCarry] using ho
      have hx9 : x≤9 := by omega
      have hlow : digits (R.reverse++[x]) 0 =
          digits R.reverse 0++[(x+c)%10] := by
        rw [digits_append]
        rfl
      by_cases hn : x=9
      · subst x
        have hc0 : c=0 := by omega
        have hm : (9+c)%10=9 := by omega
        have hhigh : digits (R.reverse++[9]).reverse 1 =
            0::digits R 1 := by
          simp [List.reverse_append,digits]
        have hw : word (R.reverse++[9]) p=word R.reverse p++[9] := by
          unfold word
          rw [hlow,hhigh,hm]
          simp only [List.reverse_cons,List.reverse_reverse]
          have hlen : (digits R.reverse 0++[9]).length =
              (p::(digits R 1).reverse).length := by
            simp [digits_length]
          have hzip := List.zipWith_append (f := fun a b : Nat => a+b)
            (l₁' := [9]) (l₂' := [0]) hlen
          simpa [List.cons_append,List.append_assoc] using hzip
        have hshort : ∀ y∈word R.reverse p,y≤18 := by
          intro y hy
          exact hW y (by rw [hw]; exact List.mem_append_left _ hy)
        have hi := ih p hR hc0 hshort
        rw [hw,exit_append,hi]
        rfl
      · have hx8 : x≤8 := by omega
        have hd : (x+1)/10=0 := Nat.div_eq_of_lt (by omega)
        have hm : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
        have hhigh : digits (R.reverse++[x]).reverse 1 =
            (x+1)::digits R 0 := by
          simp [List.reverse_append,digits,hd,hm]
        let C := List.zipWith (·+·)
          (digits R.reverse 0++[(x+c)%10])
          (p::(digits R 0).reverse)
        have hsum : 9+(x+1)=10+x := by omega
        have hw : word (R.reverse++[x]) p=C++[10+x] := by
          unfold word
          rw [hlow,hhigh]
          simp only [List.reverse_cons]
          have hlen : (digits R.reverse 0++[(x+c)%10]).length =
              (p::(digits R 0).reverse).length := by
            simp [digits_length]
          have hzip := List.zipWith_append (f := fun a b : Nat => a+b)
            (l₁' := [9]) (l₂' := [x+1]) hlen
          simpa [C,List.cons_append,List.append_assoc,hsum] using hzip
        have hC : ∀ y∈C,y≤18 := by
          intro y hy
          exact hW y (by rw [hw]; exact List.mem_append_left _ hy)
        have he : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
        rw [hw,exit_append]
        change (10+x+exitCarry C 1)/10=1
        omega
  simpa only [List.reverse_reverse] using
    aux P.reverse p
      (by simpa only [List.reverse_reverse] using hP)
      (by simpa only [List.reverse_reverse] using hzero)
      (by simpa only [List.reverse_reverse] using hB)

#print axioms source_zero_target_one
end UniformCapLeftTailDynamics.ShiftedNinePrefix
