import P196.Boundaries.Seam76.ResetEntryLimits.TailScalar

namespace N76FlexibleCaps.Reset9Ancestry
open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-! Actual shifted normalization at the phase6 left cut. The left coefficient
is 1 plus the actual high exit. No independent carry bits are introduced. -/

def ninePrefix (P : List Nat) : List Nat :=
  List.zipWith (· + ·) ((norm 10 P 0).1 ++ [9])
    ((1 + (norm 10 P.reverse 1).2) :: (norm 10 P.reverse 1).1.reverse)

/-- An arbitrarily long terminal source-nine run cannot erase the carry in
this actual shifted prefix. The whole source prefix has low exit0. -/
theorem nine_prefix_positive (P : List Nat) (hP : ∀ x ∈ P, x ≤ 18)
    (hzero : (norm 10 P 0).2 = 0) :
    0 < (norm 10 (ninePrefix P) 0).2 := by
  have aux : ∀ R : List Nat, (∀ x ∈ R.reverse, x ≤ 18) →
      (norm 10 R.reverse 0).2 = 0 →
      0 < (norm 10 (ninePrefix R.reverse) 0).2 := by
    intro R
    induction R with
    | nil =>
      intro _ _
      simp [ninePrefix,norm]
    | cons x R ih =>
      intro hb hz
      simp only [List.reverse_cons] at hb hz ⊢
      have hR : ∀ y ∈ R.reverse, y ≤ 18 := by
        intro y hy
        exact hb y (List.mem_append_left _ hy)
      have hx : x ≤ 18 := hb x (by simp)
      let c := (norm 10 R.reverse 0).2
      have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) R.reverse 0 hR (by decide)
      have hxc : (x+c)/10=0 := by
        simpa [norm_append,norm,c] using hz
      have hxm : (x+c)%10=x+c := by omega
      have hx9 : x ≤ 9 := by omega
      have hlow : norm 10 (R.reverse ++ [x]) 0 =
          ((norm 10 R.reverse 0).1 ++ [x+c],0) := by
        rw [norm_append]
        change ((norm 10 R.reverse 0).1 ++ [(x+c)%10],(x+c)/10)=_
        rw [hxc,hxm]
      by_cases hn : x=9
      · subst x
        have hc0 : c=0 := by omega
        have hhigh : norm 10 (R.reverse ++ [9]).reverse 1 =
            (0 :: (norm 10 R 1).1,(norm 10 R 1).2) := by
          simp [List.reverse_append,norm]
        have hw : ninePrefix (R.reverse ++ [9])=ninePrefix R.reverse ++ [9] := by
          unfold ninePrefix
          rw [hlow,hhigh]
          simp only [hc0,Nat.add_zero,Prod.fst,Prod.snd,List.reverse_cons,
            List.reverse_reverse]
          have hlen : ((norm 10 R.reverse 0).1 ++ [9]).length =
              ((1+(norm 10 R 1).2) :: (norm 10 R 1).1.reverse).length := by
            simp [norm_length]
          have hzip := List.zipWith_append (f := fun a b : Nat => a+b)
            (l₁' := [9]) (l₂' := [0]) hlen
          simpa [List.cons_append,List.append_assoc] using hzip
        have hi := ih hR hc0
        rw [hw,norm_append]
        change 0 < (9+(norm 10 (ninePrefix R.reverse) 0).2)/10
        omega
      · have hx8 : x ≤ 8 := by omega
        have hd : (x+1)/10=0 := by omega
        have hm : (x+1)%10=x+1 := by omega
        have hhigh : norm 10 (R.reverse ++ [x]).reverse 1 =
            ((x+1) :: (norm 10 R 0).1,(norm 10 R 0).2) := by
          simp [List.reverse_append,norm,hd,hm]
        let C := List.zipWith (· + ·) ((norm 10 R.reverse 0).1 ++ [x+c])
          ((1+(norm 10 R 0).2) :: (norm 10 R 0).1.reverse)
        have hw : ninePrefix (R.reverse ++ [x])=C ++ [x+10] := by
          unfold ninePrefix
          rw [hlow,hhigh]
          simp only [Prod.fst,Prod.snd,List.reverse_cons]
          have hlen : ((norm 10 R.reverse 0).1 ++ [x+c]).length =
              ((1+(norm 10 R 0).2) :: (norm 10 R 0).1.reverse).length := by
            simp [norm_length]
          have hzip := List.zipWith_append (f := fun a b : Nat => a+b)
            (l₁' := [9]) (l₂' := [x+1]) hlen
          simpa [C,List.cons_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,
            Nat.add_left_comm] using hzip
        rw [hw,norm_append]
        change 0 < (x+10+(norm 10 C 0).2)/10
        omega
  simpa only [List.reverse_reverse] using aux P.reverse
    (by simpa only [List.reverse_reverse] using hP)
    (by simpa only [List.reverse_reverse] using hzero)

#print axioms nine_prefix_positive
end N76FlexibleCaps.Reset9Ancestry
