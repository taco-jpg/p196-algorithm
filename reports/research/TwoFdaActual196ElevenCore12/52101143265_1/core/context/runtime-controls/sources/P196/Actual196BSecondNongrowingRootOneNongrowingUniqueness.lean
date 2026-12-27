import P196.Actual196BSecondNongrowingElevenAncestryCore

/-!
Nongrowing uniqueness for the saved root1 bit family.
The argument keeps both carry ports and excludes the sole interior ambiguity,
the emitted coefficient nine. The family head nine is handled at ports zero.

The actual consumer compares any supplied nongrowing witness with the SAME
canonical predecessor and retains all its forward coefficients and width.
No inverse queries or finite census are used. Strict compilation is pending.
-/
namespace Actual196BSecondNongrowingRootOneNongrowingUniqueness

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (carry a x) z := by
  cases h with
  | cons ha hz hy hv tail =>
      exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

/-- Away from emitted nine, a positive interior coefficient fixes both ports. -/
theorem nongrowing_inverse_unique (v a x y z : Nat)
    (hv : 1 ≤ v) (hV : v ≤ 17) (hne : v ≠ 9)
    (ha : a < 19) (hx : x < 2) (hz : z < 2)
    (hc : carry a z = y)
    (he : v = lowDigit a x + lowDigit a z) :
    a = 10*y+(v-x)/2 ∧ z = (v-x)%2 ∧ carry a x = y := by
  have ha9 : a ≠ 9 := by
    intro heq
    subst a
    have hx' : x = 0 ∨ x = 1 := by omega
    have hz' : z = 0 ∨ z = 1 := by omega
    rcases hx' with rfl | rfl <;>
      rcases hz' with rfl | rfl <;>
      simp only [SevenColumn.carry, SevenColumn.lowDigit] at * <;> omega
  by_cases hsmall : a < 9
  · simp only [SevenColumn.carry, SevenColumn.lowDigit] at *
    refine ⟨?_,?_,?_⟩ <;> omega
  · have hlarge : 10 ≤ a := by omega
    simp only [SevenColumn.carry, SevenColumn.lowDigit] at *
    refine ⟨?_,?_,?_⟩ <;> omega

/-- The complete nongrowing source list is unique for an interior word. -/
theorem interior_nongrowing_unique (p : List Nat) :
    ∀ (s1 s2 : List Nat) (x y : Nat),
      (∀ v, v ∈ p → 1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9) →
      x < 2 → y < 2 →
      NoOverflow p s1 x y → NoOverflow p s2 x y → s1 = s2 := by
  induction p with
  | nil =>
      intro s1 s2 x y _hp _hx _hy h1 h2
      cases h1
      cases h2
      rfl
  | cons v p ih =>
      intro s1 s2 x y hp hx hy h1 h2
      obtain ⟨a,z,r1,hs1,ha,hz,hc1,he1,tail1⟩ := nongrowing_uncons h1
      obtain ⟨b,w,r2,hs2,hb,hw,hc2,he2,tail2⟩ := nongrowing_uncons h2
      have hv : 1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := hp v (by simp)
      have htail : ∀ u, u ∈ p → 1 ≤ u ∧ u ≤ 17 ∧ u ≠ 9 := by
        intro u hu
        exact hp u (by simp only [List.mem_cons]; exact Or.inr hu)
      obtain ⟨heqa,heqz,hlow1⟩ :=
        nongrowing_inverse_unique v a x y z hv.1 hv.2.1 hv.2.2 ha hx hz hc1 he1
      obtain ⟨heqb,heqw,hlow2⟩ :=
        nongrowing_inverse_unique v b x y w hv.1 hv.2.1 hv.2.2 hb hx hw hc2 he2
      have hab : a = b := heqa.trans heqb.symm
      have hzw : z = w := heqz.trans heqw.symm
      rw [hlow1] at tail1
      rw [hlow2,← hzw] at tail2
      have hr := ih r1 r2 y z htail hy hz tail1 tail2
      rw [hs1,hs2,hab,hr]

/-- At the actual initial zero ports, the head nine has a unique source four. -/
theorem nine_zero_ports (a z : Nat)
    (_ha : a < 19) (hz : z < 2)
    (hc : carry a z = 0)
    (he : 9 = lowDigit a 0 + lowDigit a z) :
    a = 4 ∧ z = 1 ∧ carry a 0 = 0 := by
  simp only [SevenColumn.carry, SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

/-- All nongrowing predecessors of the existing family agree as full words. -/
theorem family_nongrowing_unique
    (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat) (s1 s2 : List Nat)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1)
    (h1 : NoOverflow
      [9,14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10] s1 0 0)
    (h2word : NoOverflow
      [9,14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10] s2 0 0) :
    s1 = s2 := by
  obtain ⟨a,z,r1,hs1,ha,hz,hc1,he1,tail1⟩ := nongrowing_uncons h1
  obtain ⟨b,w,r2,hs2,hb,hw,hc2,he2,tail2⟩ := nongrowing_uncons h2word
  obtain ⟨heqa,heqz,hlow1⟩ := nine_zero_ports a z ha hz hc1 he1
  obtain ⟨heqb,heqw,hlow2⟩ := nine_zero_ports b w hb hw hc2 he2
  rw [hlow1,heqz] at tail1
  rw [hlow2,heqw] at tail2
  have hsafety : ∀ v, v ∈
      [14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_,?_,?_⟩ <;> omega
  have hr := interior_nongrowing_unique _ r1 r2 0 1 hsafety
    (by decide) (by decide) tail1 tail2
  rw [hs1,hs2,heqa,heqb,hr]

private theorem prefix_eleven (q : Nat → Nat) :
    wordPrefix q 11 = [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9,q 10] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- Every local nongrowing witness matches the same actual predecessor. -/
theorem actual_family_nongrowing_uniqueness
    (t L b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat)
    (d : Nat → Nat)
    (ht : 0 < t) (hL : 12 ≤ L)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11 =
      [9,14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      (DecimalDigits.carry (columnSum e K) K = 0 →
        ∀ s, NoOverflow
          [9,14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
            8+9*b7,1+9*b8,8+9*b9,1+9*b10] s 0 0 →
          wordPrefix (columnSum e K) 11 = s) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 11 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have himage : wordPrefix (nextColumns q K) 11 =
      wordPrefix (columnSum d L) 11 := by
    rw [prefix_eleven,prefix_eleven,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega),
      hcols 4 (by omega),hcols 5 (by omega),
      hcols 6 (by omega),hcols 7 (by omega),
      hcols 8 (by omega),hcols 9 (by omega),hcols 10 (by omega)]
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  intro ho s hchosen
  change DecimalDigits.carry q K = 0 at ho
  have hactual := actual_noOverflow q K 0 11 ha (by omega) ho
  simp only [Nat.sub_zero] at hactual
  rw [ho] at hactual
  change NoOverflow (wordPrefix (nextColumns q K) 11) (wordPrefix q 11) 0 0
    at hactual
  rw [himage,hp] at hactual
  exact family_nongrowing_unique b2 b3 b4 b5 b6 b7 b8 b9 b10
    (wordPrefix q 11) s h2 h3 h4 h5 h6 h7 h8 h9 h10 hactual hchosen

#print axioms actual_family_nongrowing_uniqueness

end Actual196BSecondNongrowingRootOneNongrowingUniqueness
