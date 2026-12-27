import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
One growing edge followed by two nongrowing edges forces the sixth output.
All coefficients and reflected carries belong to the same finite rows.
The caller derives the two low carries from its retained prefixes.
No center, marked index, or occurrence in orbit196 is assumed.
-/
namespace P196.Direct196Nongrowth.OlderBranchSixthEighteen
open DecimalDigits FoldedDecimal DecimalZeroGap

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowing_pair
    (q : Nat → Nat) (L i : Nat) (hNG : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hNG, if_pos rfl, columnSum, reflected, backOutput]

private theorem growing_fifth_pair
    (q : Nat → Nat) (N : Nat) (hN : 6 ≤ N) (hG : carry q N = 1) :
    nextColumns q N 5 = output q 5 + backOutput q N 4 := by
  have hnz : carry q N ≠ 0 := by omega
  have h5 : 5 < N := by omega
  have hmirror : N-5 < N := by omega
  have hindex : N-5 = N-1-4 := by omega
  rw [nextColumns, if_neg hnz, columnSum, reflected]
  simp only [Nat.add_sub_cancel, extended, if_pos h5, if_pos hmirror,
    backOutput, hindex]

theorem two_nongrowing_after_growth_sixth_eighteen
    (m k j : Nat → Nat) (N : Nat)
    (hm : Admissible N m)
    (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j)
    (hN : 6 ≤ N)
    (hmG : carry m N = 1)
    (hkNG : carry k (N+1) = 0)
    (hjNG : carry j (N+1) = 0)
    (hmk : ∀ i, i < N+1 → nextColumns m N i = k i)
    (hkj : ∀ i, i < N+1 → nextColumns k (N+1) i = j i)
    (hm4 : m 4 = 6 ∨ m 4 = 15)
    (hk4 : k 4 = 11)
    (hj4 : j 4 = 3)
    (hck4 : carry k 4 = 1)
    (hcj4 : carry j 4 = 0)
    (hH4 : nextColumns j (N+1) 4 = 6) :
    nextColumns j (N+1) 5 = 18 := by
  have ej4 := column_equation j 4
  have ebj4 := back_column_equation j (N+1) 4 hj.2.2.2.1 (by omega)
  have oj4 := output_bounded j 4
  have obj4 : backOutput j (N+1) 4 ≤ 9 :=
    output_bounded j ((N+1)-1-4)
  have ej5 := column_equation j 5
  have ebj5 := back_column_equation j (N+1) 5 hj.2.2.2.1 (by omega)
  have oj5 := output_bounded j 5
  have obj5 : backOutput j (N+1) 5 ≤ 9 :=
    output_bounded j ((N+1)-1-5)
  have ek4 := column_equation k 4
  have ebk4 := back_column_equation k (N+1) 4 hk.2.2.2.1 (by omega)
  have ok4 := output_bounded k 4
  have obk4 : backOutput k (N+1) 4 ≤ 9 :=
    output_bounded k ((N+1)-1-4)
  have ek5 := column_equation k 5
  have ebk5 := back_column_equation k (N+1) 5 hk.2.2.2.1 (by omega)
  have ok5 := output_bounded k 5
  have obk5 : backOutput k (N+1) 5 ≤ 9 :=
    output_bounded k ((N+1)-1-5)
  have ebm4 := back_column_equation m N 4 hm.2.2.2.1 (by omega)
  have obm4 : backOutput m N 4 ≤ 9 := output_bounded m (N-1-4)
  simp only [Nat.reduceAdd] at ej4 ebj4 ej5 ebj5 ek4 ebk4 ek5 ebk5 ebm4
  have bj4 := backCarry_bounded j (N+1) 4 hj.2.2.1
  have bj5 := backCarry_bounded j (N+1) 5 hj.2.2.1
  have bj6 := backCarry_bounded j (N+1) 6 hj.2.2.1
  have bk4 := backCarry_bounded k (N+1) 4 hk.2.2.1
  have bk5 := backCarry_bounded k (N+1) 5 hk.2.2.1
  have bk6 := backCarry_bounded k (N+1) 6 hk.2.2.1
  have bm4 := backCarry_bounded m N 4 hm.2.2.1
  have bm5 := backCarry_bounded m N 5 hm.2.2.1
  have hJ4pair : j 4 = output k 4 + backOutput k (N+1) 4 := by
    rw [← hkj 4 (by omega)]
    exact nongrowing_pair k (N+1) 4 hkNG
  have hJ5pair : j 5 = output k 5 + backOutput k (N+1) 5 := by
    rw [← hkj 5 (by omega)]
    exact nongrowing_pair k (N+1) 5 hkNG
  have hH4pair : output j 4 + backOutput j (N+1) 4 = 6 := by
    rw [← nongrowing_pair j (N+1) 4 hjNG]
    exact hH4
  have hK5pair : k 5 = output m 5 + backOutput m N 4 := by
    rw [← hmk 5 (by omega)]
    exact growing_fifth_pair m N hN hmG
  have hcj5 : carry j 5 = 0 := by omega
  have hck5 : carry k 5 = 1 := by omega
  have hbj5 : backCarry j (N+1) 5 = 0 := by omega
  have hbk5 : backCarry k (N+1) 5 = 0 := by omega
  have hj5le : j 5 ≤ 9 := by omega
  have hk5le : k 5 ≤ 9 := by omega
  have hbmLower : 5 ≤ backOutput m N 4 := by
    rcases hm4 with hm4 | hm4 <;> omega
  have hk5Lower : 5 ≤ k 5 := by omega
  have hk5nine : k 5 = 9 := by omega
  have hj5nine : j 5 = 9 := by omega
  have hoj5 : output j 5 = 9 := by omega
  have hobj5 : backOutput j (N+1) 5 = 9 := by omega
  rw [nongrowing_pair j (N+1) 5 hjNG, hoj5, hobj5]

end P196.Direct196Nongrowth.OlderBranchSixthEighteen
