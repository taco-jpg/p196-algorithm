import P196.DigitCarry.Centres.CompanionRuns.Local

namespace PaperCompanionRuns

open DecimalDigits FoldedDecimal PaperLowCenters RunAncestry

theorem run_entry_iff (q : Nat → Nat) (L s a i : Nat) (ha : Admissible L q)
    (hr : Run q L s a) (hn : s≠9) (hi : a≤i) (hj : i<L-a) :
    carry q i=kap s ↔ i=a → carry q a=kap s := by
  by_cases he : i=a
  · subst i; simp
  · have h := run_carry q L s a i ha hr hn (by omega) (by omega)
    exact ⟨fun _ hia => False.elim (he hia),fun _ => h⟩

theorem inside_no_overflow_iff (q : Nat → Nat) (L s a i : Nat)
    (ha : Admissible L q) (hr : Run q L s a) (hn : s≠9)
    (hov : carry q L=0) (hi : a≤i) (hj : i<L-a) :
    nextColumns q L i=F s ↔ carry q a=kap s ∨ (a<i ∧ i<L-a-1) := by
  have hsize := hr.1
  have hsymi : a≤L-1-i := by omega
  have hsymj : L-1-i<L-a := by omega
  have hs := ha.2.2.1 i (by omega)
  have hq := hr.2.1 i hi hj
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hh := carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
  rw [next_no_overflow q L i ha hov (by omega),hq,
    reset_pair_iff s _ _ (by omega) hn hl hh,
    run_entry_iff q L s a i ha hr hn hi hj,
    run_entry_iff q L s a (L-1-i) ha hr hn hsymi hsymj]
  omega

theorem no_overflow_boundary (q : Nat → Nat) (L s a : Nat)
    (ha : Admissible L q) (hr : Run q L s a) (hn : s≠9)
    (hov : carry q L=0) (hm : carry q a=kap s) (ha0 : 0<a) :
    nextColumns q L (a-1) ≠ F s := by
  have hsize := hr.1
  have hs := ha.2.2.1 a (by omega)
  have hq := hr.2.1 a (by omega) (by omega)
  have ht := ha.2.2.1 (a-1) (by omega)
  have hu := carry_bounded q L ha.2.2.1 (a-1) (by omega)
  have hd := carry_pred q a ha0
  rw [hm] at hd
  have hhigh := run_carry q L s a (L-a) ha hr hn (by omega) (by omega)
  rw [next_no_overflow q L (a-1) ha hov (by omega),
    show L-1-(a-1)=L-a by omega,hhigh]
  exact outside_no_overflow s _ _ (by omega) hn ht hu hd.symm
    (hr.2.2.resolve_left (by omega))

/-- Exact equation (3), including singleton and two-cell disappearance.
The target denotes the actual maximal centered run, with its own symbol F(s). -/
theorem no_overflow_exact (q : Nat → Nat) (L s a : Nat)
    (ha : Admissible L q) (hr : Run q L s a) (hn : s≠9)
    (hov : carry q L=0) :
    Length (nextColumns q L) (nextWidth q L) (F s)
      (if carry q a=kap s then L-2*a else L-2*a-2) := by
  have hsize := hr.1
  have hw : nextWidth q L=L := by simp [nextWidth,hov]
  rw [hw]
  by_cases hm : carry q a=kap s
  · simp only [hm,if_true]
    apply run_length
    refine ⟨hsize,?_,?_⟩
    · intro i hi hj
      exact (inside_no_overflow_iff q L s a i ha hr hn hov hi hj).mpr (Or.inl hm)
    · by_cases ha0 : a=0
      · exact Or.inl ha0
      · exact Or.inr (no_overflow_boundary q L s a ha hr hn hov hm (by omega))
  · simp only [hm,if_false]
    by_cases hsmall : L-2*a≤2
    · have hz : L-2*a-2=0 := by omega
      rw [hz]
      simp only [Length,if_true]
      intro hc
      have hmem := (inside_no_overflow_iff q L s a ((L-1)/2) ha hr hn hov
        (by omega) (by omega)).mp hc
      omega
    · have he : L-2*a-2=L-2*(a+1) := by omega
      rw [he]
      apply run_length
      refine ⟨by omega,?_,Or.inr ?_⟩
      · intro i hi hj
        exact (inside_no_overflow_iff q L s a i ha hr hn hov
          (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
      · simp only [Nat.add_sub_cancel]
        intro h
        have hc := (inside_no_overflow_iff q L s a a ha hr hn hov
          (by omega) (by omega)).mp h
        omega

end PaperCompanionRuns
