private theorem growing_one_outer_ten
    (e u : Nat → Nat) (E L : Nat)
    (he : Admissible E e) (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ k, k<L → nextColumns e E k=u k) (hFirst : u 0=1) :
    e 0=10 := by
  have hZeroL : 0<L := by omega
  have hOuter := next_column_overflow_outer e E he.1 heg
  rw [heu 0 hZeroL,hFirst] at hOuter
  have hPositive : 0<e 0 := he.2.1
  have hUpper : e 0≤18 := he.2.2.1 0 he.1
  omega

private theorem room_after_non_ten_e
    (e : Nat → Nat) (E k : Nat) (he : Admissible E e)
    (hk : k<E) (hFirstTen : e 0=10) (hNotTen : e k≠10) : k+1<E := by
  by_cases hEnd : k+1=E
  · have hIndex : E-1-k=0 := by omega
    have hReflection := he.2.2.2.1 k hk
    rw [hIndex,hFirstTen] at hReflection
    exact False.elim (hNotTen hReflection)
  · omega

private theorem three_growth_two
    (digit alpha beta : Nat) (hAlpha : alpha≤1)
    (hGrowth : 2+10*alpha=digit+(3+9*alpha)+beta) :
    alpha=1 ∧ digit=0 ∧ beta=0 := by omega

private theorem equal_k_not_before (k selected : Nat)
    (hEqual : k=selected) (hBefore : k<selected) : False := by omega

