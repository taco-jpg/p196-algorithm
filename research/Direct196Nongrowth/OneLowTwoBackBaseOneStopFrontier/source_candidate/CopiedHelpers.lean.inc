private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem matched_balance
    (a value oldBack back lowNext digit base c : Nat)
    (hColumn : digit+10*lowNext=a+oldBack)
    (hGrowth : value+10*oldBack=digit+(base+9*oldBack)+back)
    (hValue : value=base+c) :
    a+back=c+10*lowNext := by omega

private theorem matched_incoming
    (e u : Nat → Nat) (E L i base c : Nat)
    (he : Admissible E e) (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hValue : u i=base+c) (hC1 : 1≤c) (hC8 : c≤8) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hiL : i<L := Nat.lt_trans hi (by omega)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [heu i hiL,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_balance (e i) (u i) (carry e (E-(i-1)))
    (carry e (E-i)) (carry e (i+1)) (output e i) base c
    hColumn hGrowth hValue
  have hBack := back_equation e E i he hi
  have hForward : carry e (i+1)=(e i+carry e i)/10 := rfl
  rw [hLow] at hForward
  have hAlpha := carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  exact incoming_a_base (e i) (carry e (E-(i-1))) (carry e (E-(i+1)))
    (carry e (E-i)) (carry e (i+1)) c (he.2.2.1 i hi)
    hAlpha hDelta hC1 hC8 hBack hForward hBalance


private theorem four_seven_fields (x t r q eta theta phi : Nat)
    (hRows : FourNextRows x t r q eta theta phi) (hX : x=7) :
    t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 := by
  rcases hRows with h | h | h | h | h | h <;> omega

private theorem four_eight_strict_fields (x t r q eta theta phi : Nat)
    (hRows : FourNextRows x t r q eta theta phi) (hX : x=8) (hQ : q=9) :
    t=17 ∧ r=14 ∧ eta=1 ∧ theta=0 ∧ phi=1 := by
  rcases hRows with h | h | h | h | h | h <;> omega

private theorem seven_bounds (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi) : 7≤x ∧ x≤9 := by
  rcases hRows with h | h | h | h | h <;> omega

private theorem seven_strict_values (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi) (hQ : q=9) :
    x=7 ∨ x=8 := by
  rcases hRows with h | h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
  · omega
  · omega
  · omega

private theorem seven_exit_values (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) :
    (x=8 ∧ q=10) ∨ (x=8 ∧ q=11) ∨ (x=9 ∧ q=14) := by
  rcases hRows with h | h | h | h | h
  · rcases hQ with hQ | hQ | hQ <;> omega
  · rcases hQ with hQ | hQ | hQ <;> omega
  · exact Or.inl ⟨h.1,h.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.2.2.1⟩)

private theorem eight_value (x t r q eta theta phi : Nat)
    (hRows : OddEightNextRows x t r q eta theta phi) : x=13 := by
  rcases hRows with h | h | h | h <;> exact h.1

private theorem seven_offset (x : Nat) (hLower : 7≤x) (hUpper : x≤9) :
    x=4+(x-4) ∧ 1≤x-4 ∧ x-4≤8 := by omega

private theorem grown_width_lt (E L : Nat) (h : L=E+1) : E<L := by omega

private theorem after_two_ge (i : Nat) : i≤(i+1)+1 := by omega

private theorem successor_rank (i selected : Nat) (h : i+1<selected) :
    selected-((i+1)+1)<selected-i := by omega

private theorem predecessor_successor (j : Nat) : (j+1)-1=j := by omega

private theorem strict_of_le_ne (j selected : Nat) (h : j≤selected)
    (hne : j≠selected) : j<selected := by omega

private theorem nine_before_selected (Q : Nat → Nat) (j selected : Nat)
    (h : j≤selected) (hNine : Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : j<selected := by
  by_cases hEqual : j=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    rcases hExit with hExit | hExit | hExit <;> omega
  · exact strict_of_le_ne j selected h hEqual

private theorem same_selected_cover (Q : Nat → Nat) (i k selected : Nat)
    (hi : i≤k) (hk : k≤selected)
    (hPrefix : ∀ j, i≤j → j<selected → Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := by
  by_cases hEqual : k=selected
  · exact Or.inr (by simpa only [hEqual] using hExit)
  · exact Or.inl (hPrefix k hi (strict_of_le_ne k selected hk hEqual))

private theorem eight_aliases (a back lowNext : Nat) (hBack : back≤1)
    (hA : a=8+9*back) (hLow : lowNext=back) :
    (a=8 ∧ back=0 ∧ lowNext=0) ∨ (a=17 ∧ back=1 ∧ lowNext=1) := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with hZero | hOne
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · exact Or.inr ⟨by omega,hOne,by omega⟩


