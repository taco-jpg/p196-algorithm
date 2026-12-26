import P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary

/-! A finite, same-selected-column corridor through the actual low100/back011
frame. The five private history wrappers are literal source reuse from cc808;
the only imported research supplier is the accepted OneLowTwoBackBoundary.
No global orbit or center-closure assertion is made. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Frame (e u : Nat → Nat) (E L i base : Nat) : Prop :=
  e (i-1)=base+9*carry e (E-(i-1)) ∧
  carry e i=carry e (E-(i-1)) ∧
  carry u i=1 ∧ carry u (L-i)=0 ∧
  carry (nextColumns u L) i=0 ∧ carry (nextColumns u L) (L-i)=1 ∧
  carry (nextColumns (nextColumns u L) L) i=0 ∧
  carry (nextColumns (nextColumns u L) L) (L-i)=1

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

private theorem matched_frame_balance
    (x value base c alpha beta digit low : Nat)
    (hValue : value=base+c)
    (hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)
    (hColumn : digit+10*low=x+alpha) :
    x+beta=c+10*low := by
  omega

private theorem matched_e_step
    (e : Nat → Nat) (E i base c : Nat)
    (he : Admissible E e) (hi0 : 0<i) (hi : i<E)
    (heg : carry e E=1) (hc0 : 1≤c) (hc8 : c≤8)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hNext : nextColumns e E i=base+c) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hAlpha : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [hNext,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_frame_balance (e i) (base+c) base c
    (carry e (E-(i-1))) (carry e (E-i)) (output e i) (carry e (i+1))
    rfl hGrowth hColumn
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hLow]
  exact incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance

theorem nine_step
    (e u : Nat → Nat) (E L i base : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hBase : base=1 ∨ base=8)
    (hFrame : Frame e u E L i base)
    (hNine : u i=9)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    nextColumns (nextColumns (nextColumns u L) L) L i=9 ∧
    nextColumns u L i=9 ∧ nextColumns (nextColumns u L) L i=9 ∧
    Frame e u E L (i+1) (9-base) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  rcases hFrame with ⟨hPrevious,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩
  have hiL : i<L := by omega
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := actual_boundary_rows u L i hu hiL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hNineRows :
      T i=9 ∧ R i=9 ∧ Q i=9 ∧
      carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧
      carry R (L-(i+1))=1 := by
    rcases hRows with h | h | h | h | h | h | h
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
        h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  obtain ⟨hT,hR,hQ,hUBack,hTBack,hRBack⟩ := hNineRows
  have hC0 : 1≤9-base := by omega
  have hC8 : 9-base≤8 := by omega
  have hNext : nextColumns e E i=base+(9-base) := by
    rw [heu i hiL,hNine]
    omega
  have hHistory := matched_e_step e E i base (9-base) he hi0 hi heg
    hC0 hC8 hPrevious hLow hNext
  have hLowU : carry u (i+1)=1 := calc
    carry u (i+1)=(u i+1)/10 := hOutU
    _=1 := by rw [hNine]
  have hLowT : carry T (i+1)=0 := calc
    carry T (i+1)=T i/10 := hOutT
    _=0 := by rw [hT]
  have hLowR : carry R (i+1)=0 := calc
    carry R (i+1)=R i/10 := hOutR
    _=0 := by rw [hR]
  refine ⟨hQ,hT,hR,?_⟩
  change e i=(9-base)+9*carry e (E-i) ∧
    carry e (i+1)=carry e (E-i) ∧
    carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
    carry T (i+1)=0 ∧ carry T (L-(i+1))=1 ∧
    carry R (i+1)=0 ∧ carry R (L-(i+1))=1
  exact ⟨hHistory.1,hHistory.2,hLowU,hUBack,hLowT,hTBack,hLowR,hRBack⟩

theorem two_nine_return
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hRoom : i+1<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : Frame e u E L i 8)
    (hNine : u i=9) (hNextNine : u (i+1)=9)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14)
    (hNextCover : nextColumns (nextColumns (nextColumns u L) L) L (i+1)=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (i+1)=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (i+1)=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (i+1)=14) :
    nextColumns (nextColumns (nextColumns u L) L) L i=9 ∧
    nextColumns (nextColumns (nextColumns u L) L) L (i+1)=9 ∧
    e i=1+9*carry e (E-i) ∧
    Frame e u E L (i+2) 8 := by
  obtain ⟨hQ,_,_,hFrame1⟩ := nine_step e u E L i 8 he hu hEL heg heu
    hi0 (by omega) hU0 hT0 hR0 (Or.inr rfl) hFrame hNine hCover
  change Frame e u E L (i+1) 1 at hFrame1
  have hE1 : e i=1+9*carry e (E-i) := hFrame1.1
  obtain ⟨hQ1,_,_,hFrame2⟩ := nine_step e u E L (i+1) 1 he hu hEL heg heu
    (by omega) hRoom hU0 hT0 hR0 (Or.inl rfl) hFrame1 hNextNine hNextCover
  change Frame e u E L (i+2) 8 at hFrame2
  exact ⟨hQ,hQ1,hE1,hFrame2⟩

private theorem corridor_exit_aux
    (e u : Nat → Nat) (E L selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hSelectedRoom : selected<E)
    (start : Nat) (hStart0 : 0<start)
    (hCover : ∀ j, start≤j → j≤selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L j=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L j=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L j=14)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (gap : Nat) :
    ∀ i base, start≤i → i+gap=selected → (base=1 ∨ base=8) →
      Frame e u E L i base →
      ∃ j b, i≤j ∧ j≤selected ∧ (b=1 ∨ b=8) ∧ Frame e u E L j b ∧
        u j≠9 ∧ (∀ k, i≤k → k<j → u k=9) := by
  induction gap with
  | zero =>
      intro i base hStart hGap hBase hFrame
      have hIsel : i=selected := by omega
      have hNot : u i≠9 := by
        intro hNine
        obtain ⟨hQ,_,_,_⟩ := nine_step e u E L i base he hu hEL heg heu
          (by omega) (by omega) hU0 hT0 hR0 hBase hFrame hNine
          (hCover i hStart (by omega))
        rw [hIsel] at hQ
        omega
      refine ⟨i,base,Nat.le_refl i,by omega,hBase,hFrame,hNot,?_⟩
      intro k hk hklt
      omega
  | succ gap ih =>
      intro i base hStart hGap hBase hFrame
      by_cases hNine : u i=9
      · obtain ⟨_,_,_,hNextFrame⟩ := nine_step e u E L i base he hu hEL heg heu
          (by omega) (by omega) hU0 hT0 hR0 hBase hFrame hNine
          (hCover i hStart (by omega))
        have hNextBase : 9-base=1 ∨ 9-base=8 := by omega
        obtain ⟨j,b,hNextJ,hJSelected,hB,hF,hNot,hPrefix⟩ :=
          ih (i+1) (9-base) (by omega) (by omega) hNextBase hNextFrame
        refine ⟨j,b,by omega,hJSelected,hB,hF,hNot,?_⟩
        intro k hk hklt
        by_cases hki : k=i
        · simpa only [hki] using hNine
        · exact hPrefix k (by omega) hklt
      · refine ⟨i,base,Nat.le_refl i,by omega,hBase,hFrame,hNine,?_⟩
        intro k hk hklt
        omega

theorem first_non_nine_same_selected
    (e u : Nat → Nat) (E L start selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hStart0 : 0<start) (hStartSelected : start≤selected)
    (hSelectedRoom : selected<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : Frame e u E L start 8)
    (hBefore : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ∃ j b, start≤j ∧ j≤selected ∧ (b=1 ∨ b=8) ∧ Frame e u E L j b ∧
      u j≠9 ∧ (∀ k, start≤k → k<j → u k=9) ∧
      (u j=4 ∨ u j=6 ∨ u j=8) ∧
      (b=8 → u j=8) ∧ (j=selected → u j=8) ∧
      (j<selected → Q j=9) ∧
      BoundaryRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hCover : ∀ j, start≤j → j≤selected →
      Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := by
    intro j hj hjSelected
    by_cases hEq : j=selected
    · exact Or.inr (by simpa only [hEq] using hSelected)
    · exact Or.inl (hBefore j hj (by omega))
  obtain ⟨j,b,hStartJ,hJSelected,hB,hF,hNot,hPrefix⟩ :=
    corridor_exit_aux e u E L selected he hu hEL heg heu hU0 hT0 hR0
      hSelectedRoom start hStart0 hCover hSelected (selected-start)
      start 8 (Nat.le_refl start) (by omega) (Or.inr rfl) hFrame
  have hJ0 : 0<j := by omega
  have hJRoom : j<E := by omega
  have hFrameJ := hF
  rcases hF with ⟨hPrevious,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩
  obtain ⟨hRows,_,_,_⟩ := actual_boundary_rows u L j hu (by omega)
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB (hCover j hStartJ hJSelected)
  have hValues : u j=4 ∨ u j=6 ∨ u j=8 := by
    rcases hRows with h | h | h | h | h | h | h
    all_goals omega
  have hEightBase : b=8 → u j=8 := by
    intro hEq
    have hPreviousEight : e (j-1)=8+9*carry e (E-(j-1)) := by
      simpa only [hEq] using hPrevious
    have hLower := matched_eight_predecessor_lower e u E L j he hEL heg heu
      hJ0 hJRoom hPreviousEight
    omega
  have hSelectedEight : j=selected → u j=8 := by
    intro hEq
    have hExit : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
      simpa only [hEq] using hSelected
    have hSelectedRows := selected_boundary_rows (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hExit
    rcases hSelectedRows with h | h | h
    all_goals omega
  exact ⟨j,b,hStartJ,hJSelected,hB,hFrameJ,hNot,hPrefix,hValues,
    hEightBase,hSelectedEight,(fun hj => hBefore j hStartJ hj),hRows⟩

end P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
