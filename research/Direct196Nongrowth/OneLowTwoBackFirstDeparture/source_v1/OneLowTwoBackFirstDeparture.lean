import P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
import P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
import P196.Direct196Nongrowth.OneLowTwoBackOddDeparture

/-! The first strict departure keeps the same selected column and histories.
No unconditional entry or whole-orbit conclusion is asserted. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

theorem physical_matched_one_no_eight
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hRoom : i+1<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : Frame e u E L i 1)
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14) :
    u i≠8 := by
  intro hEight
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  rcases hFrame with ⟨hPrevious,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩
  have hi : i<E := by omega
  have hiL : i<L := by omega
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := actual_boundary_rows u L i hu hiL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB (Or.inl hNine)
  have hCurrent : T i=17 ∧ R i=14 ∧
      carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧
      carry R (L-(i+1))=1 := by
    rcases hRows with h | h | h | h | h | h | h
    · omega
    · omega
    · exact ⟨h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
    · omega
    · omega
    · omega
    · omega
  obtain ⟨hT,hR,hNextUB,hNextTB,hNextRB⟩ := hCurrent
  have hNextUL : carry u (i+1)=0 := calc
    carry u (i+1)=(u i+1)/10 := hOutU
    _=0 := by rw [hEight]
  have hNextTL : carry T (i+1)=1 := calc
    carry T (i+1)=T i/10 := hOutT
    _=1 := by rw [hT]
  have hNextRL : carry R (i+1)=1 := calc
    carry R (i+1)=R i/10 := hOutR
    _=1 := by rw [hR]
  have hNext := actual_low_zero_one_one_back_zero_zero_one u L (i+1) hu
    (by omega) hU0 hT0 hR0 hNextUL hNextUB hNextTL hNextTB
    hNextRL hNextRB hNextCover
  have hThree : u (i+1)=3 := hNext.2.1
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [heu i hiL,hEight,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance : e i+carry e (E-i)=7+10*carry e (i+1) := by omega
  have hBack := back_equation e E i he hi
  have hDelta := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hB := carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le _ _)
  have hL := carry_bounded e E he.2.2.1 (i+1) (by omega)
  have hAncestor : e i=7+9*carry e (E-i) := by
    have hCases : carry e (i+1)=0 ∨ carry e (i+1)=1 := by omega
    rcases hCases with hZero | hOne <;> omega
  have hFollowing := growth_identity e E (i+1) he heg (by omega) hRoom
  have hIndex : i+1-1=i := by omega
  rw [heu (i+1) (by omega),hThree,hIndex,hAncestor] at hFollowing
  omega


theorem first_non_nine_reduced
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
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
      ((j<selected ∧ b=8 ∧ u j=8) ∨
       (j<selected ∧ b=1 ∧ u j=4) ∨
       (j=selected ∧ u j=8)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨j,b,hStartJ,hJSelected,hB,hF,hNot,hPrefix,hValues,
      hEightBase,hSelectedEight,hStrict,hRows⟩ :=
    first_non_nine_same_selected e u E L start selected he hu hEL heg heu
      hStart0 hStartSelected hSelectedRoom hU0 hT0 hR0 hFrame hBefore hSelected
  have hReduced :
      (j<selected ∧ b=8 ∧ u j=8) ∨
      (j<selected ∧ b=1 ∧ u j=4) ∨
      (j=selected ∧ u j=8) := by
    by_cases hEq : j=selected
    · exact Or.inr (Or.inr ⟨hEq,hSelectedEight hEq⟩)
    · have hLess : j<selected := by omega
      rcases hB with hOne | hEight
      · have hOneFrame : Frame e u E L j 1 := by simpa only [hOne] using hF
        have hNextCover : Q (j+1)=9 ∨ Q (j+1)=10 ∨
            Q (j+1)=11 ∨ Q (j+1)=14 := by
          by_cases hAt : j+1=selected
          · exact Or.inr (by simpa only [hAt] using hSelected)
          · exact Or.inl (hBefore (j+1) (by omega) (by omega))
        have hNoEight := physical_matched_one_no_eight e u E L j he hu hEL heg heu
          (by omega) (by omega) hU0 hT0 hR0 hOneFrame (hStrict hLess) hNextCover
        rcases hOneFrame with ⟨hPrevious,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩
        have hNoSix := physical_matched_one_no_six e u E L j he hu hEL heg heu
          (by omega) (by omega) hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
          hPrevious hLow (hStrict hLess)
        have hFour : u j=4 := by omega
        exact Or.inr (Or.inl ⟨hLess,hOne,hFour⟩)
      · exact Or.inl ⟨hLess,hEight,hEightBase hEight⟩
  exact ⟨j,b,hStartJ,hJSelected,hB,hF,hNot,hPrefix,hValues,hEightBase,
    hSelectedEight,hStrict,hRows,hReduced⟩

end P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
