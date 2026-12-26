import P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame

/-! Finite same-selected corridor with the endpoint allowed in the selected bound.
Each actual frame remains interior by the original leading digit. Existing
step and boundary row theorems supply all transitions and terminal rows. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackNineEndpointCorridor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem endpoint_corridor_exit_aux
    (e u : Nat → Nat) (E L selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hSelectedLe : selected≤E) (hFirst : u 0=1)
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
      have hInterior : i<E := same_frame_is_interior e u E L i base hu hEL
        hU0 hFirst (by omega) hFrame
      have hIsel : i=selected := by omega
      have hNot : u i≠9 := by
        intro hNine
        obtain ⟨hQ,_,_,_⟩ := nine_step e u E L i base he hu hEL heg heu
          (by omega) hInterior hU0 hT0 hR0 hBase hFrame hNine
          (hCover i hStart (by omega))
        rw [hIsel] at hQ
        omega
      refine ⟨i,base,Nat.le_refl i,by omega,hBase,hFrame,hNot,?_⟩
      intro k hk hklt
      omega
  | succ gap ih =>
      intro i base hStart hGap hBase hFrame
      have hInterior : i<E := same_frame_is_interior e u E L i base hu hEL
        hU0 hFirst (by omega) hFrame
      by_cases hNine : u i=9
      · obtain ⟨_,_,_,hNextFrame⟩ := nine_step e u E L i base he hu hEL heg heu
          (by omega) hInterior hU0 hT0 hR0 hBase hFrame hNine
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

theorem first_non_nine_same_selected_or_endpoint
    (e u : Nat → Nat) (E L start selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hStart0 : 0<start) (hStartSelected : start≤selected)
    (hSelectedLe : selected≤E) (hFirst : u 0=1)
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
      j<E ∧ (selected=E → j<selected) := by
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
    endpoint_corridor_exit_aux e u E L selected he hu hEL heg heu hU0 hT0 hR0
      hSelectedLe hFirst start hStart0 hCover hSelected (selected-start)
      start 8 (Nat.le_refl start) (by omega) (Or.inr rfl) hFrame
  have hJ0 : 0<j := by omega
  have hJRoom : j<E := same_frame_is_interior e u E L j b hu hEL
    hU0 hFirst (Nat.le_trans hJSelected hSelectedLe) hF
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
    hEightBase,hSelectedEight,(fun hj => hBefore j hStartJ hj),hRows,hJRoom,by omega⟩

end P196.Direct196Nongrowth.OneLowTwoBackNineEndpointCorridor
