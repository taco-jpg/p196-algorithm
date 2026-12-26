import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
import P196.Direct196Nongrowth.ElevenFiveFourMirroredTerminalRows

/-! Keep the complete finite paired result and classify every SAME supplied
first-U-non9 witness. Strict and selected-equality arms are both retained. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedTerminal
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirroredStrictTerminalRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=12 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=0) ∨
  (x=13 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=1 ∧ rl=0)

def MirroredSelectedTerminalRows (x t r q eta theta phi ul tl rl : Nat) : Prop :=
  (x=13 ∧ t=7 ∧ r=15 ∧ q=10 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=13 ∧ t=7 ∧ r=15 ∧ q=11 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1) ∨
  (x=14 ∧ t=8 ∧ r=17 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ ul=1 ∧ tl=0 ∧ rl=1)

def PairedTerminalProfile (u : Nat → Nat) (L p selected : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  12≤u p ∧ u p≤14 ∧
  MirroredSeventeenRows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))
      (carry u (p+1)) (carry T (p+1)) (carry R (p+1)) ∧
  ((p<selected ∧ MirroredStrictTerminalRows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))
      (carry u (p+1)) (carry T (p+1)) (carry R (p+1))) ∨
    (p=selected ∧ MirroredSelectedTerminalRows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))
      (carry u (p+1)) (carry T (p+1)) (carry R (p+1))))

private theorem strict_terminal_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : MirroredSeventeenRows x t r q eta theta phi ul tl rl)
    (hNotNine : x≠9) (hQ : q=9) :
    MirroredStrictTerminalRows x t r q eta theta phi ul tl rl := by
  rcases hRows with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact False.elim (hNotNine h0.1)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · have hBad : q=10 := h3.2.2.2.1
    exact False.elim ((by decide : (9 : Nat)≠10) (hQ.symm.trans hBad))
  · have hBad : q=11 := h4.2.2.2.1
    exact False.elim ((by decide : (9 : Nat)≠11) (hQ.symm.trans hBad))
  · have hBad : q=14 := h5.2.2.2.1
    exact False.elim ((by decide : (9 : Nat)≠14) (hQ.symm.trans hBad))
  · exact Or.inr (Or.inr h6)

private theorem selected_terminal_rows
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : MirroredSeventeenRows x t r q eta theta phi ul tl rl)
    (hQNotNine : q≠9) :
    MirroredSelectedTerminalRows x t r q eta theta phi ul tl rl := by
  rcases hRows with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact False.elim (hQNotNine h0.2.2.2.1)
  · exact False.elim (hQNotNine h1.2.2.2.1)
  · exact False.elim (hQNotNine h2.2.2.2.1)
  · exact Or.inl h3
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr h5)
  · exact False.elim (hQNotNine h6.2.2.2.1)

private theorem terminal_values_lower (x : Nat)
    (hValues : x=9 ∨ x=12 ∨ x=13 ∨ x=14) (hNotNine : x≠9) :
    12≤x := by
  omega

private theorem selected_exit_not_nine (q : Nat)
    (h : q=10 ∨ q=11 ∨ q=14) : q≠9 := by
  omega

theorem paired_first_non_nine_terminal_profiles
    (e u : Nat → Nat) (E L start k selected : Nat)
    (hu : Admissible L u)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hOriginal : MirroredSelectedExit u L start selected ∧
      ∃ n, MirroredPairedStop e u E L k selected n) :
    (MirroredSelectedExit u L start selected ∧
      ∃ n, MirroredPairedStop e u E L k selected n) ∧
    ∀ n, MirroredPairedStop e u E L k selected n →
      PairedTerminalProfile u L (k+2*n+1) selected := by
  refine ⟨hOriginal,?_⟩
  intro n hStop
  let p := k+2*n+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hInside : selected<L := hOriginal.1.2.1
  obtain ⟨hFrame,hBefore,_hRoom,hNotNine,_hPairs,_hEarlier,hPosition⟩ := hStop
  have hBeforeAt : p≤selected := hBefore
  have hNotNineAt : u p≠9 := hNotNine
  have hp : p<L := Nat.lt_of_le_of_lt hBeforeAt hInside
  have hPositionAt : (p<selected ∧ Q p=9) ∨
      (p=selected ∧ (Q p=10 ∨ Q p=11 ∨ Q p=14)) := hPosition
  obtain ⟨_hEValue,_hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hFrame
  have hPhysical :=
    ElevenFiveFourMirroredTerminalRows.actual_reflected_mirrored_terminal_rows
      u L p hu hp hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
  have hLower : 12≤u p :=
    terminal_values_lower (u p) hPhysical.2.1 hNotNineAt
  have hCover : Q p=9 ∨ Q p=10 ∨ Q p=11 ∨ Q p=14 := by
    rcases hPositionAt with hStrict | hEqual
    · exact Or.inl hStrict.2
    · exact Or.inr hEqual.2
  have hAll := hPhysical.2.2 hCover
  change PairedTerminalProfile u L p selected
  refine ⟨hLower,hPhysical.1,hAll,?_⟩
  rcases hPositionAt with hStrict | hEqual
  · refine Or.inl ⟨hStrict.1,?_⟩
    exact strict_terminal_rows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))
      (carry u (p+1)) (carry T (p+1)) (carry R (p+1))
      hAll hNotNineAt hStrict.2
  · refine Or.inr ⟨hEqual.1,?_⟩
    exact selected_terminal_rows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))
      (carry u (p+1)) (carry T (p+1)) (carry R (p+1))
      hAll (selected_exit_not_nine (Q p) hEqual.2)

#print axioms paired_first_non_nine_terminal_profiles

end P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedTerminal
