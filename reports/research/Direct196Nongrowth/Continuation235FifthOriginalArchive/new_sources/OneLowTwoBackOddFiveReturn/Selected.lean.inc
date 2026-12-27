theorem selected_odd_five_terminal_return
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<E)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
  ((((((let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L i ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected)) ∧
  (u (i+1)=7 → OddSevenFollowing e u E L i selected) ∧
  (i+1<selected → u (i+1)=8 → OddEightFollowing e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected → OddEightNineProgress e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected → OddOneTenCorridor e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected →
    let m := ((i+1)+1)+1
    ∀ count, OddOneTenStop e u E L m selected count →
      let p := (m+2*count)+1
      p<selected → OddTerminalSuccessor e u E L p selected)) ∧
  (u (i+1)=8 → i+2<selected →
    let m := ((i+1)+1)+1
    ∀ count, OddOneTenStop e u E L m selected count →
      let p := (m+2*count)+1
      p<selected → u p=5 → OddFiveTerminalProgress e u E L p selected) := by
  have hParent := selected_odd_one_ten_terminal_departures e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hEight hNextStrict
  let m := ((i+1)+1)+1
  change ∀ count, OddOneTenStop e u E L m selected count →
    ((m+2*count)+1)<selected → u ((m+2*count)+1)=5 →
    OddFiveTerminalProgress e u E L ((m+2*count)+1) selected
  intro count hStop hStrict hFive
  let p := (m+2*count)+1
  have hSuccessor : OddTerminalSuccessor e u E L p selected :=
    hParent.2 hEight hNextStrict count hStop hStrict
  have hFollowing := following_five_of_successor e u E L p selected hSuccessor hFive
  have hStart : i≤p := stop_after_start i m count (original_start_before_m i)
  have hAtPrefix : ∀ q, p≤q → q<selected →
      nextColumns (nextColumns (nextColumns u L) L) L q=9 := by
    intro q hPQ hQSelected
    exact hPrefix q (Nat.le_trans hStart hPQ) hQSelected
  exact physical_odd_five_terminal_return e u E L p selected
    he hu hEL heg heu hU0 hT0 hR0 hFollowing hSelectedRoom hAtPrefix hExit

