theorem mirrored_paired_first_non_nine_from_prefix
    (e u : Nat → Nat) (E L start k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hFrame : MirroredPairFrame e u E L k)
    (hStart : start≤k+1) (hBefore : k+1≤selected)
    (hSelected : MirroredSelectedPrefix u L start selected) :
    MirroredSelectedPrefix u L start selected ∧
    ∃ n, MirroredPairedStop e u E L k selected n := by
  have hInside : selected<L := hSelected.2.1
  have hExitCases :
      MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨
      MirroredThirdRow u L selected=14 := hSelected.2.2.1
  have hExitNotNine : MirroredThirdRow u L selected≠9 :=
    exit_not_nine (MirroredThirdRow u L selected) hExitCases
  have hPrefix : ∀ j, start≤j → j<selected → MirroredThirdRow u L j=9 :=
    hSelected.2.2.2
  have hgo : ∀ d b, selected-(b+1)=d →
      MirroredPairFrame e u E L b → b+1≤selected → start≤b+1 →
      ∃ n, MirroredPairedStop e u E L b selected n := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro b hSize hAt hCursor hFrom
      have hp : b+1<L := Nat.lt_of_le_of_lt hCursor hInside
      have hAtCopy := hAt
      obtain ⟨hEPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hAtCopy
      have hRoom : b+2<E := mirrored_pair_frontier_room
        u E L (b+1) hu hLE hp hU0 hUL hUB hTB hTTwo
      by_cases hUNine : u (b+1)=9
      · have hPair : MirroredPairProfile e u E L b :=
          ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair
            e u E L b he hu hLE heg heu hRoom hEPrevious hELow
            hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine
        obtain ⟨hFirst,hSecond,hNextFrame⟩ := pair_supplies_next_frame e u E L b hPair
        have hFirstQ : MirroredThirdRow u L (b+1)=9 := hFirst.2.2.2.1
        have hSecondQ : MirroredThirdRow u L (b+2)=9 := hSecond.2.2.2.1
        have hNextBefore : b+3≤selected :=
          two_nine_columns_before_selected (MirroredThirdRow u L)
            (b+1) selected hCursor hExitNotNine hFirstQ hSecondQ
        have hDrop : selected-((b+2)+1)<d :=
          rank_drops_two selected b d hSize hNextBefore
        obtain ⟨n,hRest⟩ :=
          ih (selected-((b+2)+1)) hDrop (b+2) rfl hNextFrame
            hNextBefore (advance_start start b hFrom)
        obtain ⟨hFinalFrame,hFinalBefore,hFinalRoom,hFinalNonNine,
          hEarlierPairs,hEarlierPoints,hFinalPosition⟩ := hRest
        refine ⟨n+1,?_⟩
        unfold MirroredPairedStop
        dsimp only
        rw [shifted_pair_index b n]
        refine ⟨hFinalFrame,hFinalBefore,hFinalRoom,hFinalNonNine,?_,?_,hFinalPosition⟩
        · intro r hr
          cases r with
          | zero =>
            exact ⟨hAt,hRoom,previous_pair_before_selected b selected hNextBefore,hPair⟩
          | succ r =>
            have hrn : r<n := Nat.lt_of_succ_lt_succ hr
            have hOld := hEarlierPairs r hrn
            simpa only [Nat.succ_eq_add_one,shifted_pair_index b r] using hOld
        · intro j hLower hUpper
          by_cases hFirstIndex : j=b+1
          · simpa only [hFirstIndex] using hFirst
          · by_cases hSecondIndex : j=b+2
            · simpa only [hSecondIndex] using hSecond
            · exact hEarlierPoints j
                (beyond_two_columns b j hLower hFirstIndex hSecondIndex) hUpper
      · refine ⟨0,?_⟩
        change MirroredPairFrame e u E L b ∧
          b+1≤selected ∧ b+2<E ∧ u (b+1)≠9 ∧
          (∀ r, r<0 → MirroredPairRecord e u E L selected (b+2*r)) ∧
          (∀ j, b<j → j<b+1 → MirroredNinePoint u L j) ∧
          ((b+1<selected ∧ MirroredThirdRow u L (b+1)=9) ∨
            (b+1=selected ∧
              (MirroredThirdRow u L (b+1)=10 ∨
               MirroredThirdRow u L (b+1)=11 ∨
               MirroredThirdRow u L (b+1)=14)))
        refine ⟨hAt,hCursor,hRoom,hUNine,?_,?_,?_⟩
        · intro r hr
          exact False.elim ((Nat.not_lt_zero r) hr)
        · intro j hLower hUpper
          exact False.elim (empty_initial_interval b j hLower hUpper)
        · by_cases hEqual : b+1=selected
          · exact Or.inr ⟨hEqual,by simpa only [hEqual] using hExitCases⟩
          · have hStrict : b+1<selected := strictly_before (b+1) selected hCursor hEqual
            exact Or.inl ⟨hStrict,hPrefix (b+1) hFrom hStrict⟩
  exact ⟨hSelected,hgo (selected-(k+1)) k rfl hFrame hBefore hStart⟩

