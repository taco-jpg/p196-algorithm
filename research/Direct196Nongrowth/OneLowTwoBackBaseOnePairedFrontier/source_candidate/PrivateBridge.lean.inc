private theorem paired_four_return_from_prefix
    (e u : Nat → Nat) (E L k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hEPrevious : e k=3+9*carry e (E-k))
    (hELow : carry e (k+1)=carry e (E-k))
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=0)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hBefore : k<selected) (hSelectedL : selected<L)
    (hPrefix : ∀ j, k+1≤j → j<selected → MirroredThirdRow u L j=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hFirst : u 0=1)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hStrict : k+1<selected) (hFour : u (k+1)=4) :
    OddSevenFourBridge e u E L k selected ∧
    FourReturnCorridor e u E L (k+1) selected ∧
    ∃ pairedN,
      MirroredSelectedPrefix u L (k+3) selected ∧
      MirroredPairedStop e u E L (k+2) selected pairedN ∧
      BelowAncestorPairedStop e u E L (k+2) selected pairedN ∧
      selected-(k+2+2*pairedN+1)<selected-(k+1) := by
  let p := k+1
  let q := p+1
  have hSelectedLe : selected≤E := selected_le_ancestor E L selected hLE hSelectedL
  have hPLe : p≤selected := Nat.succ_le_of_lt hBefore
  have hPE : p<E := Nat.lt_of_lt_of_le hStrict hSelectedLe
  have hPL : p<L := Nat.lt_of_le_of_lt hPLe hSelectedL
  have hP0 : 0<p := Nat.zero_lt_succ k
  have hPred : p-1=k := Nat.add_sub_cancel k 1
  have hPrevious : e (p-1)=3+9*carry e (E-(p-1)) := by
    rw [hPred]
    exact hEPrevious
  have hLowPrevious : carry e p=carry e (E-(p-1)) := by
    rw [hPred]
    exact hELow
  have hNine : MirroredThirdRow u L p=9 := hPrefix p (Nat.le_refl p) hStrict
  have hCover : MirroredThirdRow u L p=9 ∨ MirroredThirdRow u L p=10 ∨
      MirroredThirdRow u L p=11 ∨ MirroredThirdRow u L p=14 := Or.inl hNine
  have hPoint : FourSmallPoint u L p :=
    ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_low_zero_one_rows
      u L p hu hPL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  obtain ⟨hNextUL,hNextUB,hNextTL,hNextTB,hNextRL,hNextRB⟩ :=
    small_four_nine_ports u L p hPoint hFour hNine
  have hQLe : q≤selected := Nat.succ_le_of_lt hStrict
  have hQE : q<E := one_or_successor_back_is_interior u E L q hu hLE
    hU0 hFirst (Nat.le_trans hQLe hSelectedLe) (Or.inl hNextUB)
  have hIncomingAt : FourSmallIncoming e u E L p :=
    ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_four_incoming_rows
      e u E L p he hu hLE heg heu hP0 hQE hPrevious hLowPrevious
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hNoTwo : u p≠2 := incoming_excludes_two e u E L p hIncomingAt
  obtain ⟨hEOne,hMatched⟩ := four_incoming_matched e u E L p hIncomingAt hFour
  have hQ0 : 0<q := Nat.zero_lt_succ p
  have hPredQ : q-1=p := Nat.add_sub_cancel p 1
  have hPreviousQ : e (q-1)=1+9*carry e (E-(q-1)) := by
    rw [hPredQ]
    exact hEOne
  have hLowQ : carry e q=carry e (E-(q-1)) := by
    rw [hPredQ]
    exact hMatched
  have hInlet : OneTenNineProfile e u E L q :=
    ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine
      e u E L q he hu hLE heg heu hQ0 hQE hPreviousQ hLowQ
      hU0 hT0 hR0 hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB
  obtain ⟨hNinePoint,hFrame⟩ := inlet_supplies_frame e u E L q hInlet
  have hQNine : MirroredThirdRow u L q=9 := hNinePoint.2.2.2.1
  have hQStrict : q<selected :=
    nine_before_selected (MirroredThirdRow u L) q selected hQLe hQNine hExit
  have hNextLe : q+1≤selected := Nat.succ_le_of_lt hQStrict
  have hFuturePrefix : ∀ j, q+1≤j → j<selected → MirroredThirdRow u L j=9 := by
    intro j hLower hUpper
    exact hPrefix j (Nat.le_trans (Nat.le_succ p)
      (Nat.le_trans (Nat.le_succ q) hLower)) hUpper
  have hSelectedPrefix : MirroredSelectedPrefix u L (q+1) selected :=
    ⟨hNextLe,hSelectedL,hExit,hFuturePrefix⟩
  obtain ⟨hSameSelected,pairedN,hStrongStop⟩ :=
    mirrored_paired_first_non_nine_from_prefix e u E L (q+1) q selected
      he hu hLE heg heu hU0 hT0 hR0 hTTwo hFrame (Nat.le_refl (q+1))
      hNextLe hSelectedPrefix
  have hStop : BelowAncestorPairedStop e u E L q selected pairedN :=
    same_stop_below_ancestor e u E L q selected pairedN hStrongStop
  have hStopLe : q+2*pairedN+1≤selected := hStop.2.1
  have hReturnedRank : selected-(q+2*pairedN+1)<selected-p :=
    returned_stop_distance p selected pairedN hStopLe
  have hReturn : FourReturnCorridor e u E L p selected :=
    ⟨hEOne,hMatched,hQStrict,hQE,
      successor_distance_decreases p selected hStrict,hInlet,hFrame,
      pairedN,hStop,hReturnedRank⟩
  have hBridge : OddSevenFourBridge e u E L k selected :=
    ⟨hPLe,hPE,successor_distance_decreases k selected hBefore,
      hPoint,hNoTwo,Or.inl ⟨hStrict,hNine,Or.inr hFour⟩,
      (fun _hBefore => hIncomingAt),(fun _hBefore _hFour => hReturn)⟩
  exact ⟨hBridge,hReturn,pairedN,hSameSelected,hStrongStop,hStop,hReturnedRank⟩

