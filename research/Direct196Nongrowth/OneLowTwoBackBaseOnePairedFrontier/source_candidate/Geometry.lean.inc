private theorem selected_le_ancestor
    (E L selected : Nat) (hEL : L=E+1) (hSelected : selected<L) :
    selected≤E := by
  omega

private theorem width_at_least_two
    (E L currentStop : Nat) (hEL : L=E+1)
    (hPositive : 0<currentStop) (hCurrent : currentStop<E) : 2≤L := by
  omega

private theorem below_successor_room
    (cursor E : Nat) (hRoom : cursor+1<E) : cursor<E := by
  omega

private theorem same_stop_below_ancestor
    (e u : Nat → Nat) (E L k selected pairedN : Nat)
    (hStop : MirroredPairedStop e u E L k selected pairedN) :
    BelowAncestorPairedStop e u E L k selected pairedN := by
  obtain ⟨hFrame,hBefore,hRoom,hNonNine,hPairs,hPoints,hPosition⟩ := hStop
  exact ⟨hFrame,hBefore,below_successor_room (k+2*pairedN+1) E hRoom,
    hNonNine,hPairs,hPoints,hPosition⟩

