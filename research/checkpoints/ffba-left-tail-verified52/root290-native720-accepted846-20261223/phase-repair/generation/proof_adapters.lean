/- Shared logical adapters for the unchanged ordinary inverse and accepted
carry-annotated DAG coverage. These helpers contain no closed inverse evaluation. -/
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage

private theorem hi3_raw_cover_of_ports
    (ys seed : List Nat) (l i r s p : Nat) (P : List Nat → Prop)
    (hCover : PrefixPortCover ys seed l i r s p (fun row => P row.1)) :
    ∀ xs, xs∈prefixPreimages ys seed l i r s p → P xs := by
  intro xs hxs
  have hMapped :
      xs∈(prefixPreimagesWithPorts ys seed l i r s p).map (fun row => row.1) := by
    rw [prefix_preimages_with_ports_forget]
    exact hxs
  obtain ⟨row,hrow,hEqual⟩ := List.mem_map.mp hMapped
  exact Eq.mp (congrArg P hEqual) (hCover row hrow)

private theorem hi3_raw_empty_of_ports
    (ys seed : List Nat) (l i r s p : Nat)
    (hCover : PrefixPortCover ys seed l i r s p (fun _ => False)) :
    prefixPreimages ys seed l i r s p=[] := by
  have hEmpty := hi3_raw_cover_of_ports ys seed l i r s p
    (fun _ => False) hCover
  cases hList : prefixPreimages ys seed l i r s p with
  | nil => rfl
  | cons xs rest =>
    have hMember : xs∈prefixPreimages ys seed l i r s p := by
      rw [hList]
      exact List.mem_cons.mpr (Or.inl rfl)
    exact False.elim (hEmpty xs hMember)

private theorem hi3_filter_check_of_ports
    (ys seed : List Nat) (l i r s p : Nat)
    (rows : List (List Nat)) (test : List Nat → Bool)
    (hCover : PrefixPortCover ys seed l i r s p
      (fun row => test row.1=true → row.1∈rows)) :
    ((prefixPreimages ys seed l i r s p).filter test).all
      (fun xs => decide (xs∈rows))=true := by
  apply List.all_eq_true.mpr
  intro xs hxs
  have hParts := List.mem_filter.mp hxs
  have hRaw := hi3_raw_cover_of_ports ys seed l i r s p
    (fun word => test word=true → word∈rows) hCover
  exact decide_eq_true (hRaw xs hParts.1 hParts.2)

private theorem hi3_row_of_empty
    (ys : List Nat) (rows : List (List Nat))
    (hZero : prefixPreimages ys [] 0 0 0 0 0=[])
    (hOne : prefixPreimages ys [] 0 0 0 1 0=[]) :
    phase26PrefixPossible ys=true → ys∈rows := by
  intro hTrue
  have hPossible : prefixPreimages ys [] 0 0 0 0 0≠[] ∨
      prefixPreimages ys [] 0 0 0 1 0≠[] := of_decide_eq_true hTrue
  rcases hPossible with hPossible | hPossible
  · exact False.elim (hPossible hZero)
  · exact False.elim (hPossible hOne)

private theorem hi3_cover_false_elim
    (ys seed : List Nat) (l i r s p : Nat) (P : EndpointRow → Prop)
    (hCover : PrefixPortCover ys seed l i r s p (fun _ => False)) :
    PrefixPortCover ys seed l i r s p P := by
  intro row hrow
  exact False.elim (hCover row hrow)
