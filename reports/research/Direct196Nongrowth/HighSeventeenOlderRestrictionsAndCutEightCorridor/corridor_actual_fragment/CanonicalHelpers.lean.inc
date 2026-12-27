private theorem same_canonical_next_columns
    (n : Nat) (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e W) :
    ∀ i, i<W → nextColumns (columnSum d L) L i=columnSum e W i := by
  obtain ⟨y,hy,hrep⟩ := representation_next n d (columnSum d L) L hd (fun _ _ => rfl)
  obtain ⟨hWidth,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) y e (nextWidth (columnSum d L) L) W hy he
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem same_canonical_next_width
    (n : Nat) (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e W) :
    nextWidth (columnSum d L) L=W := by
  obtain ⟨y,hy,_hrep⟩ := representation_next n d (columnSum d L) L hd (fun _ _ => rfl)
  exact (DecimalPrefixObstruction.canonical_columns_agree
    (step n) y e (nextWidth (columnSum d L) L) W hy he).1

private theorem same_actual_previous_step
    (t shift : Nat) (hPos : 0<shift) (hRoom : shift≤t) :
    orbit 196 (t-(shift-1))=step (orbit 196 (t-shift)) := by
  have hIndex : (t-shift)+1=t-(shift-1) := by omega
  have hStep : orbit 196 ((t-shift)+1)=step (orbit 196 (t-shift)) :=
    LychrelCertificates.orbit_add 196 (t-shift) 1
  exact (congrArg (orbit 196) hIndex).symm.trans hStep

private theorem equal_next_width_carry_zero
    (q : Nat → Nat) (L : Nat) (hWidth : nextWidth q L=L) :
    carry q L=0 := by
  by_cases hZero : carry q L=0
  · exact hZero
  · have hNext : nextWidth q L=L+1 := by
      rw [nextWidth,if_neg hZero]
    omega

private theorem growing_next_width_carry_one
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hWidth : nextWidth q L=L+1) :
    carry q L=1 := by
  have hBit : carry q L≤1 := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  by_cases hZero : carry q L=0
  · have hNext : nextWidth q L=L := by
      rw [nextWidth,if_pos hZero]
    omega
  · omega
