private theorem lower_exit_ab_ports
    (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) (hRoom : 6 < V)
    (hA4 : A 4 = 11) (hAL5 : carry A 5 = 1)
    (hBL5 : carry B 5 = 1) (hBB5 : backCarry B U 5 = 0)
    (hSmall : G 5 ≤ 8) :
    1 ≤ B 5 ∧ B 5 ≤ 3 ∧ carry B 6 = 0 ∧
    G 5 = 2 * B 5 + 1 + backCarry B U 6 ∧
    A 5 + backCarry A V 5 + 2 = B 5 + 10 * carry A 6 ∧
    (A 5 = 0 ∨ A 5 = 1 ∨ A 5 = 9 ∨ A 5 = 10) := by
  have width := hC.width
  have hAB : ∀ n, n < V + 1 → nextColumns A V n = B n := by
    intro n hn
    exact hC.incoming_columns n (by omega)
  have bInner := backCarry_bounded B U 6 hC.outgoing.source_admissible.2.2.1
  have bBack := backward B U 5 hC.outgoing.source_admissible (by omega)
  change backCarry B U 5 = (B 5 + backCarry B U 6) / 10 at bBack
  rw [hBB5] at bBack
  have bSmall : B 5 ≤ 9 := by omega
  have bLow : carry B 6 = (B 5 + 1) / 10 := by
    change (B 5 + carry B 5) / 10 = (B 5 + 1) / 10
    rw [hBL5]
  have bg := nongrowing B G U 5 hC.outgoing.source_admissible
    hC.outgoing.source_nongrowing hC.outgoing.source_columns (by omega)
  change G 5 + 10 * (carry B 6 + backCarry B U 5) =
    2 * B 5 + carry B 5 + backCarry B U 6 at bg
  rw [hBB5, hBL5] at bg
  have bAfter : carry B 6 = 0 := by
    by_cases hz : carry B 6 = 0
    · exact hz
    · have ho : carry B 6 = 1 := by omega
      have bNine : B 5 = 9 := by omega
      omega
  have gEq : G 5 = 2 * B 5 + 1 + backCarry B U 6 := by omega
  have bThree : B 5 ≤ 3 := by omega
  have aInner5 := backCarry_bounded A V 5 hC.incoming_admissible.2.2.1
  have aInner6 := backCarry_bounded A V 6 hC.incoming_admissible.2.2.1
  have aLowBound := carry_bounded A V hC.incoming_admissible.2.2.1 6 (by omega)
  have aBack4Eq := backward A V 4 hC.incoming_admissible (by omega)
  change backCarry A V 4 = (A 4 + backCarry A V 5) / 10 at aBack4Eq
  have aBack4 : backCarry A V 4 = 1 := by
    rw [hA4] at aBack4Eq
    omega
  have aLow : carry A 6 = (A 5 + 1) / 10 := by
    change (A 5 + carry A 5) / 10 = (A 5 + 1) / 10
    rw [hAL5]
  have aBack := backward A V 5 hC.incoming_admissible (by omega)
  change backCarry A V 5 = (A 5 + backCarry A V 6) / 10 at aBack
  have ab := growing A B V 5 hC.incoming_admissible
    hC.incoming_growing hAB (by decide) (by omega)
  change B 5 + 10 * (carry A 6 + backCarry A V 4) =
    A 5 + A 4 + carry A 5 + backCarry A V 5 at ab
  rw [aBack4, hA4, hAL5] at ab
  have aEq : A 5 + backCarry A V 5 + 2 = B 5 + 10 * carry A 6 := by omega
  have bPositive : 1 ≤ B 5 := by
    by_cases h0 : carry A 6 = 0
    · omega
    · have h1 : carry A 6 = 1 := by omega
      omega
  have aCases : A 5 = 0 ∨ A 5 = 1 ∨ A 5 = 9 ∨ A 5 = 10 := by
    by_cases h0 : carry A 6 = 0
    · omega
    · have h1 : carry A 6 = 1 := by omega
      omega
  exact ⟨bPositive, bThree, bAfter, gEq, aEq, aCases⟩

private theorem high_five_phase_restrictions
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hPhase : FiveOutputPhase q L i) :
    q i ≠ 16 ∧
      (q i = 18 → backCarry q L (i + 1) = 0 ∧
        carry (row1 q L) (i + 1) = 1 ∧
        carry (row2 q L) (i + 1) = 1) := by
  obtain ⟨hF, hH⟩ := low_rows q L hC
  rcases hPhase with ⟨qLow, fLow, hLow⟩
  have qb := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have fb := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
  have hb := backCarry_bounded (row2 q L) L (i + 1) hH.2.2.1
  have qr := backward q L i hC.admissible hi
  have fr := backward (row1 q L) L i hF hi
  have hr := backward (row2 q L) L i hH hi
  have qe := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro n _hn; rfl) hi
  have fe := nongrowing (row1 q L) (row2 q L) L i hF
    hC.first_nongrowing (by intro n _hn; rfl) hi
  have he := nongrowing (row2 q L) (row3 q L) L i hH
    hC.second_nongrowing (by intro n _hn; rfl) hi
  have ql : carry q (i + 1) = q i / 10 := by
    change (q i + carry q i) / 10 = q i / 10
    rw [qLow, Nat.add_zero]
  have fl : carry (row1 q L) (i + 1) = (row1 q L i + 1) / 10 := by
    change (row1 q L i + carry (row1 q L) i) / 10 =
      (row1 q L i + 1) / 10
    rw [fLow]
  have hl : carry (row2 q L) (i + 1) = row2 q L i / 10 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = row2 q L i / 10
    rw [hLow, Nat.add_zero]
  have hFinal := hC.whole_low i hi
  constructor
  · intro h16
    have qAfter : carry q (i + 1) = 1 := by omega
    have qBack : backCarry q L i = 1 := by omega
    have fValue : row1 q L i = 12 + backCarry q L (i + 1) := by
      rw [h16, qLow, qAfter, qBack] at qe
      omega
    have fAfter : carry (row1 q L) (i + 1) = 1 := by omega
    have fBack : backCarry (row1 q L) L i = 1 := by omega
    have hValue : row2 q L i =
        5 + 2 * backCarry q L (i + 1) +
          backCarry (row1 q L) L (i + 1) := by
      rw [fAfter, fBack, fLow] at fe
      omega
    have hAfter : carry (row2 q L) (i + 1) = 0 := by omega
    have hBack : backCarry (row2 q L) L i = 0 := by omega
    rw [hAfter, hBack, hLow] at he
    omega
  · intro h18
    have qAfter : carry q (i + 1) = 1 := by omega
    have qBack : backCarry q L i = 1 := by omega
    have fValue : row1 q L i = 16 + backCarry q L (i + 1) := by
      rw [h18, qLow, qAfter, qBack] at qe
      omega
    have fAfter : carry (row1 q L) (i + 1) = 1 := by omega
    have fBack : backCarry (row1 q L) L i = 1 := by omega
    have hValue : row2 q L i =
        13 + 2 * backCarry q L (i + 1) +
          backCarry (row1 q L) L (i + 1) := by
      rw [fAfter, fBack, fLow] at fe
      omega
    have hAfter : carry (row2 q L) (i + 1) = 1 := by omega
    have hBack : backCarry (row2 q L) L i = 1 := by omega
    have qInner : backCarry q L (i + 1) = 0 := by
      rw [hAfter, hBack, hLow] at he
      omega
    exact ⟨qInner, fAfter, hAfter⟩

