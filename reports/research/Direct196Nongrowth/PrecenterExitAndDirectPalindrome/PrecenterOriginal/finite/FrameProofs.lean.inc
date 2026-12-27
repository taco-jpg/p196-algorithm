private theorem frame_F86 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [18, 16, 13, 5, 8, 6, 9, 9, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 1) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9] := by
  have hq0 : q 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hl13 : carry q 13 = 0 := by
    change (q 12 + carry q 12) / 10 = 0
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 1 := hBoundary
  have hb12 : backCarry q L 12 = 1 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 1 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 1 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 1 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 0 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 9 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 16 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 9 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 13 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 16 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 9 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 9 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 9 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 9 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 9 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_F176 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 1) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9] := by
  have hq0 : q 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hl13 : carry q 13 = 0 := by
    change (q 12 + carry q 12) / 10 = 0
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 1 := hBoundary
  have hb12 : backCarry q L 12 = 1 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 1 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 1 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 1 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 0 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 9 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 16 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 9 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 13 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 16 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 9 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 9 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 9 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 9 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 9 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_F815 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [18, 16, 13, 5, 8, 15, 9, 9, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 1) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [9, 16, 11, 9, 13, 14, 6, 0, 0, 0, 0, 0, 0] := by
  have hq0 : q 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    rw [hq9, hl9]
  have hl11 : carry q 11 = 1 := by
    change (q 10 + carry q 10) / 10 = 1
    rw [hq10, hl10]
  have hl12 : carry q 12 = 1 := by
    change (q 11 + carry q 11) / 10 = 1
    rw [hq11, hl11]
  have hl13 : carry q 13 = 1 := by
    change (q 12 + carry q 12) / 10 = 1
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 1 := hBoundary
  have hb12 : backCarry q L 12 = 1 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 1 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 1 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 1 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 9 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 16 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 9 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 13 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 6 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 0 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 0 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 0 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 0 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 0 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_F1715 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [18, 16, 13, 5, 17, 15, 9, 9, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 1) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [9, 16, 11, 9, 13, 14, 6, 0, 0, 0, 0, 0, 0] := by
  have hq0 : q 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    rw [hq9, hl9]
  have hl11 : carry q 11 = 1 := by
    change (q 10 + carry q 10) / 10 = 1
    rw [hq10, hl10]
  have hl12 : carry q 12 = 1 := by
    change (q 11 + carry q 11) / 10 = 1
    rw [hq11, hl11]
  have hl13 : carry q 13 = 1 := by
    change (q 12 + carry q 12) / 10 = 1
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 1 := hBoundary
  have hb12 : backCarry q L 12 = 1 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 1 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 1 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 1 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 9 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 16 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 9 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 13 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 6 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 0 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 0 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 0 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 0 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 0 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_A6 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 0) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [10, 6, 9, 2, 4, 9, 12, 6, 9, 9, 9, 9, 9] := by
  have hq0 : q 0 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    rw [hq9, hl9]
  have hl11 : carry q 11 = 1 := by
    change (q 10 + carry q 10) / 10 = 1
    rw [hq10, hl10]
  have hl12 : carry q 12 = 1 := by
    change (q 11 + carry q 11) / 10 = 1
    rw [hq11, hl11]
  have hl13 : carry q 13 = 1 := by
    change (q 12 + carry q 12) / 10 = 1
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 0 := hBoundary
  have hb12 : backCarry q L 12 = 0 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 0 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 0 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 0 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 10 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 6 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 9 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 2 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 4 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 9 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 12 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 6 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 9 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 9 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 9 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 9 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 9 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_E6 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [10, 6, 9, 2, 4, 9, 12, 6, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 1) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [1, 7, 15, 11, 6, 14, 2, 9, 16, 9, 9, 9, 9] := by
  have hq0 : q 0 = 10 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hl13 : carry q 13 = 0 := by
    change (q 12 + carry q 12) / 10 = 0
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 1 := hBoundary
  have hb12 : backCarry q L 12 = 1 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 1 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 1 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 1 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 0 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 0 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 0 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 1 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 7 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 15 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 11 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 6 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 2 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 16 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 9 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 9 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 9 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 9 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_D6 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [1, 7, 15, 11, 6, 14, 2, 9, 16, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 0) :
    carry q L = 0 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [2, 15, 11, 3, 14, 8, 6, 9, 12, 9, 9, 9, 9] := by
  have hq0 : q 0 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    rw [hq9, hl9]
  have hl11 : carry q 11 = 1 := by
    change (q 10 + carry q 10) / 10 = 1
    rw [hq10, hl10]
  have hl12 : carry q 12 = 1 := by
    change (q 11 + carry q 11) / 10 = 1
    rw [hq11, hl11]
  have hl13 : carry q 13 = 1 := by
    change (q 12 + carry q 12) / 10 = 1
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 0 := hBoundary
  have hb12 : backCarry q L 12 = 0 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 0 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 0 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 0 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 0 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 2 := by
    have he := nongrowing_balance q L 0 ha (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 15 := by
    have he := nongrowing_balance q L 1 ha (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := nongrowing_balance q L 2 ha (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 3 := by
    have he := nongrowing_balance q L 3 ha (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 14 := by
    have he := nongrowing_balance q L 4 ha (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 8 := by
    have he := nongrowing_balance q L 5 ha (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 6 := by
    have he := nongrowing_balance q L 6 ha (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := nongrowing_balance q L 7 ha (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 12 := by
    have he := nongrowing_balance q L 8 ha (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 9 := by
    have he := nongrowing_balance q L 9 ha (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 9 := by
    have he := nongrowing_balance q L 10 ha (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 9 := by
    have he := nongrowing_balance q L 11 ha (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 9 := by
    have he := nongrowing_balance q L 12 ha (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_U6 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [2, 15, 11, 3, 14, 8, 6, 9, 12, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 1) :
    carry q L = 0 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [5, 11, 3, 8, 8, 17, 13, 9, 5, 0, 0, 0, 0] := by
  have hq0 : q 0 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    rw [hq9, hl9]
  have hl11 : carry q 11 = 1 := by
    change (q 10 + carry q 10) / 10 = 1
    rw [hq10, hl10]
  have hl12 : carry q 12 = 1 := by
    change (q 11 + carry q 11) / 10 = 1
    rw [hq11, hl11]
  have hl13 : carry q 13 = 1 := by
    change (q 12 + carry q 12) / 10 = 1
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 1 := hBoundary
  have hb12 : backCarry q L 12 = 1 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 1 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 1 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 1 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 0 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 0 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 0 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 5 := by
    have he := nongrowing_balance q L 0 ha (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 11 := by
    have he := nongrowing_balance q L 1 ha (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 3 := by
    have he := nongrowing_balance q L 2 ha (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 8 := by
    have he := nongrowing_balance q L 3 ha (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 8 := by
    have he := nongrowing_balance q L 4 ha (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 17 := by
    have he := nongrowing_balance q L 5 ha (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 13 := by
    have he := nongrowing_balance q L 6 ha (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := nongrowing_balance q L 7 ha (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 5 := by
    have he := nongrowing_balance q L 8 ha (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 0 := by
    have he := nongrowing_balance q L 9 ha (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := nongrowing_balance q L 10 ha (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 0 := by
    have he := nongrowing_balance q L 11 ha (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 0 := by
    have he := nongrowing_balance q L 12 ha (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_R6 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11] = [5, 11, 3, 8, 8, 17, 13, 9, 5, 0, 0, 0])
    (hBoundary : backCarry q L 12 = 0) :
    carry q L = 0 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12] = [0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12] = [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11] = [11, 2, 7, 16, 17, 15, 7, 9, 11, 0, 0, 0] := by
  have hq0 : q 0 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hb12 : backCarry q L 12 = 0 := hBoundary
  have hb11 : backCarry q L 11 = 0 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 0 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 0 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 0 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 0 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 11 := by
    have he := nongrowing_balance q L 0 ha (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 2 := by
    have he := nongrowing_balance q L 1 ha (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 7 := by
    have he := nongrowing_balance q L 2 ha (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 16 := by
    have he := nongrowing_balance q L 3 ha (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 17 := by
    have he := nongrowing_balance q L 4 ha (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 15 := by
    have he := nongrowing_balance q L 5 ha (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 7 := by
    have he := nongrowing_balance q L 6 ha (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := nongrowing_balance q L 7 ha (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 11 := by
    have he := nongrowing_balance q L 8 ha (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 0 := by
    have he := nongrowing_balance q L 9 ha (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := nongrowing_balance q L 10 ha (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 0 := by
    have he := nongrowing_balance q L 11 ha (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]

private theorem frame_Q6 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11] = [11, 2, 7, 16, 17, 15, 7, 9, 11, 0, 0, 0])
    (hBoundary : backCarry q L 11 = 0) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12] = [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11] = [1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11] = [2, 4, 9, 14, 15, 14, 13, 17, 1, 2, 0, 0] := by
  have hq0 : q 0 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hb11 : backCarry q L 11 = 0 := hBoundary
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 0 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 0 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 0 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 2 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 4 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 9 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 14 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 15 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 13 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 17 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 1 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 2 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 0 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]

private theorem frame_A15 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [9, 16, 11, 9, 13, 14, 6, 0, 0, 0, 0, 0, 0])
    (hBoundary : backCarry q L 12 = 0) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12] = [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [10, 6, 9, 2, 4, 9, 11, 6, 0, 0, 0, 0, 0] := by
  have hq0 : q 0 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hl13 : carry q 13 = 0 := by
    change (q 12 + carry q 12) / 10 = 0
    rw [hq12, hl12]
  have hb12 : backCarry q L 12 = 0 := hBoundary
  have hb11 : backCarry q L 11 = 0 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 0 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 0 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 0 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 10 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 6 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 9 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 2 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 4 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 9 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 11 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 6 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 0 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 0 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 0 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 0 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_E15 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [10, 6, 9, 2, 4, 9, 11, 6, 0, 0, 0, 0, 0])
    (hBoundary : backCarry q L 12 = 0) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12] = [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [1, 7, 15, 11, 6, 14, 1, 8, 6, 0, 0, 0, 0] := by
  have hq0 : q 0 = 10 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hl13 : carry q 13 = 0 := by
    change (q 12 + carry q 12) / 10 = 0
    rw [hq12, hl12]
  have hb12 : backCarry q L 12 = 0 := hBoundary
  have hb11 : backCarry q L 11 = 0 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 0 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 0 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 0 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 0 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 1 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 7 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 15 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 11 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 6 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 1 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 8 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 6 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 0 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 0 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 0 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_D15 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11] = [1, 7, 15, 11, 6, 14, 1, 8, 6, 0, 0, 0])
    (hBoundary : backCarry q L 12 = 0) :
    carry q L = 0 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12] = [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12] = [0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11] = [2, 15, 11, 3, 14, 8, 3, 16, 12, 0, 0, 0] := by
  have hq0 : q 0 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hb12 : backCarry q L 12 = 0 := hBoundary
  have hb11 : backCarry q L 11 = 0 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 0 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 0 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 0 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 0 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 0 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 2 := by
    have he := nongrowing_balance q L 0 ha (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 15 := by
    have he := nongrowing_balance q L 1 ha (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := nongrowing_balance q L 2 ha (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 3 := by
    have he := nongrowing_balance q L 3 ha (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 14 := by
    have he := nongrowing_balance q L 4 ha (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 8 := by
    have he := nongrowing_balance q L 5 ha (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 3 := by
    have he := nongrowing_balance q L 6 ha (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 16 := by
    have he := nongrowing_balance q L 7 ha (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 12 := by
    have he := nongrowing_balance q L 8 ha (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 0 := by
    have he := nongrowing_balance q L 9 ha (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := nongrowing_balance q L 10 ha (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 0 := by
    have he := nongrowing_balance q L 11 ha (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]

private theorem frame_U15 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10] = [2, 15, 11, 3, 14, 8, 3, 16, 12, 0, 0])
    (hBoundary : backCarry q L 11 = 0) :
    carry q L = 0 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11] = [0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11] = [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10] = [5, 11, 3, 8, 8, 17, 7, 13, 5, 1, 0] := by
  have hq0 : q 0 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hb11 : backCarry q L 11 = 0 := hBoundary
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 0 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 0 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 0 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 5 := by
    have he := nongrowing_balance q L 0 ha (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 11 := by
    have he := nongrowing_balance q L 1 ha (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 3 := by
    have he := nongrowing_balance q L 2 ha (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 8 := by
    have he := nongrowing_balance q L 3 ha (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 8 := by
    have he := nongrowing_balance q L 4 ha (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 17 := by
    have he := nongrowing_balance q L 5 ha (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 7 := by
    have he := nongrowing_balance q L 6 ha (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 13 := by
    have he := nongrowing_balance q L 7 ha (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 5 := by
    have he := nongrowing_balance q L 8 ha (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 1 := by
    have he := nongrowing_balance q L 9 ha (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 0 := by
    have he := nongrowing_balance q L 10 ha (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10]

private theorem frame_R15 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9] = [5, 11, 3, 8, 8, 17, 7, 13, 5, 1])
    (hBoundary : backCarry q L 10 = 0) :
    carry q L = 0 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10] = [0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10] = [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9] = [11, 2, 7, 16, 17, 14, 16, 6, 11, 2] := by
  have hq0 : q 0 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hb10 : backCarry q L 10 = 0 := hBoundary
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 0 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 0 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 0 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 0 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 11 := by
    have he := nongrowing_balance q L 0 ha (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 2 := by
    have he := nongrowing_balance q L 1 ha (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 7 := by
    have he := nongrowing_balance q L 2 ha (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 16 := by
    have he := nongrowing_balance q L 3 ha (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 17 := by
    have he := nongrowing_balance q L 4 ha (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := nongrowing_balance q L 5 ha (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 16 := by
    have he := nongrowing_balance q L 6 ha (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 6 := by
    have he := nongrowing_balance q L 7 ha (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 11 := by
    have he := nongrowing_balance q L 8 ha (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 2 := by
    have he := nongrowing_balance q L 9 ha (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]

private theorem frame_Q15 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9] = [11, 2, 7, 16, 17, 14, 16, 6, 11, 2])
    (hBoundary : backCarry q L 9 = 0) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10] = [0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9] = [1, 0, 0, 1, 1, 1, 1, 0, 1, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9] = [2, 4, 9, 14, 15, 13, 12, 13, 8, 4] := by
  have hq0 : q 0 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hb9 : backCarry q L 9 = 0 := hBoundary
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 0 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 0 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 0 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 2 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 4 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 9 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 14 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 15 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 13 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 12 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 13 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 8 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 4 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]

