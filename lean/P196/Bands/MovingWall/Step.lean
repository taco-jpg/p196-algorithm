import P196.Bands.MovingWall.Norm

/-!
# One reverse-and-add step on a moving-wall template

For `a = a' + 2` and `k = k' + 2`, the canonical digit word `D` of `val b (mwtm B U J V C a k)`
splits into nine blocks whose mirrored lengths match `D.reverse` block-for-block (using the exact
rotation identity `rp Y (n + 1) = Y.take d ++ rp (rotL Y d) n ++ Y.drop d`).  Applying
`List.zipWith_append` yields the exact next template coefficient word

  `mwtm nextB_raw nextU nextJ_raw nextV nextC_raw a' k'`,

independent of `a'` and `k'`.  Trimming `pB` copies of `nextU` from `nextB_raw`, `pJL` copies of
`nextU` and `pJR` copies of `nextV` from `nextJ_raw`, and `pC` copies of `nextV` from both sides
of `nextC_raw` shifts the band counts to `(a + pB + pJL - 2, k + pJR + pC - 2)`.
-/

namespace MovingWall

open Agent120.Neutral LatticeBand

/-- Left rotation of a list by `d` positions. -/
def rotL (Y : List Nat) (d : Nat) : List Nat := Y.drop d ++ Y.take d

theorem length_rotL (Y : List Nat) (d : Nat) : (rotL Y d).length = Y.length := by
  unfold rotL; simp; omega

theorem reverse_take_eq_drop_reverse (Y : List Nat) (d : Nat) (_hd : d ≤ Y.length) :
    (Y.take d).reverse = Y.reverse.drop (Y.length - d) := by
  have hsplit : Y.reverse = (Y.drop d).reverse ++ (Y.take d).reverse := by
    have := congrArg List.reverse (List.take_append_drop d Y).symm
    rw [List.reverse_append] at this
    exact this
  have hlen : (Y.drop d).reverse.length = Y.length - d := by simp
  rw [hsplit, ← hlen, List.drop_left]

theorem reverse_drop_eq_take_reverse (Y : List Nat) (d : Nat) (_hd : d ≤ Y.length) :
    (Y.drop d).reverse = Y.reverse.take (Y.length - d) := by
  have hsplit : Y.reverse = (Y.drop d).reverse ++ (Y.take d).reverse := by
    have := congrArg List.reverse (List.take_append_drop d Y).symm
    rw [List.reverse_append] at this
    exact this
  have hlen : (Y.drop d).reverse.length = Y.length - d := by simp
  rw [hsplit, ← hlen, List.take_left]

theorem reverse_rotL (Y : List Nat) (d : Nat) (hd : d ≤ Y.length) :
    (rotL Y d).reverse = rotL Y.reverse (Y.length - d) := by
  unfold rotL
  rw [List.reverse_append, reverse_take_eq_drop_reverse Y d hd, reverse_drop_eq_take_reverse Y d hd]

theorem rp_split_rot (Y : List Nat) (d : Nat) :
    ∀ n, rp Y (n + 1) = Y.take d ++ (rp (rotL Y d) n ++ Y.drop d)
  | 0 => by simp [rp, List.take_append_drop]
  | n + 1 => by
      have ih := rp_split_rot Y d n
      rw [rp_succ, ih, rp_succ]
      simp only [rotL, ← List.append_assoc]
      rw [List.take_append_drop]

theorem rp_add (W : List Nat) : ∀ m n, rp W (m + n) = rp W m ++ rp W n
  | 0, n => by simp [rp]
  | m + 1, n => by
      rw [show m + 1 + n = (m + n) + 1 by omega, rp_succ, rp_succ, rp_add W m n, List.append_assoc]

theorem zipWith_rp (f : Nat → Nat → Nat) (X Y : List Nat) (hl : X.length = Y.length) :
    ∀ n, List.zipWith f (rp X n) (rp Y n) = rp (List.zipWith f X Y) n
  | 0 => rfl
  | n + 1 => by
      rw [rp_succ, rp_succ, rp_succ, List.zipWith_append hl, zipWith_rp f X Y hl n]

/-! ## Raw next template components (independent of `a`, `k`) -/

def mwNextB (b : Nat) (B U J V C : List Nat) : List Nat :=
  let g := mwGam b B U J V C
  List.zipWith (· + ·) (mwLext b B U)
    ((mwRext b B U J V C).reverse ++ ((mwYUb b B U J V C).drop g).reverse)

def mwNextU (b : Nat) (B U J V C : List Nat) : List Nat :=
  let g := mwGam b B U J V C
  List.zipWith (· + ·) (mwYU b B U) (rotL (mwYUb b B U J V C) g).reverse

def mwNextJ (b : Nat) (B U J V C : List Nat) : List Nat :=
  let g := mwGam b B U J V C
  List.zipWith (· + ·) (mwYU b B U ++ mwMlo b B U J V)
    (((mwYUb b B U J V C).take g).reverse ++
      ((mwMhi b B U J V C).reverse ++ ((mwYVb b B U J V C).drop g).reverse))

def mwNextV (b : Nat) (B U J V C : List Nat) : List Nat :=
  let g := mwGam b B U J V C
  List.zipWith (· + ·) (mwYV b B U J V) (rotL (mwYVb b B U J V C) g).reverse

def mwMidSlice (b : Nat) (B U J V C : List Nat) : List Nat :=
  let g := mwGam b B U J V C
  mwYV b B U J V ++ (mwKmid b B U J V C ++ (mwYVb b B U J V C).take g)

def mwNextC (b : Nat) (B U J V C : List Nat) : List Nat :=
  pairs (mwMidSlice b B U J V C)

/-- Helper: nine-block mirrored zipWith identity. -/
theorem pairs_nine (A1 A2 A3 A4 A5 A6 A7 A8 A9 : List Nat)
    (h1 : A1.length = A9.length) (h2 : A2.length = A8.length)
    (h3 : A3.length = A7.length) (h4 : A4.length = A6.length) :
    pairs (A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ (A6 ++ (A7 ++ (A8 ++ A9)))))))) =
      List.zipWith (· + ·) A1 A9.reverse ++
        (List.zipWith (· + ·) A2 A8.reverse ++
          (List.zipWith (· + ·) A3 A7.reverse ++
            (List.zipWith (· + ·) A4 A6.reverse ++
              (pairs A5 ++
                ((List.zipWith (· + ·) A4 A6.reverse).reverse ++
                  ((List.zipWith (· + ·) A3 A7.reverse).reverse ++
                    ((List.zipWith (· + ·) A2 A8.reverse).reverse ++
                      (List.zipWith (· + ·) A1 A9.reverse).reverse))))))) := by
  unfold pairs
  simp only [List.reverse_append, List.append_assoc]
  rw [List.zipWith_append (by simpa using h1),
    List.zipWith_append (by simpa using h2),
    List.zipWith_append (by simpa using h3),
    List.zipWith_append (by simpa using h4),
    List.zipWith_append (by simp),
    List.zipWith_append (by simpa using h4.symm),
    List.zipWith_append (by simpa using h3.symm),
    List.zipWith_append (by simpa using h2.symm)]
  have s4 : List.zipWith (· + ·) A6 A4.reverse = (List.zipWith (· + ·) A4 A6.reverse).reverse := by
    have := zipWith_add_reverse_swap A4 A6.reverse (by simpa using h4)
    simpa [List.reverse_reverse] using this
  have s3 : List.zipWith (· + ·) A7 A3.reverse = (List.zipWith (· + ·) A3 A7.reverse).reverse := by
    have := zipWith_add_reverse_swap A3 A7.reverse (by simpa using h3)
    simpa [List.reverse_reverse] using this
  have s2 : List.zipWith (· + ·) A8 A2.reverse = (List.zipWith (· + ·) A2 A8.reverse).reverse := by
    have := zipWith_add_reverse_swap A2 A8.reverse (by simpa using h2)
    simpa [List.reverse_reverse] using this
  have s1 : List.zipWith (· + ·) A9 A1.reverse = (List.zipWith (· + ·) A1 A9.reverse).reverse := by
    have := zipWith_add_reverse_swap A1 A9.reverse (by simpa using h1)
    simpa [List.reverse_reverse] using this
  rw [s4, s3, s2, s1]

section
variable {b : Nat} {B U J V C : List Nat}

/-- Exact next pair-word of the moving-wall template for all `a = a' + 2`, `k = k' + 2`. -/
theorem step_mwtm (h : MWHyp b B U J V C) (a' k' : Nat) :
    step b (val b (mwtm B U J V C (a' + 2) (k' + 2))) =
      val b (mwtm (mwNextB b B U J V C) (mwNextU b B U J V C)
        (mwNextJ b B U J V C) (mwNextV b B U J V C) (mwNextC b B U J V C) a' k') := by
  have hb := h.base
  have hg := h.gam_le
  have hu : 0 < U.length := List.length_pos_iff.mpr h.neU
  have hv : 0 < V.length := List.length_pos_iff.mpr h.neV
  have hgu : mwGam b B U J V C ≤ (mwYUb b B U J V C).length := by rw [length_mwYUb]; omega
  have hgv : mwGam b B U J V C ≤ (mwYVb b B U J V C).length := by rw [length_mwYVb]; omega
  rw [step_eq_val_pairs b hb]
  congr 1
  rw [show a' + 2 = (a' + 1) + 1 by omega, show k' + 2 = (k' + 1) + 1 by omega, digits_mwtm h]
  let g := mwGam b B U J V C
  let Lext := mwLext b B U
  let YU := mwYU b B U
  let Mlo := mwMlo b B U J V
  let YV := mwYV b B U J V
  let Kmid := mwKmid b B U J V C
  let YVb := mwYVb b B U J V C
  let Mhi := mwMhi b B U J V C
  let YUb := mwYUb b B U J V C
  let Rext := mwRext b B U J V C
  have hD :
      Lext ++ (rp YU (a' + 1) ++ (Mlo ++ (rp YV (k' + 1) ++ (Kmid ++
        (rp YVb (k' + 1) ++ (Mhi ++ (rp YUb (a' + 1) ++ Rext))))))) =
      Lext ++ (rp YU a' ++ ((YU ++ Mlo) ++ (rp YV k' ++ ((YV ++ (Kmid ++ YVb.take g)) ++
        (rp (rotL YVb g) k' ++ ((YVb.drop g ++ (Mhi ++ YUb.take g)) ++
          (rp (rotL YUb g) a' ++ (YUb.drop g ++ Rext)))))))) := by
    rw [rp_succ' YU a', rp_succ' YV k', rp_split_rot YVb g k', rp_split_rot YUb g a']
    simp [List.append_assoc]
  change pairs (Lext ++ (rp YU (a' + 1) ++ (Mlo ++ (rp YV (k' + 1) ++ (Kmid ++
    (rp YVb (k' + 1) ++ (Mhi ++ (rp YUb (a' + 1) ++ Rext)))))))) = _
  rw [hD]
  have l1 : Lext.length = (YUb.drop g ++ Rext).length := by
    simp only [Lext, YUb, Rext, g, List.length_append, List.length_drop,
      length_mwLext, length_mwYUb, length_mwRext h]; omega
  have l2 : (rp YU a').length = (rp (rotL YUb g) a').length := by
    simp only [YU, YUb, length_rp, length_rotL, length_mwYU, length_mwYUb]
  have l3 : (YU ++ Mlo).length = (YVb.drop g ++ (Mhi ++ YUb.take g)).length := by
    simp only [YU, Mlo, YVb, Mhi, YUb, g, List.length_append, List.length_drop, List.length_take,
      length_mwYU, length_mwMlo, length_mwYVb, length_mwMhi, length_mwYUb]; omega
  have l4 : (rp YV k').length = (rp (rotL YVb g) k').length := by
    simp only [YV, YVb, length_rp, length_rotL, length_mwYV, length_mwYVb]
  rw [pairs_nine _ _ _ _ _ _ _ _ _ l1 l2 l3 l4]
  have eB : List.zipWith (· + ·) Lext (YUb.drop g ++ Rext).reverse = mwNextB b B U J V C := by
    simp [mwNextB, List.reverse_append, Lext, YUb, Rext, g]
  have eU : List.zipWith (· + ·) (rp YU a') (rp (rotL YUb g) a').reverse =
      rp (mwNextU b B U J V C) a' := by
    rw [reverse_rp, zipWith_rp]
    · rfl
    · simp only [YU, YUb, List.length_reverse, length_rotL, length_mwYU, length_mwYUb]
  have eJ : List.zipWith (· + ·) (YU ++ Mlo) (YVb.drop g ++ (Mhi ++ YUb.take g)).reverse =
      mwNextJ b B U J V C := by
    simp [mwNextJ, List.reverse_append, List.append_assoc, YU, Mlo, YVb, Mhi, YUb, g]
  have eV : List.zipWith (· + ·) (rp YV k') (rp (rotL YVb g) k').reverse =
      rp (mwNextV b B U J V C) k' := by
    rw [reverse_rp, zipWith_rp]
    · rfl
    · simp only [YV, YVb, List.length_reverse, length_rotL, length_mwYV, length_mwYVb]
  have eC : pairs (YV ++ (Kmid ++ YVb.take g)) = mwNextC b B U J V C := rfl
  rw [eB, eU, eJ, eV, eC, reverse_rp, reverse_rp]
  rfl

/-- Moving full copies of `U'` and `V'` between `B`, `J`, `C` and the bands `U'^a`, `V'^k`. -/
theorem mwtm_trim (B2 U2 J2 V2 C2 : List Nat) (pB pJL pJR pC a k : Nat) :
    mwtm (B2 ++ rp U2 pB) U2 (rp U2 pJL ++ (J2 ++ rp V2 pJR)) V2
        (rp V2 pC ++ (C2 ++ rp V2.reverse pC)) a k =
      mwtm B2 U2 J2 V2 C2 (a + pB + pJL) (k + pJR + pC) := by
  unfold mwtm
  simp only [List.reverse_append, reverse_rp, List.append_assoc]
  rw [← List.append_assoc (rp U2 pB) (rp U2 a), ← rp_add,
    ← List.append_assoc (rp U2 (pB + a)) (rp U2 pJL), ← rp_add,
    ← List.append_assoc (rp V2 pJR) (rp V2 k), ← rp_add,
    ← List.append_assoc (rp V2 (pJR + k)) (rp V2 pC), ← rp_add,
    ← List.append_assoc (rp V2.reverse pC) (rp V2.reverse k), ← rp_add,
    ← List.append_assoc (rp V2.reverse (pC + k)) (rp V2.reverse pJR), ← rp_add,
    ← List.append_assoc (rp U2.reverse pJL) (rp U2.reverse a), ← rp_add,
    ← List.append_assoc (rp U2.reverse (pJL + a)) (rp U2.reverse pB), ← rp_add]
  have h1 : pB + a + pJL = a + pB + pJL := by omega
  have h2 : pJR + k + pC = k + pJR + pC := by omega
  have h3 : pC + k + pJR = k + pJR + pC := by omega
  have h4 : pJL + a + pB = a + pB + pJL := by omega
  rw [h1, h2, h3, h4]

/-- Unified non-palindrome guard (works for both neutral and absorbing outer bands `U`). -/
theorem not_isPal_mwtm (h : MWHyp b B U J V C) (a' k' : Nat)
    (hnp : (mwLext b B U ++ mwYU b B U).take ((mwRext b B U J V C).length + U.length) ≠
      (mwRext b B U J V C).reverse ++ (mwYUb b B U J V C).reverse) :
    ¬ IsPal b (val b (mwtm B U J V C (a' + 2) (k' + 2))) := by
  unfold IsPal
  rw [show a' + 2 = (a' + 1) + 1 by omega, show k' + 2 = (k' + 1) + 1 by omega, digits_mwtm h]
  intro hpal
  have hg := h.gam_le
  have hu : 0 < U.length := List.length_pos_iff.mpr h.neU
  let m := (mwRext b B U J V C).length + U.length
  have hm_le_L : m ≤ (mwLext b B U ++ mwYU b B U).length := by
    simp only [m, List.length_append, length_mwLext, length_mwYU, length_mwRext h]; omega
  have hm_eq_R : m = ((mwRext b B U J V C).reverse ++ (mwYUb b B U J V C).reverse).length := by
    simp only [m, List.length_append, List.length_reverse, length_mwYUb]
  apply hnp
  have h1 := congrArg (List.take m) hpal
  have hlhs :
      (mwLext b B U ++ (rp (mwYU b B U) (a' + 1) ++ (mwMlo b B U J V ++
        (rp (mwYV b B U J V) (k' + 1) ++ (mwKmid b B U J V C ++
          (rp (mwYVb b B U J V C) (k' + 1) ++ (mwMhi b B U J V C ++
            (rp (mwYUb b B U J V C) (a' + 1) ++ mwRext b B U J V C)))))))).take m =
      (mwLext b B U ++ mwYU b B U).take m := by
    rw [rp_succ (mwYU b B U) a']
    have hassoc :
        mwLext b B U ++ ((mwYU b B U ++ rp (mwYU b B U) a') ++ (mwMlo b B U J V ++
          (rp (mwYV b B U J V) (k' + 1) ++ (mwKmid b B U J V C ++
            (rp (mwYVb b B U J V C) (k' + 1) ++ (mwMhi b B U J V C ++
              (rp (mwYUb b B U J V C) (a' + 1) ++ mwRext b B U J V C))))))) =
        (mwLext b B U ++ mwYU b B U) ++
          (rp (mwYU b B U) a' ++ (mwMlo b B U J V ++
            (rp (mwYV b B U J V) (k' + 1) ++ (mwKmid b B U J V C ++
              (rp (mwYVb b B U J V C) (k' + 1) ++ (mwMhi b B U J V C ++
                (rp (mwYUb b B U J V C) (a' + 1) ++ mwRext b B U J V C))))))) := by
      simp [List.append_assoc]
    rw [hassoc, List.take_append_of_le_length hm_le_L]
  have hrhs :
      (mwLext b B U ++ (rp (mwYU b B U) (a' + 1) ++ (mwMlo b B U J V ++
        (rp (mwYV b B U J V) (k' + 1) ++ (mwKmid b B U J V C ++
          (rp (mwYVb b B U J V C) (k' + 1) ++ (mwMhi b B U J V C ++
            (rp (mwYUb b B U J V C) (a' + 1) ++ mwRext b B U J V C)))))))).reverse.take m =
      (mwRext b B U J V C).reverse ++ (mwYUb b B U J V C).reverse := by
    rw [rp_succ' (mwYUb b B U J V C) a']
    simp only [List.reverse_append, List.append_assoc]
    rw [← List.append_assoc (mwRext b B U J V C).reverse (mwYUb b B U J V C).reverse,
      hm_eq_R, List.take_left]
  rw [hlhs, hrhs] at h1
  exact h1

end

end MovingWall
