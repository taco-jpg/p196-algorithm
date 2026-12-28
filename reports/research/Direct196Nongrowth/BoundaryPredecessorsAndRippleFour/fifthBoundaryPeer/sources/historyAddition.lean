
/-! New boundary cases only. All preceding declarations remain byte-identical. -/
private theorem boundary_current_fifth_small (r x u b v : Nat)
    (hBoundary : r = 4 ∨ r = 9) (hxsmall : x ≤ 10)
    (h : GCell r 2 0 0 x u b v) :
    x = r-2 ∧ u = 0 ∧ b = 0 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  rcases hBoundary with rfl | rfl <;> omega

private theorem boundary_fifth_after_zero_cases (r x u b v : Nat)
    (hBoundary : r = 4 ∨ r = 9)
    (h : GCell (r-2) 0 0 0 x u b v) :
    x = r-2 ∨ x = r+7 := by
  obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h
  rcases hBoundary with rfl | rfl <;> omega

theorem numeric_after_five_four_or_nine
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (a e d : Nat → Nat) (V W L r : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (hBoundary : r = 4 ∨ r = 9)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    FifthHistory a e V W L r := by
  obtain ⟨hd0,hd1,hd2,hd3,hd4⟩ := coordinates_five (columnSum d L)
    1 7 15 11 r hcurrent
  let q := columnSum e W
  let p := columnSum a V
  have hinc : P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming q W L 11 := by
    simpa only [hd3] using
      P196.Direct196Nongrowth.Prefix1715SamePredecessor.numeric_after_five
        n t hn ht e d W L he hd (by omega) hd0 hd1 hd2 (by omega)
  obtain ⟨hW4,hLW,hgE,he0,he1,he2,he3add,hcE1,hcE2,hcE3,hcE4,
    hbE1,hbE2,hbE3⟩ := hinc
  have he3 : q 3 = 2 := by omega
  have hwide : 7 ≤ L :=
    four_prefix_width (columnSum d L) L 1 7 15 11
      (NormalizationBridge.canonical_admissible (orbit n t) d L hd)
      ⟨by omega,hd0,hd1,hd2,hd3⟩ (by decide) (by decide) (by decide)
  have hW6 : 6 ≤ W := by omega
  have hshiftE : t-1+1 = t := by omega
  have hstepE : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshiftE]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstepE]
    exact hd
  obtain ⟨hnextE,hcolsE⟩ := next_agrees (orbit n (t-1)) e d W L he hdStep
  have hshiftA : t-2+1 = t-1 := by omega
  have hstepA : step (orbit n (t-2)) = orbit n (t-1) := by
    change orbit n (t-2+1) = orbit n (t-1)
    rw [hshiftA]
  have heStep : Canonical (step (orbit n (t-2))) e W := by
    rw [hstepA]
    exact he
  obtain ⟨hnextA,hcolsA⟩ := next_agrees (orbit n (t-2)) a e V W ha heStep
  have hV5 : 5 ≤ V := by
    have hmax := next_width_le_succ p V
    change nextWidth p V = W at hnextA
    omega
  have hadmE : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hadmA : Admissible V p :=
    NormalizationBridge.canonical_admissible (orbit n (t-2)) a V ha
  have hpraw : PrefixFour (nextColumns p V) (nextWidth p V) 10 6 9 2 := by
    refine ⟨by change 4 ≤ nextWidth (columnSum a V) V; rw [hnextA]; exact hW4,?_,?_,?_,?_⟩
    · exact (hcolsA 0 (by omega)).trans he0
    · exact (hcolsA 1 (by omega)).trans he1
    · exact (hcolsA 2 (by omega)).trans he2
    · exact (hcolsA 3 (by omega)).trans he3
  have hgA : carry p V = 1 := by
    have hb := carry_bounded p V hadmA.2.2.1 V (Nat.le_refl V)
    by_cases hz : carry p V = 0
    · have hbad := nongrowing_10692_inverse p V hadmA hpraw hz
      exact False.elim
        ((numeric_after_three_no_53411 n (t-2) hn (by omega) a V ha) hbad)
    · omega
  have hWV : W = V+1 := by
    have hw : nextWidth p V = V+1 := by
      simp only [nextWidth, hgA, Nat.one_ne_zero, if_false]
    exact hnextA.symm.trans hw
  obtain ⟨hp0,hp1,hbranches⟩ := growing_10692_coordinates p V hadmA hV5 hgA
    ((hcolsA 0 (by omega)).trans he0)
    ((hcolsA 1 (by omega)).trans he1)
    ((hcolsA 2 (by omega)).trans he2)
    ((hcolsA 3 (by omega)).trans he3)
  have hidxE : W-1-4 = W-5 := by omega
  have hsumE : W-4+1 = W-3 := by omega
  have houtE4 : nextColumns q W 4 = r :=
    (hcolsE 4 (by omega)).trans hd4
  have hcellE : GCell r 2 0 0 (q 4) (carry q 5)
      (carry q (W-4)) (carry q (W-5)) := by
    simpa only [hidxE,hsumE,houtE4,he3,hcE4,hbE3]
      using actual_g_cell q W 4 hadmE (by decide) (by omega) hgE
  have hidxA : V-1-4 = V-5 := by omega
  have hsumA : V-4+1 = V-3 := by omega
  have houtA4 : nextColumns p V 4 = q 4 := hcolsA 4 (by omega)
  have hcellA : GCell (q 4) (p 3) (carry p 4) (carry p (V-3))
      (p 4) (carry p 5) (carry p (V-4)) (carry p (V-5)) := by
    simpa only [hidxA,hsumA,houtA4]
      using actual_g_cell p V 4 hadmA (by decide) (by omega) hgA
  have hfifth :
      q 4 = r-2 ∧ carry q 5 = 0 ∧ carry q (W-4) = 0 ∧
      [p 0,p 1,p 2,p 3,p 4] ∈
        [[9,16,2,0,r-2],[9,16,2,0,r+7],
         [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]] := by
    rcases hbranches with
        ⟨hp2,hp3,hc4,hb3⟩ | ⟨hp2,hp3,hc4,hb3⟩ | ⟨hp2,hp3,hc4,hb3,hb4⟩
    · have hc : GCell (q 4) 0 0 0 (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3] using hcellA
      have hbound := fifth_after_zero_bound (q 4) (p 4) (carry p 5)
        (carry p (V-4)) (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4⟩ := boundary_current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hBoundary hbound hcellE
      refine ⟨he4,hc5,hb4,?_⟩
      rw [he4] at hc
      rcases boundary_fifth_after_zero_cases r (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) hBoundary hc with hp4 | hp4
      · simp [hp0,hp1,hp2,hp3,hp4]
      · simp [hp0,hp1,hp2,hp3,hp4]
    · have hc : GCell (q 4) 0 0 0 (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3] using hcellA
      have hbound := fifth_after_zero_bound (q 4) (p 4) (carry p 5)
        (carry p (V-4)) (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4⟩ := boundary_current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hBoundary hbound hcellE
      refine ⟨he4,hc5,hb4,?_⟩
      rw [he4] at hc
      rcases boundary_fifth_after_zero_cases r (p 4) (carry p 5)
          (carry p (V-4)) (carry p (V-5)) hBoundary hc with hp4 | hp4
      · simp [hp0,hp1,hp2,hp3,hp4]
      · simp [hp0,hp1,hp2,hp3,hp4]
    · have hc : GCell (q 4) 9 1 1 (p 4) (carry p 5) 1
          (carry p (V-5)) := by
        simpa only [hp3,hc4,hb3,hb4] using hcellA
      obtain ⟨hbound,hp4add⟩ := fifth_after_nine (q 4) (p 4) (carry p 5)
        (carry p (V-5)) hc
      obtain ⟨he4,hc5,hb4E⟩ := boundary_current_fifth_small r (q 4) (carry q 5)
        (carry q (W-4)) (carry q (W-5)) hBoundary (by omega) hcellE
      have hp4 : p 4 = r+7 := by omega
      refine ⟨he4,hc5,hb4E,?_⟩
      simp [hp0,hp1,hp2,hp3,hp4]
  obtain ⟨he4,hcE5,hbE4,hcases⟩ := hfifth
  refine ⟨hV5,hW6,hWV,hLW,?_,?_,hgA,hcE5,hbE4,hcases⟩
  · exact ⟨hW4,hLW,hgE,he0,he1,he2,he3add,hcE1,hcE2,hcE3,hcE4,
      hbE1,hbE2,hbE3⟩
  · change [q 0,q 1,q 2,q 3,q 4] = [10,6,9,2,r-2]
    simp only [he0,he1,he2,he3,he4]

#print axioms numeric_after_five_four_or_nine
