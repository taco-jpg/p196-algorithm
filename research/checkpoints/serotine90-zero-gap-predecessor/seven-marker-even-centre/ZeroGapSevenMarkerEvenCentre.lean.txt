import P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerNearestCentre

/-!
Necessary middle coefficients at the next even source centre for a seven marker.
All local columns are extracted from the same physical history.  The finite
calculation below evaluates only the ten possible reduced middle coefficients.
The complete physical pullback and a fixed sharpness control follow.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerEvenCentre

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def sixStep (t : Nat × Nat × Nat) (a : Nat) : Nat × Nat × Nat :=
  let A := t.1
  let B := t.2.1
  let C := t.2.2
  let p := (A+a)/10
  let d := (B+p)/10
  let f := (C+d)/10
  let g := (C+f)/10
  let b := (B+g)/10
  ((A+a)%10+(A+b)%10,
   (B+p)%10+(B+g)%10,
   (C+d)%10+(C+f)%10)

private theorem six_indices (N j : Nat) (hN : N = 2*j+6) :
    j < N ∧ j+1 < N ∧ j+2 < N ∧
    N-1-j = j+5 ∧ N-1-(j+1) = j+4 ∧ N-1-(j+2) = j+3 := by
  omega

private theorem actual_six_step
    (q : Nat → Nat) (N j a : Nat) (ha : Admissible N q)
    (hN : N = 2*j+6) (hc : carry q N = 0) (hlo : carry q j = a) :
    (nextColumns q N j, nextColumns q N (j+1), nextColumns q N (j+2)) =
      sixStep (q j, q (j+1), q (j+2)) a := by
  obtain ⟨hj, hj1, hj2, hr0, hr1, hr2⟩ := six_indices N j hN
  have hq3 : q (j+3) = q (j+2) := by
    have hh := ha.2.2.2.1 (j+2) hj2
    rw [hr2] at hh
    exact hh.symm
  have hq4 : q (j+4) = q (j+1) := by
    have hh := ha.2.2.2.1 (j+1) hj1
    rw [hr1] at hh
    exact hh.symm
  have c1 : carry q (j+1) = (q j+a)/10 := by
    change (q j+carry q j)/10 = _
    rw [hlo]
  have c2 : carry q (j+2) = (q (j+1)+(q j+a)/10)/10 := by
    change (q (j+1)+carry q (j+1))/10 = _
    rw [c1]
  have c3 : carry q (j+3) =
      (q (j+2)+(q (j+1)+(q j+a)/10)/10)/10 := by
    change (q (j+2)+carry q (j+2))/10 = _
    rw [c2]
  have c4 : carry q (j+4) =
      (q (j+2)+(q (j+2)+(q (j+1)+(q j+a)/10)/10)/10)/10 := by
    change (q (j+3)+carry q (j+3))/10 = _
    rw [hq3, c3]
  have c5 : carry q (j+5) =
      (q (j+1)+(q (j+2)+(q (j+2)+(q (j+1)+(q j+a)/10)/10)/10)/10)/10 := by
    change (q (j+4)+carry q (j+4))/10 = _
    rw [hq4, c4]
  have ho := folded_emission_no_overflow q N j hj ha.2.2.2.1 hc
  rw [hr0, hlo, c5] at ho
  have hi := folded_emission_no_overflow q N (j+1) hj1 ha.2.2.2.1 hc
  rw [hr1, c1, c4] at hi
  have hm := folded_emission_no_overflow q N (j+2) hj2 ha.2.2.2.1 hc
  rw [hr2, c2, c3] at hm
  exact Prod.ext ho (Prod.ext hi hm)

private def sevenReduced (x : Nat) : Nat := x%10+x/10

private def sevenSeed (r : Nat) : Nat × Nat × Nat :=
  let p := (r+8)/10
  let f := (2*r+p)/10
  let b := (r+7+f)/10
  (7, (r+8)%10+(17+b)%10, (2*r+p)%10+(r+7+f)%10)

private def sevenFinal (r : Nat) : Nat × Nat × Nat :=
  sixStep (sixStep (sixStep (sevenSeed r) 1) 0) 0

set_option synthInstance.maxSize 4096 in
private theorem seven_final_finite :
    ∀ r : Fin 10,
      (sevenFinal r.val).1 ≤ 9 →
      (sevenFinal r.val).2.1 ≤ 9 →
      (sevenFinal r.val).2.2 ≤ 9 →
      r.val = 0 ∨ r.val = 2 ∨ r.val = 4 ∨ r.val = 6 := by
  decide

private theorem seven_final_cases (r : Nat) (hr : r ≤ 9)
    (h0 : (sevenFinal r).1 ≤ 9)
    (h1 : (sevenFinal r).2.1 ≤ 9)
    (h2 : (sevenFinal r).2.2 ≤ 9) :
    r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 := by
  exact seven_final_finite ⟨r, Nat.lt_succ_of_le hr⟩ h0 h1 h2

private theorem reduced_middle_data (x : Nat) (hx : x ≤ 18) :
    (x+x/10)/10 = x/10 ∧
    (x+x/10)%10 = sevenReduced x ∧
    (7+x/10)%10 = 7+x/10 ∧
    sevenReduced x ≤ 9 := by
  unfold sevenReduced
  omega

private theorem reduced_middle_cases (x : Nat) (hx : x ≤ 18)
    (hr : sevenReduced x = 0 ∨ sevenReduced x = 2 ∨
      sevenReduced x = 4 ∨ sevenReduced x = 6) :
    x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 11 ∨ x = 13 ∨ x = 15 := by
  unfold sevenReduced at hr
  omega

private theorem admissible_ng (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hc : carry q N = 0) :
    Admissible N (nextColumns q N) := by
  simpa only [nextWidth, hc, if_true] using
    NormalizationBridge.admissible_next q N ha


private theorem source_middle_indices (L j : Nat) (hL : L = 2*j+4) :
    j+1 < L ∧ j+2 < L ∧ j+3 < L ∧
    L-1-(j+2) = j+1 ∧ L-1-(j+3) = j ∧
    L-(j+1) = j+3 ∧ L = 2*(j+2) := by
  omega

private theorem source_middle_data
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (hL : L = 2*j+4) (hc : carry q L = 1)
    (hq : q j = 7) (hlo : carry q j = 1) :
    nextColumns q L (j+1) = sevenReduced (q (j+1))+7 ∧
    nextColumns q L (j+2) = 2*sevenReduced (q (j+1)) ∧
    sevenReduced (q (j+1)) ≤ 9 := by
  obtain ⟨hj1, hj2, hj3, hr2, hr3, hdel, heven⟩ :=
    source_middle_indices L j hL
  have hx : q (j+1) ≤ 18 := ha.2.2.1 (j+1) hj1
  obtain ⟨hp, hrem, hseven, hr⟩ := reduced_middle_data (q (j+1)) hx
  have hq2 : q (j+2) = q (j+1) := by
    have hh := ha.2.2.2.1 (j+2) hj2
    simpa only [hr2] using hh
  have hq3 : q (j+3) = 7 := by
    have hh := ha.2.2.2.1 (j+3) hj3
    simpa only [hr3, hq] using hh
  have c1 : carry q (j+1) = 0 := by
    change (q j+carry q j)/10 = 0
    simpa only [hq, hlo] using (show (7+1)/10 = (0 : Nat) by decide)
  have c2 : carry q (j+2) = q (j+1)/10 := by
    change (q (j+1)+carry q (j+1))/10 = _
    rw [c1, Nat.add_zero]
  have c3 : carry q (j+3) = q (j+1)/10 := by
    change (q (j+2)+carry q (j+2))/10 = _
    simpa only [hq2, c2] using hp
  have o1 : DecimalDigits.output q (j+1) = q (j+1)%10 := by
    simp only [DecimalDigits.output, c1, Nat.add_zero]
  have o2 : DecimalDigits.output q (j+2) = sevenReduced (q (j+1)) := by
    simpa only [DecimalDigits.output, hq2, c2] using hrem
  have o3 : DecimalDigits.output q (j+3) = 7+q (j+1)/10 := by
    simpa only [DecimalDigits.output, hq3, c3] using hseven
  have hg1 := folded_emission_overflow q L (j+1) hj1 hc
  change nextColumns q L (j+1) =
    DecimalDigits.output q (j+1)+extended q L (L-(j+1)) at hg1
  rw [hdel] at hg1
  have hg1' : nextColumns q L (j+1) =
      q (j+1)%10+(7+q (j+1)/10) := by
    simpa only [extended, hj3, if_pos, o1, o3] using hg1
  have hfirst : nextColumns q L (j+1) = sevenReduced (q (j+1))+7 := by
    simpa only [sevenReduced, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using hg1'
  have hc' : carry q (2*(j+2)) = 1 := by
    simpa only [← heven] using hc
  have hg2 : nextColumns q L (j+2) = 2*extended q L (j+2) := by
    simpa only [← heven] using even_center_overflow q (j+2) hc'
  have hsecond : nextColumns q L (j+2) = 2*sevenReduced (q (j+1)) := by
    simpa only [extended, hj2, if_pos, o2] using hg2
  exact ⟨hfirst, hsecond, hr⟩

private theorem grown_middle_indices (W j : Nat) (hW : W = 2*j+5) :
    j+1 < W ∧ j+2 < W ∧ j+3 < W ∧ j+4 < W ∧
    W-1-(j+3) = j+1 ∧ W-1-(j+4) = j ∧
    W-(j+1) = j+4 ∧ W-(j+2) = j+3 := by
  omega

private theorem grown_middle_data
    (g : Nat → Nat) (W j r : Nat) (ha : Admissible W g)
    (hW : W = 2*j+5) (hc : carry g W = 1)
    (hg0 : g j = 17) (hg1 : g (j+1) = r+7) (hg2 : g (j+2) = 2*r)
    (hlo : carry g j = 0) :
    (nextColumns g W (j+1), nextColumns g W (j+2)) = (sevenSeed r).2 := by
  obtain ⟨hj1, hj2, hj3, hj4, hr3, hr4, hdel1, hdel2⟩ :=
    grown_middle_indices W j hW
  have hg3 : g (j+3) = r+7 := by
    have hh := ha.2.2.2.1 (j+3) hj3
    simpa only [hr3, hg1] using hh
  have hg4 : g (j+4) = 17 := by
    have hh := ha.2.2.2.1 (j+4) hj4
    simpa only [hr4, hg0] using hh
  have c1 : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    simpa only [hg0, hlo] using (show (17+0)/10 = (1 : Nat) by decide)
  have c2 : carry g (j+2) = (r+8)/10 := by
    change (g (j+1)+carry g (j+1))/10 = _
    simp only [hg1, c1, Nat.add_assoc]
  have c3 : carry g (j+3) = (2*r+(r+8)/10)/10 := by
    change (g (j+2)+carry g (j+2))/10 = _
    rw [hg2, c2]
  have c4 : carry g (j+4) = (r+7+(2*r+(r+8)/10)/10)/10 := by
    change (g (j+3)+carry g (j+3))/10 = _
    rw [hg3, c3]
  have hfirst : nextColumns g W (j+1) =
      (r+8)%10+(17+(r+7+(2*r+(r+8)/10)/10)/10)%10 := by
    have hh := folded_emission_overflow g W (j+1) hj1 hc
    simpa only [hdel1, extended, hj4, if_pos, DecimalDigits.output,
      hg1, hg4, c1, c4, Nat.add_assoc] using hh
  have hsecond : nextColumns g W (j+2) =
      (2*r+(r+8)/10)%10+(r+7+(2*r+(r+8)/10)/10)%10 := by
    have hh := folded_emission_overflow g W (j+2) hj2 hc
    simpa only [hdel2, extended, hj3, if_pos, DecimalDigits.output,
      hg2, hg3, c2, c3] using hh
  exact Prod.ext hfirst hsecond

private theorem marker_bounds (L N j : Nat)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hN : N = L+2) :
    4 ≤ j ∧ 5 ≤ j ∧ j < N := by
  omega

/-- At the next even source centre, the complete physical history restricts
the common middle source coefficient to seven values. No divisibility or
ordinary-orbit membership premise is used. -/
theorem physical_seven_marker_even_centre_middle_cases
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hseven : q j = 7) (hL : L = 2*j+4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    q (j+1) = 0 ∨ q (j+1) = 2 ∨ q (j+1) = 4 ∨ q (j+1) = 6 ∨
      q (j+1) = 11 ∨ q (j+1) = 13 ∨ q (j+1) = 15 := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → _
  intro hc0 hc1 hc2 hsmall
  have hj5 : 5 ≤ j := Nat.le_trans (by decide : 5 ≤ 6) hj0
  obtain ⟨hcq, hW, qp, hcg, hN, gp, e0, e1, e2, e3, e4, estrip, emarker⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hj5 hj hx hpre
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  change e j = q j at emarker
  have e7 : e j = 7 := emarker.trans hseven
  obtain ⟨hj4, _, hjN⟩ := marker_bounds L N j hj0 hj hN
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have esmall : e j ≤ 8 := by
    simpa only [e7] using (show (7 : Nat) ≤ 8 by decide)
  obtain ⟨elo, _, hlo, _, klo, _, _⟩ :=
    ZeroGapNonemptyMarkerFourSeven.physical_marker_ports
      e N j hj0 hjN ea.2.2.1 ea.2.2.2.1 hc0 hc1 hc2 hsmall
      e0 e1 e2 e3 e4 estrip esmall
  have qlo : carry q j = 1 := (qp j hj4 (Nat.le_refl j)).1
  have glo : carry g j = 0 := (gp j hj4 (Nat.le_refl j)).1
  obtain ⟨_, _, gmarker⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  change g j = q j+10 at gmarker
  have g17 : g j = 17 := by simpa only [hseven] using gmarker
  have hWcentre : W = 2*j+5 := by
    simpa only [hL, Nat.add_assoc] using hW
  have hNcentre : N = 2*j+6 := by
    simpa only [hL, Nat.add_assoc] using hN
  obtain ⟨g1, g2, hr⟩ := source_middle_data q L j ha hL hcq hseven qlo
  change g (j+1) = sevenReduced (q (j+1))+7 at g1
  change g (j+2) = 2*sevenReduced (q (j+1)) at g2
  have e12 := grown_middle_data g W j (sevenReduced (q (j+1)))
    ga hWcentre hcg g17 g1 g2 glo
  change (e (j+1), e (j+2)) = (sevenSeed (sevenReduced (q (j+1)))).2 at e12
  have edata : (e j, e (j+1), e (j+2)) = sevenSeed (sevenReduced (q (j+1))) :=
    Prod.ext e7 e12
  have haH : Admissible N h := admissible_ng e N ea hc0
  have haK : Admissible N k := admissible_ng h N haH hc1
  have hd := actual_six_step e N j 1 ea hNcentre hc0 elo
  change (h j, h (j+1), h (j+2)) = sixStep (e j, e (j+1), e (j+2)) 1 at hd
  rw [edata] at hd
  have kd := actual_six_step h N j 0 haH hNcentre hc1 hlo
  change (k j, k (j+1), k (j+2)) = sixStep (h j, h (j+1), h (j+2)) 0 at kd
  rw [hd] at kd
  have md := actual_six_step k N j 0 haK hNcentre hc2 klo
  change (m j, m (j+1), m (j+2)) = sixStep (k j, k (j+1), k (j+2)) 0 at md
  rw [kd] at md
  change (m j, m (j+1), m (j+2)) = sevenFinal (sevenReduced (q (j+1))) at md
  obtain ⟨_, hj1N, hj2N, _, _, _⟩ := six_indices N j hNcentre
  have hm0 : (sevenFinal (sevenReduced (q (j+1)))).1 ≤ 9 := by
    rw [← md]
    exact hsmall j hjN
  have hm1 : (sevenFinal (sevenReduced (q (j+1)))).2.1 ≤ 9 := by
    rw [← md]
    exact hsmall (j+1) hj1N
  have hm2 : (sevenFinal (sevenReduced (q (j+1)))).2.2 ≤ 9 := by
    rw [← md]
    exact hsmall (j+2) hj2N
  have hcases := seven_final_cases (sevenReduced (q (j+1))) hr hm0 hm1 hm2
  have hj1L : j+1 < L := (source_middle_indices L j hL).1
  exact reduced_middle_cases (q (j+1)) (ha.2.2.1 (j+1) hj1L) hcases

#print axioms physical_seven_marker_even_centre_middle_cases

-- Append inside namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerEvenCentre.
-- Sole module import: P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerNearestCentre.
-- Uses the already open DecimalDigits and FoldedDecimal namespaces.

/- Complete literal physical control at j=6 and L=16. Each transition below
checks every position of its full successor width; there are no free carries. -/
def sevenSharpRow (k i : Nat) : Nat :=
  let rows : Array (Array Nat) := #[
    #[9, 9, 10, 9, 9, 9, 7, 0, 0, 7, 9, 9, 9, 10, 9, 9],
    #[10, 9, 0, 0, 9, 9, 17, 7, 0, 7, 17, 9, 9, 0, 0, 9, 10],
    #[1, 0, 10, 0, 10, 9, 7, 15, 7, 7, 15, 7, 9, 10, 0, 10, 0, 1],
    #[2, 1, 0, 2, 0, 9, 16, 10, 15, 15, 10, 16, 9, 0, 2, 0, 1, 2],
    #[4, 2, 0, 4, 1, 9, 13, 2, 12, 12, 2, 13, 9, 1, 4, 0, 2, 4],
    #[8, 4, 0, 8, 3, 9, 6, 6, 5, 5, 6, 6, 9, 3, 8, 0, 4, 8]
  ]
  (rows.getD k #[]).getD i 0

def sevenSharpWidth (k : Nat) : Nat :=
  (#[16, 17, 18, 18, 18, 18] : Array Nat).getD k 0

def sevenSharpCarry (k : Nat) : Nat :=
  (#[1, 1, 0, 0, 0] : Array Nat).getD k 0

private theorem seven_sharp_initial_finite :
    ∀ i : Fin 16,
      sevenSharpRow 0 i ≤ 18 ∧
      sevenSharpRow 0 i = sevenSharpRow 0 (16-1-i.val) ∧
      (i.val = 16-1-i.val → sevenSharpRow 0 i % 2 = 0) := by
  decide

private theorem seven_sharp_initial_admissible :
    Admissible 16 (sevenSharpRow 0) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (seven_sharp_initial_finite ⟨i, hi⟩).1
  · intro i hi
    exact (seven_sharp_initial_finite ⟨i, hi⟩).2.1
  · intro i hi hcentre
    exact (seven_sharp_initial_finite ⟨i, hi⟩).2.2 hcentre

/- The nearest-centre bound 2*j+4≤L is attained by a complete admissible
physical history satisfying both eleven-divisibility and nondivisibility by
three. This certificate makes no ordinary-196 reachability assertion. -/
set_option synthInstance.maxSize 4096 in
theorem seven_even_centre_sharp_control :
    Admissible 16 (sevenSharpRow 0) ∧
    (∀ i : Fin 6,
      sevenSharpRow 0 i = (#[9, 9, 10, 9, 9, 9] : Array Nat).getD i 0) ∧
    sevenSharpRow 0 6 = 7 ∧ sevenSharpRow 0 7 = 0 ∧
    (∀ k : Fin 5,
      nextWidth (sevenSharpRow k) (sevenSharpWidth k) =
        sevenSharpWidth (k.val+1) ∧
      carry (sevenSharpRow k) (sevenSharpWidth k) = sevenSharpCarry k ∧
      ∀ i : Fin 18, i.val < sevenSharpWidth (k.val+1) →
        nextColumns (sevenSharpRow k) (sevenSharpWidth k) i =
          sevenSharpRow (k.val+1) i) ∧
    (∀ i : Fin 18, sevenSharpRow 5 i ≤ 9) ∧
    DecimalDigits.value (sevenSharpRow 0) 16 % 11 = 0 ∧
    DecimalDigits.value (sevenSharpRow 0) 16 % 3 = 1 ∧
    (16 : Nat) = 2*6+4 := by
  refine ⟨seven_sharp_initial_admissible, ?_⟩
  decide

#print axioms seven_even_centre_sharp_control

end P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerEvenCentre
