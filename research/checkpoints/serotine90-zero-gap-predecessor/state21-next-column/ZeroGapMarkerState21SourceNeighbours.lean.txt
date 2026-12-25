import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn

/-!
Two source neighbours are pulled back through the same two growth steps.
The exceptional source pair (14,9) is retained with its actual zero carry.
Only two bounded scalar tables are checked; neither is a graph or seed census.
This complete draft remains outside the active build pending its prerequisites.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem emission_sub (x k y : Nat) (h : x+k = y) : x = y-k := by
  omega

private theorem zero_quotient_small (a b : Nat) (h : (a+b)/10 = 0) :
    a ≤ 9 := by
  omega

private theorem four_emission_cancel (G b c : Nat)
    (h : 4+10*(c+1) = G+14+1+b) :
    4+10*c = G+5+b := by
  omega

set_option synthInstance.maxSize 4096 in
/-- Nineteen source coefficients and two actual binary carry choices. -/
private theorem first_neighbour_finite :
    ∀ (A : Fin 19) (r v : Fin 2),
      let p := A.val/10
      let u := (A.val+r.val)/10
      let G := A.val+4+u-10*p
      let b := (G+v.val)/10
      let c := (G+1)/10
      G+5+b-10*c = 4 →
      (A.val = 5 ∨ A.val = 14) ∧
        G = 9 ∧ c = 1 ∧ b = 0 ∧ v.val = 0 := by
  decide

private theorem first_neighbour_ports
    (A G p r u v b c : Nat)
    (hA : A ≤ 18) (hr : r ≤ 1) (hv : v ≤ 1)
    (hp : p = A/10) (hu : u = (A+r)/10)
    (hb : b = (G+v)/10) (hc : c = (G+1)/10)
    (hG : G+10*p = A+4+u)
    (hE : 4+10*c = G+5+b) :
    (A = 5 ∨ A = 14) ∧ G = 9 ∧ c = 1 ∧ b = 0 ∧ v = 0 := by
  let G0 := A+4+(A+r)/10-10*(A/10)
  have hG0 : G = G0 := by
    dsimp only [G0]
    simpa only [hp, hu] using emission_sub G (10*p) (A+4+u) hG
  have hEsub : G+5+b-10*c = 4 :=
    (emission_sub 4 (10*c) (G+5+b) hE).symm
  have hE0 : G0+5+(G0+v)/10-10*((G0+1)/10) = 4 := by
    simpa only [hb, hc, hG0] using hEsub
  have hf := first_neighbour_finite
    ⟨A, Nat.lt_succ_of_le hA⟩
    ⟨r, Nat.lt_succ_of_le hr⟩
    ⟨v, Nat.lt_succ_of_le hv⟩ hE0
  rcases hf with ⟨hAset, hG09, _, _, hv0⟩
  have hG9 : G = 9 := hG0.trans hG09
  have hc1 : c = 1 := by simpa only [hG9] using hc
  have hv0_nat : v = 0 := hv0
  have hb0 : b = 0 := by simpa only [hG9, hv0_nat] using hb
  exact ⟨hAset, hG9, hc1, hb0, hv0⟩

set_option synthInstance.maxSize 4096 in
/-- Two first-neighbour values, nineteen second coefficients and one inlet. -/
private theorem second_neighbour_finite :
    ∀ (a : Fin 2) (B : Fin 19) (s : Fin 2),
      let A := if a.val = 0 then 5 else 14
      let p := A/10
      let r := (B.val+s.val)/10
      let u := (A+r)/10
      let t := (B.val+p)/10
      let V := B.val+A+p+r-10*(t+u)
      let F := V+10-10*((V+1)/10)
      V ≤ 9 →
      (F = 9 ∨ F = 14 ∨ F = 17 ∨ F = 18) →
      (A = 5 ∧
        (B.val = 2 ∨ B.val = 3 ∨ B.val = 4 ∨
          B.val = 11 ∨ B.val = 12 ∨ B.val = 13)) ∨
      (A = 14 ∧
        (B.val = 2 ∨ B.val = 3 ∨ B.val = 4 ∨ B.val = 9 ∨
          B.val = 11 ∨ B.val = 12 ∨ B.val = 13) ∧
        (B.val = 9 → r = 0)) := by
  decide

/-- The source-pair restriction retains the exceptional (14,9) case.
All quotients and emissions belong to one shared two-growth calculation. -/
theorem source_two_neighbour_restriction
    (A B G V F p r s t u v b c d w : Nat)
    (hA : A ≤ 18) (hB : B ≤ 18)
    (hr : r ≤ 1) (hs : s ≤ 1) (hv : v ≤ 1)
    (hquot : p = A/10 ∧ u = (A+r)/10 ∧
      b = (G+v)/10 ∧ c = (G+1)/10 ∧
      r = (B+s)/10 ∧ t = (B+p)/10 ∧
      v = (V+w)/10 ∧ d = (V+c)/10)
    (hemissions : G+10*p = A+4+u ∧
      4+10*c = G+5+b ∧
      V+10*(t+u) = B+A+p+r ∧
      F+10*(d+b) = V+G+c+v)
    (hFset : F = 9 ∨ F = 14 ∨ F = 17 ∨ F = 18) :
    (A = 5 ∧ (B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 11 ∨ B = 12 ∨ B = 13)) ∨
    (A = 14 ∧
      (B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 9 ∨ B = 11 ∨ B = 12 ∨ B = 13) ∧
      (B = 9 → r = 0)) := by
  rcases hquot with ⟨hp, hu, hb, hc, hrB, ht, hvV, hd⟩
  rcases hemissions with ⟨hG, hE, hV, hF⟩
  obtain ⟨hAset, hG9, hc1, hb0, hv0⟩ :=
    first_neighbour_ports A G p r u v b c
      hA hr hv hp hu hb hc hG hE
  have hVzero : (V+w)/10 = 0 := by
    simpa only [hv0] using hvV.symm
  have hVsmall : V ≤ 9 := zero_quotient_small V w hVzero
  have hFlinear : F+10*((V+1)/10) = V+10 := by
    simpa only [hd, hc1, hb0, hG9, hv0, Nat.add_zero] using hF
  let V0 := B+A+A/10+(B+s)/10 -
    10*((B+A/10)/10+(A+(B+s)/10)/10)
  have hV0 : V = V0 := by
    dsimp only [V0]
    simpa only [hp, hu, hrB, ht] using
      emission_sub V (10*(t+u)) (B+A+p+r) hV
  have hsmall0 : V0 ≤ 9 := by simpa only [hV0] using hVsmall
  have hF0 : F = V0+10-10*((V0+1)/10) := by
    simpa only [hV0] using
      emission_sub F (10*((V+1)/10)) (V+10) hFlinear
  have hallowed :
      V0+10-10*((V0+1)/10) = 9 ∨
      V0+10-10*((V0+1)/10) = 14 ∨
      V0+10-10*((V0+1)/10) = 17 ∨
      V0+10-10*((V0+1)/10) = 18 := by
    simpa only [hF0] using hFset
  rcases hAset with hA5 | hA14
  · subst A
    have hf := second_neighbour_finite (0 : Fin 2)
      ⟨B, Nat.lt_succ_of_le hB⟩ ⟨s, Nat.lt_succ_of_le hs⟩ hsmall0 hallowed
    have hselector : (if (0 : Fin 2).val = 0 then (5 : Nat) else 14) = 5 := rfl
    simpa only [hselector, hrB] using hf
  · subst A
    have hf := second_neighbour_finite (1 : Fin 2)
      ⟨B, Nat.lt_succ_of_le hB⟩ ⟨s, Nat.lt_succ_of_le hs⟩ hsmall0 hallowed
    have hselector : (if (1 : Fin 2).val = 0 then (5 : Nat) else 14) = 14 := rfl
    simpa only [hselector, hrB] using hf

/-- Pull back the next two source coefficients through the SAME physical
history. The (14,9) possibility keeps its actual inward source carry zero. -/
theorem physical_four_marker_source_two_neighbours
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 →
    (q (j+1) = 5 ∧
      (q (j+2) = 2 ∨ q (j+2) = 3 ∨ q (j+2) = 4 ∨
        q (j+2) = 11 ∨ q (j+2) = 12 ∨ q (j+2) = 13)) ∨
    (q (j+1) = 14 ∧
      (q (j+2) = 2 ∨ q (j+2) = 3 ∨ q (j+2) = 4 ∨ q (j+2) = 9 ∨
        q (j+2) = 11 ∨ q (j+2) = 12 ∨ q (j+2) = 13) ∧
      (q (j+2) = 9 → carry q (L-(j+2)) = 0)) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → e (j+1) = 4 → _
  intro hc0 hc1 hc2 hsmall hEfour
  have hFset :=
    ZeroGapMarkerState21NextColumn.physical_four_marker_next_four_next_label
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  change e (j+2) = 9 ∨ e (j+2) = 14 ∨ e (j+2) = 17 ∨ e (j+2) = 18 at hFset
  have hj4 : 4 ≤ j := by omega
  have hj5 : 5 ≤ j := by omega
  obtain ⟨hcq, hW, qp, hcg, _, gp, _, _, _, _, _, _, _⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hj5 hj hx hpre
  obtain ⟨_, _, hgj⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change g j = q j+10 at hgj
  have hiQ1 : j+1 < L := by omega
  have hiQ2 : j+2 < L := by omega
  have hiG1 : j+1 < W := by omega
  have hiG2 : j+2 < W := by omega
  have hpos1 : 0 < j+1 := by omega
  have hpos2 : 0 < j+2 := by omega
  have hpred1 : j+1-1 = j := by omega
  have hpred2 : j+2-1 = j+1 := by omega
  have hLback1 : L-1-(j+1) = L-(j+2) := by omega
  have hLback2 : L-1-(j+2) = L-(j+3) := by omega
  have hWback1 : W-1-(j+1) = W-(j+2) := by omega
  have hWback2 : W-1-(j+2) = W-(j+3) := by omega
  have hLshift1 : L-(j+1)+1 = L-j := by omega
  have hLshift2 : L-(j+2)+1 = L-(j+1) := by omega
  have hWshift1 : W-(j+1)+1 = W-j := by omega
  have hWshift2 : W-(j+2)+1 = W-(j+1) := by omega
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have qb := carry_bounded q L ha.2.2.1
  have gb := carry_bounded g W ga.2.2.1
  have qloj : carry q j = 1 := (qp j hj4 (Nat.le_refl j)).1
  have qhij : carry q (L-j) = 0 := (qp j hj4 (Nat.le_refl j)).2
  have gloj : carry g j = 0 := (gp j hj4 (Nat.le_refl j)).1
  have ghij : carry g (W-j) = 1 := (gp j hj4 (Nat.le_refl j)).2
  have qlo1 : carry q (j+1) = 0 := by
    change (q j+carry q j)/10 = 0
    simpa only [qloj, hfour]
  have glo1 : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    simpa only [gloj, hgj, hfour]
  have qlo2 : carry q (j+2) = q (j+1)/10 := by
    change (q (j+1)+carry q (j+1))/10 = q (j+1)/10
    rw [qlo1, Nat.add_zero]
  have glo2 : carry g (j+2) = (g (j+1)+1)/10 := by
    change (g (j+1)+carry g (j+1))/10 = (g (j+1)+1)/10
    rw [glo1]
  have qback1 : carry q (L-(j+1)) =
      (q (j+1)+carry q (L-(j+2)))/10 := by
    simpa only [hLback1] using
      (folded_carry_transition q L (j+1) hiQ1 ha.2.2.2.1).2
  have qback2 : carry q (L-(j+2)) =
      (q (j+2)+carry q (L-(j+3)))/10 := by
    simpa only [hLback2] using
      (folded_carry_transition q L (j+2) hiQ2 ha.2.2.2.1).2
  have gback1 : carry g (W-(j+1)) =
      (g (j+1)+carry g (W-(j+2)))/10 := by
    simpa only [hWback1] using
      (folded_carry_transition g W (j+1) hiG1 ga.2.2.2.1).2
  have gback2 : carry g (W-(j+2)) =
      (g (j+2)+carry g (W-(j+3)))/10 := by
    simpa only [hWback2] using
      (folded_carry_transition g W (j+2) hiG2 ga.2.2.2.1).2
  have eqG : g (j+1)+10*carry q (j+2) =
      q (j+1)+4+carry q (L-(j+1)) := by
    have hh := next_column_overflow_interior q L (j+1) hpos1 hiQ1 ha.2.2.2.1 hcq
    change g (j+1)+10*(carry q (j+2)+carry q (L-(j+1)+1)) =
      q (j+1)+q (j+1-1)+carry q (j+1)+carry q (L-(j+1)) at hh
    rw [hLshift1, hpred1, qhij, qlo1, hfour, Nat.add_zero] at hh
    exact hh
  have eqE : 4+10*carry g (j+2) =
      g (j+1)+5+carry g (W-(j+1)) := by
    have hh := next_column_overflow_interior g W (j+1) hpos1 hiG1 ga.2.2.2.1 hcg
    change e (j+1)+10*(carry g (j+2)+carry g (W-(j+1)+1)) =
      g (j+1)+g (j+1-1)+carry g (j+1)+carry g (W-(j+1)) at hh
    rw [hWshift1, hpred1, ghij, glo1, hgj, hfour, hEfour] at hh
    exact four_emission_cancel (g (j+1)) (carry g (W-(j+1))) (carry g (j+2)) hh
  have eqV : g (j+2)+10*(carry q (j+3)+carry q (L-(j+1))) =
      q (j+2)+q (j+1)+carry q (j+2)+carry q (L-(j+2)) := by
    have hh := next_column_overflow_interior q L (j+2) hpos2 hiQ2 ha.2.2.2.1 hcq
    change g (j+2)+10*(carry q (j+3)+carry q (L-(j+2)+1)) =
      q (j+2)+q (j+2-1)+carry q (j+2)+carry q (L-(j+2)) at hh
    rw [hLshift2, hpred2] at hh
    exact hh
  have eqF : e (j+2)+10*(carry g (j+3)+carry g (W-(j+1))) =
      g (j+2)+g (j+1)+carry g (j+2)+carry g (W-(j+2)) := by
    have hh := next_column_overflow_interior g W (j+2) hpos2 hiG2 ga.2.2.2.1 hcg
    change e (j+2)+10*(carry g (j+3)+carry g (W-(j+2)+1)) =
      g (j+2)+g (j+2-1)+carry g (j+2)+carry g (W-(j+2)) at hh
    rw [hWshift2, hpred2] at hh
    exact hh
  exact source_two_neighbour_restriction
    (q (j+1)) (q (j+2)) (g (j+1)) (g (j+2)) (e (j+2))
    (carry q (j+2)) (carry q (L-(j+2))) (carry q (L-(j+3)))
    (carry q (j+3)) (carry q (L-(j+1)))
    (carry g (W-(j+2))) (carry g (W-(j+1)))
    (carry g (j+2)) (carry g (j+3)) (carry g (W-(j+3)))
    (ha.2.2.1 (j+1) hiQ1) (ha.2.2.1 (j+2) hiQ2)
    (qb (L-(j+2)) (Nat.sub_le _ _)) (qb (L-(j+3)) (Nat.sub_le _ _))
    (gb (W-(j+2)) (Nat.sub_le _ _))
    ⟨qlo2, qback1, gback1, glo2, qback2, rfl, gback2, rfl⟩
    ⟨eqG, eqE, eqV, eqF⟩ hFset

#print axioms source_two_neighbour_restriction
#print axioms physical_four_marker_source_two_neighbours

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours
