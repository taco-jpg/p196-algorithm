import P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions

/-!
A narrow state-21 consequence of the adjacent-four physical correlation.
The finite scalar specialization checks 19 * 2^3 cases using ordinary decide.
The physical endpoint keeps one complete source and its literal successors.
Source high carries at N-(j+2) are distinct from image inlets at N-(j+3).
This checkpoint is excluded from the active build until its prerequisites pass.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn

open DecimalDigits FoldedDecimal
open Direct196Nongrowth (image next_column_eq_image)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

set_option synthInstance.maxSize 4096 in
/-- Exactly one scalar column with three zero source low carries and three
unit source high carries; no product graph or word enumeration is used. -/
private theorem state21_finite :
    ∀ (F : Fin 19) (r s t : Fin 2),
      let B := image F.val 0 r.val
      let C := image B 0 s.val
      let D := image C 0 t.val
      (F.val+r.val)/10 = 1 →
      (B+s.val)/10 = 1 →
      (C+t.val)/10 = 1 →
      D ≤ 9 →
      F.val = 9 ∨ F.val = 14 ∨ F.val = 17 ∨ F.val = 18 := by
  decide

/-- A four-value necessary label restriction for the specified scalar carry ports.
The three inward inlets remain shared by their actual successive images. -/
theorem state21_label_restriction
    (F r s t : Nat)
    (hF : F ≤ 18) (hr : r ≤ 1) (hs : s ≤ 1) (ht : t ≤ 1)
    (hfirst : (F+r)/10 = 1)
    (hsecond : (image F 0 r+s)/10 = 1)
    (hthird : (image (image F 0 r) 0 s+t)/10 = 1)
    (hsmall : image (image (image F 0 r) 0 s) 0 t ≤ 9) :
    F = 9 ∨ F = 14 ∨ F = 17 ∨ F = 18 := by
  exact state21_finite
    ⟨F, Nat.lt_succ_of_le hF⟩
    ⟨r, Nat.lt_succ_of_le hr⟩
    ⟨s, Nat.lt_succ_of_le hs⟩
    ⟨t, Nat.lt_succ_of_le ht⟩
    hfirst hsecond hthird hsmall

/-- A previous output nine fixes the next low carry for these two inputs. -/
private theorem low_after_nine
    (a l : Nat) (ha : a = 4 ∨ a = 9) (hl : l ≤ 1)
    (himage : image a l 1 = 9) : (a+l)/10 = 0 := by
  rcases ha with ha | ha <;> subst a <;> unfold image at himage <;> omega

/-- This uses one actual column equation, rather than an independent edge. -/
private theorem actual_low_after_nine
    (q : Nat → Nat) (N i : Nat) (hi : i < N)
    (hbound : ∀ a, a < N → q a ≤ 18)
    (hsym : ∀ a, a < N → q a = q (N-1-a))
    (hc : carry q N = 0)
    (ha : q i = 4 ∨ q i = 9)
    (hhigh : carry q (N-1-i) = 1)
    (hnext : nextColumns q N i = 9) :
    carry q (i+1) = 0 := by
  have hout := next_column_eq_image q N i hi hsym hc
  rw [hhigh] at hout
  have himage : image (q i) (carry q i) 1 = 9 := hout.symm.trans hnext
  have hlow := carry_bounded q N hbound i (Nat.le_of_lt hi)
  change (q i+carry q i)/10 = 0
  exact low_after_nine (q i) (carry q i) ha hlow himage

/-- After the same nonempty first marker four and the next two-growth
coefficient four, the following coefficient lies in this four-value set.
All widths, terminal carries, positions and successive profiles are literal. -/
theorem physical_four_marker_next_four_next_label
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
    e (j+2) = 9 ∨ e (j+2) = 14 ∨ e (j+2) = 17 ∨ e (j+2) = 18 := by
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
  have hforced :=
    ZeroGapMarkerNeighbourRestrictions.physical_four_marker_next_four
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  change h (j+1) = 9 ∧ k (j+1) = 9 ∧ m (j+1) = 9 ∧
    carry e (N-(j+2)) = 1 ∧ carry h (N-(j+2)) = 1 ∧
    carry k (N-(j+2)) = 1 at hforced
  rcases hforced with ⟨hh9, hk9, hm9, heHigh, hhHigh, hkHigh⟩
  have hWL : L ≤ W := by
    change L ≤ if carry q L = 0 then L else L+1
    split <;> omega
  have hNW : W ≤ N := by
    change W ≤ if carry g W = 0 then W else W+1
    split <;> omega
  have hi1 : j+1 < N := by omega
  have hi2 : j+2 < N := by omega
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have ha' : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ea
  have ka : Admissible N k := by
    simpa only [nextWidth, hc1, if_true] using
      NormalizationBridge.admissible_next h N ha'
  have hreflect1 : N-1-(j+1) = N-(j+2) := by omega
  have hreflect2 : N-1-(j+2) = N-(j+3) := by omega
  have elo2 : carry e (j+2) = 0 :=
    actual_low_after_nine e N (j+1) hi1 ea.2.2.1 ea.2.2.2.1 hc0
      (Or.inl hEfour) (by simpa only [hreflect1] using heHigh) hh9
  have hlo2 : carry h (j+2) = 0 :=
    actual_low_after_nine h N (j+1) hi1 ha'.2.2.1 ha'.2.2.2.1 hc1
      (Or.inr hh9) (by simpa only [hreflect1] using hhHigh) hk9
  have klo2 : carry k (j+2) = 0 :=
    actual_low_after_nine k N (j+1) hi1 ka.2.2.1 ka.2.2.2.1 hc2
      (Or.inr hk9) (by simpa only [hreflect1] using hkHigh) hm9
  have outH := next_column_eq_image e N (j+2) hi2 ea.2.2.2.1 hc0
  change h (j+2) =
    image (e (j+2)) (carry e (j+2)) (carry e (N-1-(j+2))) at outH
  rw [elo2, hreflect2] at outH
  have outK := next_column_eq_image h N (j+2) hi2 ha'.2.2.2.1 hc1
  change k (j+2) =
    image (h (j+2)) (carry h (j+2)) (carry h (N-1-(j+2))) at outK
  rw [hlo2, hreflect2, outH] at outK
  have outM := next_column_eq_image k N (j+2) hi2 ka.2.2.2.1 hc2
  change m (j+2) =
    image (k (j+2)) (carry k (j+2)) (carry k (N-1-(j+2))) at outM
  rw [klo2, hreflect2, outK] at outM
  have backE := (folded_carry_transition e N (j+2) hi2 ea.2.2.2.1).2
  change carry e (N-(j+2)) =
    (e (j+2)+carry e (N-1-(j+2)))/10 at backE
  rw [heHigh, hreflect2] at backE
  have backH := (folded_carry_transition h N (j+2) hi2 ha'.2.2.2.1).2
  change carry h (N-(j+2)) =
    (h (j+2)+carry h (N-1-(j+2)))/10 at backH
  rw [hhHigh, hreflect2, outH] at backH
  have backK := (folded_carry_transition k N (j+2) hi2 ka.2.2.2.1).2
  change carry k (N-(j+2)) =
    (k (j+2)+carry k (N-1-(j+2)))/10 at backK
  rw [hkHigh, hreflect2, outK] at backK
  have hlast := hsmall (j+2) hi2
  rw [outM] at hlast
  exact state21_label_restriction (e (j+2))
    (carry e (N-(j+3))) (carry h (N-(j+3))) (carry k (N-(j+3)))
    (ea.2.2.1 (j+2) hi2)
    (carry_bounded e N ea.2.2.1 (N-(j+3)) (Nat.sub_le _ _))
    (carry_bounded h N ha'.2.2.1 (N-(j+3)) (Nat.sub_le _ _))
    (carry_bounded k N ka.2.2.1 (N-(j+3)) (Nat.sub_le _ _))
    backE.symm backH.symm backK.symm hlast

#print axioms state21_label_restriction
#print axioms physical_four_marker_next_four_next_label

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn
