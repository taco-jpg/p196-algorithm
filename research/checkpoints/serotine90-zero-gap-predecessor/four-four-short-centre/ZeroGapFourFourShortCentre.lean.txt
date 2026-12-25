import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre

/-!
The shortest remaining four/four source-centre profile has nonzero residue
modulo eleven. The physical bound reuses the accepted same-witness centre
theorems; this source does not prove a new absorption or orbit statement.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem even_power_mod_eleven
    (n : Nat) (hn : n%2 = 0) : 10^n%11 = 1 := by
  have hp := AstraModular.ten_pow_mod99 n
  rw [if_pos hn] at hp
  have hh := congrArg (fun x => x%11) hp
  change (10^n%99)%11 = 1%11 at hh
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] at hh
  exact hh

private theorem value_outer_pair (q : Nat → Nat) (L : Nat) :
    DecimalDigits.value q (L+2) =
      q 0+10*DecimalDigits.value (fun i => q (i+1)) L+q (L+1)*10^(L+1) := by
  change DecimalDigits.value q (L+1)+q (L+1)*10^(L+1) = _
  rw [DecimalDigits.value_shift]

/-- Peel the actual equal outer coefficients of an odd finite word. -/
private theorem outer_pair_mod_eleven
    (q : Nat → Nat) (L : Nat) (he : (L+1)%2 = 0)
    (houter : q (L+1) = q 0) :
    DecimalDigits.value q (L+2)%11 =
      (2*q 0+10*(DecimalDigits.value (fun i => q (i+1)) L%11))%11 := by
  rw [value_outer_pair]
  have hp := even_power_mod_eleven (L+1) he
  rw [Nat.two_mul]
  simp only [Nat.add_mod, Nat.mul_mod, houter, hp, Nat.mod_mod, Nat.mul_one] <;>
    omega

private theorem peel_indices (L i : Nat) (hi : i < L) :
    i+1 < L+2 ∧ (L+2)-1-(i+1) = (L-1-i)+1 := by
  omega

private theorem outer_end_indices (L : Nat) :
    L+1 < L+2 ∧ (L+2)-1-(L+1) = 0 := by
  omega

private theorem symmetric_after_peel
    (q : Nat → Nat) (L : Nat)
    (hs : ∀ i, i < L+2 → q i = q (L+2-1-i)) :
    ∀ i, i < L →
      (fun k => q (k+1)) i = (fun k => q (k+1)) (L-1-i) := by
  intro i hi
  obtain ⟨hnext, hreflect⟩ := peel_indices L i hi
  simpa only [hreflect] using hs (i+1) hnext

private theorem symmetric_outer_ends
    (q : Nat → Nat) (L : Nat)
    (hs : ∀ i, i < L+2 → q i = q (L+2-1-i)) :
    q (L+1) = q 0 := by
  obtain ⟨hi, hreflect⟩ := outer_end_indices L
  simpa only [hreflect] using hs (L+1) hi

private theorem neutral_shell_width (k : Nat) :
    2*(k+1)+5 = (2*k+5)+2 ∧ ((2*k+5)+1)%2 = 0 := by
  omega

private theorem nine_shell_step
    (r : Nat) (hr : r = 0 ∨ r = 3 ∨ r = 4 ∨ r = 7) :
    (18+10*r)%11 = 0 ∨ (18+10*r)%11 = 3 ∨
      (18+10*r)%11 = 4 ∨ (18+10*r)%11 = 7 := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem five_centre_residue
    (q : Nat → Nat) (A : Nat) (hA : A = 5 ∨ A = 14)
    (h0 : q 0 = 4) (h1 : q 1 = A) (h2 : q 2 = 2)
    (h3 : q 3 = A) (h4 : q 4 = 4) :
    DecimalDigits.value q 5%11 = 0 ∨ DecimalDigits.value q 5%11 = 3 ∨
      DecimalDigits.value q 5%11 = 4 ∨ DecimalDigits.value q 5%11 = 7 := by
  rcases hA with rfl | rfl <;>
    simp only [DecimalDigits.value, h0, h1, h2, h3, h4] <;> decide

/-- Arbitrarily many actual symmetric nine-pairs preserve this small
residue invariant around the complete five-column centre. -/
private theorem neutral_shell_residue (k : Nat) :
    ∀ (q : Nat → Nat) (A : Nat),
    (A = 5 ∨ A = 14) →
    (∀ i, i < 2*k+5 → q i = q (2*k+5-1-i)) →
    (∀ i, i < k → q i = 9) →
    q k = 4 → q (k+1) = A → q (k+2) = 2 →
    DecimalDigits.value q (2*k+5)%11 = 0 ∨ DecimalDigits.value q (2*k+5)%11 = 3 ∨
      DecimalDigits.value q (2*k+5)%11 = 4 ∨ DecimalDigits.value q (2*k+5)%11 = 7 := by
  induction k with
  | zero =>
    intro q A hA hs hpre hfour hnext hmiddle
    have hright : q 3 = A :=
      (hs 3 (by decide : (3 : Nat) < 5)).trans hnext
    have hlast : q 4 = 4 :=
      (hs 4 (by decide : (4 : Nat) < 5)).trans hfour
    exact five_centre_residue q A hA hfour hnext hmiddle hright hlast
  | succ k ih =>
    intro q A hA hs hpre hfour hnext hmiddle
    obtain ⟨hwidth, heven⟩ := neutral_shell_width k
    have hs0 : ∀ i, i < (2*k+5)+2 →
        q i = q ((2*k+5)+2-1-i) := by
      simpa only [hwidth] using hs
    have hsInner := symmetric_after_peel q (2*k+5) hs0
    have hpreInner : ∀ i, i < k → (fun a => q (a+1)) i = 9 := by
      intro i hi
      exact hpre (i+1) (Nat.succ_lt_succ hi)
    have hinner := ih (fun i => q (i+1)) A hA hsInner
      hpreInner hfour hnext hmiddle
    have hzero : q 0 = 9 := hpre 0 (Nat.zero_lt_succ k)
    have htop := symmetric_outer_ends q (2*k+5) hs0
    have hp := outer_pair_mod_eleven q (2*k+5) heven htop
    have hpeel : DecimalDigits.value q (2*(k+1)+5)%11 =
        (18+10*(DecimalDigits.value (fun i => q (i+1)) (2*k+5)%11))%11 := by
      simpa only [hwidth, hzero] using hp
    rw [hpeel]
    exact nine_shell_step (DecimalDigits.value (fun i => q (i+1)) (2*k+5)%11) hinner

private theorem outer_parity_steps
    (L : Nat) (he : (L+1)%2 = 0) :
    (L+3)%2 = 0 ∧ (L+5)%2 = 0 := by
  omega

private theorem symmetric_after_three_pairs
    (q : Nat → Nat) (L : Nat)
    (hs : ∀ i, i < L+6 → q i = q (L+6-1-i)) :
    ∀ i, i < L →
      (fun a => q (a+3)) i = (fun a => q (a+3)) (L-1-i) := by
  have hs1 := symmetric_after_peel q (L+4) hs
  have hs2 := symmetric_after_peel (fun i => q (i+1)) (L+2) hs1
  exact symmetric_after_peel (fun i => q (i+2)) L hs2

private theorem fixed_three_pairs_mod_eleven
    (q : Nat → Nat) (L : Nat) (he : (L+1)%2 = 0)
    (hs : ∀ i, i < L+6 → q i = q (L+6-1-i))
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) :
    DecimalDigits.value q (L+6)%11 =
      (18+10*((18+10*((20+10*(DecimalDigits.value (fun i => q (i+3)) L%11))%11))%11))%11 := by
  obtain ⟨he1, he0⟩ := outer_parity_steps L he
  have hs1 := symmetric_after_peel q (L+4) hs
  have hs2 := symmetric_after_peel (fun i => q (i+1)) (L+2) hs1
  have hp0 := outer_pair_mod_eleven q (L+4) he0
    (symmetric_outer_ends q (L+4) hs)
  have hp1 := outer_pair_mod_eleven (fun i => q (i+1)) (L+2) he1
    (symmetric_outer_ends (fun i => q (i+1)) (L+2) hs1)
  have hp2 := outer_pair_mod_eleven (fun i => q (i+2)) L he
    (symmetric_outer_ends (fun i => q (i+2)) L hs2)
  have h01 : DecimalDigits.value q (L+6)%11 =
      (18+10*(DecimalDigits.value (fun i => q (i+1)) (L+4)%11))%11 := by
    simpa only [h0] using hp0
  have h12 : DecimalDigits.value (fun i => q (i+1)) (L+4)%11 =
      (18+10*(DecimalDigits.value (fun i => q (i+2)) (L+2)%11))%11 := by
    simpa only [h1] using hp1
  have h23 : DecimalDigits.value (fun i => q (i+2)) (L+2)%11 =
      (20+10*(DecimalDigits.value (fun i => q (i+3)) L%11))%11 := by
    simpa only [h2] using hp2
  rw [h01, h12, h23]

private theorem fixed_outer_residue
    (r : Nat) (hr : r = 0 ∨ r = 3 ∨ r = 4 ∨ r = 7) :
    (18+10*((18+10*((20+10*r)%11))%11))%11 = 2 ∨
    (18+10*((18+10*((20+10*r)%11))%11))%11 = 5 ∨
    (18+10*((18+10*((20+10*r)%11))%11))%11 = 6 ∨
    (18+10*((18+10*((20+10*r)%11))%11))%11 = 9 := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem short_profile_indices (j : Nat) (hj : 4 ≤ j) :
    (j-3)+3 = j ∧ ((j-3)+1)+3 = j+1 ∧ ((j-3)+2)+3 = j+2 ∧
    2*j+5 = (2*(j-3)+5)+6 ∧ ((2*(j-3)+5)+1)%2 = 0 := by
  omega

private theorem shifted_neutral_indices
    (j i : Nat) (hi : i < j-3) (hi0 : i ≠ 0) :
    4 ≤ i+3 ∧ i+3 < j := by
  omega

/-- The complete symmetric short-centre profile has one of four nonzero
residues. This is a new central five-column calculation, with arbitrary
neutral nine-pairs handled by induction. -/
theorem short_four_four_centre_residue
    (q : Nat → Nat) (j : Nat) (hj : 4 ≤ j)
    (hs : ∀ i, i < 2*j+5 → q i = q (2*j+5-1-i))
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4)
    (hnext : q (j+1) = 5 ∨ q (j+1) = 14)
    (hmiddle : q (j+2) = 2) :
    DecimalDigits.value q (2*j+5)%11 = 2 ∨ DecimalDigits.value q (2*j+5)%11 = 5 ∨
      DecimalDigits.value q (2*j+5)%11 = 6 ∨ DecimalDigits.value q (2*j+5)%11 = 9 := by
  obtain ⟨hmarker, hneighbour, hcentre, hwidth, heven⟩ :=
    short_profile_indices j hj
  have hs0 : ∀ i, i < (2*(j-3)+5)+6 →
      q i = q ((2*(j-3)+5)+6-1-i) := by
    simpa only [hwidth] using hs
  have hsInner := symmetric_after_three_pairs q (2*(j-3)+5) hs0
  have hpreInner : ∀ i, i < j-3 → (fun a => q (a+3)) i = 9 := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      exact h3
    · obtain ⟨hlo, hhi⟩ := shifted_neutral_indices j i hi hi0
      exact hpre (i+3) hlo hhi
  have hfourInner : (fun i => q (i+3)) (j-3) = 4 :=
    (congrArg q hmarker).trans hfour
  have hnextInner : (fun i => q (i+3)) ((j-3)+1) = q (j+1) :=
    congrArg q hneighbour
  have hmiddleInner : (fun i => q (i+3)) ((j-3)+2) = 2 :=
    (congrArg q hcentre).trans hmiddle
  have hr := neutral_shell_residue (j-3) (fun i => q (i+3)) (q (j+1))
    hnext hsInner hpreInner hfourInner hnextInner hmiddleInner
  have hp := fixed_three_pairs_mod_eleven q (2*(j-3)+5) heven hs0 h0 h1 h2
  rw [hwidth, hp]
  exact fixed_outer_residue (DecimalDigits.value (fun i => q (i+3)) (2*(j-3)+5)%11) hr

private theorem strict_exit_lower_width
    (L j v : Nat) (hv : j+2 ≤ v) (hL : 2*v < L) :
    2*j+5 ≤ L := by
  omega

private theorem only_short_width_remains
    (L j : Nat) (hlo : 2*j+5 ≤ L) (hn : ¬ 2*j+6 ≤ L) :
    L = 2*j+5 := by
  omega

private theorem short_exit_geometry
    (L j v : Nat) (hL : L = 2*j+5)
    (hv : j+2 ≤ v) (hbound : 2*v ≤ L) :
    v = j+2 ∧ L = 2*v+1 ∧ v-1-j = 1 := by
  omega

private theorem short_residue_nonzero
    (r : Nat) (hr : r = 2 ∨ r = 5 ∨ r = 6 ∨ r = 9) :
    r ≠ 0 := by
  omega

/-- Divisibility of the complete word excludes its shortest remaining centre
profile in the same source-four / next-four physical history. -/
theorem physical_four_four_centre_bound_mod_eleven
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) (hdiv : 11 ∣ DecimalDigits.value q L) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 →
    2*j+6 ≤ L := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → e (j+1) = 4 → 2*j+6 ≤ L
  intro hc0 hc1 hc2 hsmall hEfour
  have hlower : 2*j+5 ≤ L := by
    obtain ⟨v, hv, hvL, _⟩ :=
      ZeroGapMarkerState21EvenCentre.physical_four_marker_source_strict_centre_exit
        q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
    exact strict_exit_lower_width L j v hv hvL
  by_cases hbound : 2*j+6 ≤ L
  · exact hbound
  · have hL : L = 2*j+5 := only_short_width_remains L j hlower hbound
    obtain ⟨v, hv, hvL, _, _, _, _, _, _, _, _, _, _, _, _, hcentre⟩ :=
      ZeroGapMarkerState21OriginalCentre.physical_four_marker_original_source_centre_exit
        q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
    obtain ⟨hvEq, hLcentre, hphase⟩ := short_exit_geometry L j v hL hv hvL
    have hmiddle : q (j+2) = 2 := by
      have hh := (hcentre hLcentre).2
      rw [hphase] at hh
      simpa only [hvEq, if_neg (by decide : ¬ (1 : Nat)%2 = 0)] using hh
    have hpair :=
      ZeroGapMarkerState21SourceNeighbours.physical_four_marker_source_two_neighbours
        q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
    have hnext : q (j+1) = 5 ∨ q (j+1) = 14 := by
      rcases hpair with hfive | hfourteen
      · exact Or.inl hfive.1
      · exact Or.inr hfourteen.1
    have hsym : ∀ i, i < 2*j+5 → q i = q (2*j+5-1-i) := by
      simpa only [hL] using ha.2.2.2.1
    have hj4 : 4 ≤ j := Nat.le_trans (by decide : (4 : Nat) ≤ 6) hj0
    have hres := short_four_four_centre_residue q j hj4 hsym
      h0 h1 h2 h3 hpre hfour hnext hmiddle
    have hzero : DecimalDigits.value q (2*j+5)%11 = 0 := by
      simpa only [hL] using (Nat.mod_eq_zero_of_dvd hdiv)
    exact False.elim (short_residue_nonzero
      (DecimalDigits.value q (2*j+5)%11) hres hzero)

#print axioms short_four_four_centre_residue
#print axioms physical_four_four_centre_bound_mod_eleven

end P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre
