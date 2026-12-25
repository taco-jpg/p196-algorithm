import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift

/-!
The original odd source centre has a forced three-column profile in the
SAME two-growth / three-nongrowth history. The centre relation is derived
from the actual first-growth row in the final witness adapter.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre

open DecimalDigits FoldedDecimal
open ZeroGapMarkerState21NineStrip (State21Ports)
open ZeroGapMarkerState21SourceExitLift (SourceExitSupport)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The three central columns of the SAME four rows e,h,k,m. -/
def OriginalCentreProfile (e : Nat → Nat) (N v : Nat) : Prop :=
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  (e v = 17 ∧ e (v+1) = 14 ∧ e (v+2) = 17) ∧
  (h v = 15 ∧ h (v+1) = 10 ∧ h (v+2) = 15) ∧
  (k v = 11 ∧ k (v+1) = 2 ∧ k (v+2) = 11) ∧
  (m v = 2 ∧ m (v+1) = 6 ∧ m (v+2) = 2)

private theorem three_centre_indices (N v : Nat) (hN : N = 2*v+3) :
    v < N ∧ v+1 < N ∧ v+2 < N ∧ N-1-v = v+2 ∧
      N-1-(v+2) = v ∧ N = 2*(v+1)+1 := by
  omega

private theorem coupled_not_nine (A C : Nat) (hc : C+20 = 2*A) :
    A ≠ 9 := by
  omega

/-- The reflected inlet at the left outer column is the carry after the
actual centre column. The centre output reuses odd_center_no_overflow. -/
private theorem three_centre_row
    (q : Nat → Nat) (N v : Nat) (ha : Admissible N q)
    (hc : carry q N = 0) (hlo : carry q v = 0)
    (hN : N = 2*v+3) :
    carry q (N-v) = (q v+(q (v+1)+q v/10)/10)/10 ∧
    nextColumns q N v = q v%10+(q v+(q (v+1)+q v/10)/10)%10 ∧
    nextColumns q N (v+1) = 2*((q (v+1)+q v/10)%10) := by
  obtain ⟨hi, hmid, _, hreflect, _, hNodd⟩ := three_centre_indices N v hN
  have hnext : carry q (v+1) = q v/10 := by
    simpa only [hlo, Nat.add_zero] using
      (folded_carry_transition q N v hi ha.2.2.2.1).1
  have hafter : carry q (v+2) = (q (v+1)+q v/10)/10 := by
    have hh := (folded_carry_transition q N (v+1) hmid ha.2.2.2.1).1
    change carry q (v+2) = (q (v+1)+carry q (v+1))/10 at hh
    simpa only [hnext] using hh
  have hback := (folded_carry_transition q N v hi ha.2.2.2.1).2
  have hout := folded_emission_no_overflow q N v hi ha.2.2.2.1 hc
  have hcOdd : carry q (2*(v+1)+1) = 0 := by
    simpa only [hNodd] using hc
  have hmidout := odd_center_no_overflow q (v+1) hcOdd
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hreflect, hafter] using hback
  · simpa only [hreflect, hlo, Nat.add_zero, hafter] using hout
  · simpa only [← hNodd, hnext] using hmidout

/-- The actual state-21 triple at an original source centre is forced.
The centre coupling belongs to these literal e columns. -/
theorem physical_state21_original_centre_profile
    (e : Nat → Nat) (N v : Nat) (ha : Admissible N e)
    (hc0 : carry e N = 0)
    (hc1 : carry (nextColumns e N) N = 0)
    (hc2 : carry (nextColumns (nextColumns e N) N) N = 0)
    (hsmall : ∀ i, i < N →
      nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9)
    (hp : State21Ports e N v) (hcentre : N = 2*v+3)
    (hcoupled : e (v+1)+20 = 2*e v) :
    OriginalCentreProfile e N v := by
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  obtain ⟨hi, _, hright, _, hmirror, _⟩ := three_centre_indices N v hcentre
  change carry e v = 0 ∧ carry h v = 0 ∧ carry k v = 0 ∧
    carry e (N-v) = 1 ∧ carry h (N-v) = 1 ∧ carry k (N-v) = 1 at hp
  obtain ⟨elo, hlo, klo, ehi, hhi, khi⟩ := hp
  have hcH : carry h N = 0 := hc1
  have hcK : carry k N = 0 := hc2
  have haH : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ha
  have haK : Admissible N k := by
    simpa only [nextWidth, hcH, if_true] using
      NormalizationBridge.admissible_next h N haH
  have haM : Admissible N m := by
    simpa only [nextWidth, hcK, if_true] using
      NormalizationBridge.admissible_next k N haK
  have eData := three_centre_row e N v ha hc0 elo hcentre
  change carry e (N-v) = (e v+(e (v+1)+e v/10)/10)/10 ∧
    h v = e v%10+(e v+(e (v+1)+e v/10)/10)%10 ∧
    h (v+1) = 2*((e (v+1)+e v/10)%10) at eData
  have hData := three_centre_row h N v haH hcH hlo hcentre
  change carry h (N-v) = (h v+(h (v+1)+h v/10)/10)/10 ∧
    k v = h v%10+(h v+(h (v+1)+h v/10)/10)%10 ∧
    k (v+1) = 2*((h (v+1)+h v/10)%10) at hData
  have kData := three_centre_row k N v haK hcK klo hcentre
  change carry k (N-v) = (k v+(k (v+1)+k v/10)/10)/10 ∧
    m v = k v%10+(k v+(k (v+1)+k v/10)/10)%10 ∧
    m (v+1) = 2*((k (v+1)+k v/10)%10) at kData
  have hnine : e v ≠ 9 := coupled_not_nine (e v) (e (v+1)) hcoupled
  have hempty : ∀ i, v ≤ i → i < v → e i = 9 := by
    intro i hvi hiv
    exact False.elim ((Nat.not_lt_of_ge hvi) hiv)
  have hp' : State21Ports e N v := ⟨elo, hlo, klo, ehi, hhi, khi⟩
  obtain ⟨_, _, hlabels⟩ :=
    ZeroGapMarkerState21NineStrip.physical_state21_first_non_nine
      e N v v ha hc0 hc1 hc2 hsmall (Nat.le_refl v) hi hp' hempty hnine
  rcases hlabels with h14 | h17 | h18
  · have hc8 : e (v+1) = 8 := Nat.add_right_cancel
      (show e (v+1)+20 = 8+20 by simpa only [h14] using hcoupled)
    have hh8 : h v = 8 := by simpa only [h14, hc8] using eData.2.1
    have hh18 : h (v+1) = 18 := by simpa only [h14, hc8] using eData.2.2
    have hbad := hData.1
    rw [hhi, hh8, hh18] at hbad
    exact False.elim (Nat.one_ne_zero hbad)
  · have hc14 : e (v+1) = 14 := Nat.add_right_cancel
      (show e (v+1)+20 = 14+20 by simpa only [h17] using hcoupled)
    have hh15 : h v = 15 := by simpa only [h17, hc14] using eData.2.1
    have hh10 : h (v+1) = 10 := by simpa only [h17, hc14] using eData.2.2
    have hk11 : k v = 11 := by simpa only [hh15, hh10] using hData.2.1
    have hk2 : k (v+1) = 2 := by simpa only [hh15, hh10] using hData.2.2
    have hm2 : m v = 2 := by simpa only [hk11, hk2] using kData.2.1
    have hm6 : m (v+1) = 6 := by simpa only [hk11, hk2] using kData.2.2
    have heRight : e (v+2) = 17 := by
      simpa only [hmirror, h17] using ha.2.2.2.1 (v+2) hright
    have hhRight : h (v+2) = 15 := by
      simpa only [hmirror, hh15] using haH.2.2.2.1 (v+2) hright
    have hkRight : k (v+2) = 11 := by
      simpa only [hmirror, hk11] using haK.2.2.2.1 (v+2) hright
    have hmRight : m (v+2) = 2 := by
      simpa only [hmirror, hm2] using haM.2.2.2.1 (v+2) hright
    exact ⟨⟨h17, hc14, heRight⟩, ⟨hh15, hh10, hhRight⟩,
      ⟨hk11, hk2, hkRight⟩, ⟨hm2, hm6, hmRight⟩⟩
  · have hc16 : e (v+1) = 16 := Nat.add_right_cancel
      (show e (v+1)+20 = 16+20 by simpa only [h18] using hcoupled)
    have hh17 : h v = 17 := by simpa only [h18, hc16] using eData.2.1
    have hh14 : h (v+1) = 14 := by simpa only [h18, hc16] using eData.2.2
    have hk15 : k v = 15 := by simpa only [hh17, hh14] using hData.2.1
    have hk10 : k (v+1) = 10 := by simpa only [hh17, hh14] using hData.2.2
    have hm11 : m v = 11 := by simpa only [hk15, hk10] using kData.2.1
    have hmSmall : m v ≤ 9 := hsmall v hi
    have hbad : (11 : Nat) ≤ 9 := by simpa only [hm11] using hmSmall
    exact False.elim ((by decide : ¬ (11 : Nat) ≤ 9) hbad)

private theorem growth_pair_indices (W v : Nat) (hW : W = 2*v+2) :
    v+1 < W ∧ W-v = v+2 ∧ W-1-(v+1) = v ∧ W = 2*(v+1) := by
  omega

private theorem double_growth_coupled (E C G : Nat)
    (hE : E = G+10) (hC : C = 2*G) :
    C+20 = 2*E := by
  omega

/-- The actual even middle pair of g has zero carries on both sides of
its right column. Reuse even_center_overflow and the column equation. -/
private theorem actual_growth_centre_coupling
    (g : Nat → Nat) (W v : Nat) (ha : Admissible W g)
    (hW : W = 2*v+2) (hc : carry g W = 1)
    (hlo : carry g (v+1) = 0) (hhi : carry g (W-v) = 0)
    (hE : nextColumns g W v = g v+10) :
    nextColumns g W (v+1)+20 = 2*nextColumns g W v := by
  obtain ⟨hmid, houter, hreflect, hWeven⟩ := growth_pair_indices W v hW
  have hnext : carry g (v+2) = 0 := by simpa only [houter] using hhi
  have hpair : g (v+1) = g v := by
    simpa only [hreflect] using ha.2.2.2.1 (v+1) hmid
  have hcolumn := column_equation g (v+1)
  change DecimalDigits.output g (v+1)+10*carry g (v+2) =
    g (v+1)+carry g (v+1) at hcolumn
  have houtput : DecimalDigits.output g (v+1) = g v := by
    simpa only [hnext, hlo, hpair, Nat.mul_zero, Nat.add_zero] using hcolumn
  have hext : extended g W (v+1) = g v := by
    simpa only [extended, if_pos hmid] using houtput
  have hcEven : carry g (2*(v+1)) = 1 := by simpa only [hWeven] using hc
  have heven := even_center_overflow g (v+1) hcEven
  have hC : nextColumns g W (v+1) = 2*g v := by
    simpa only [← hWeven, hext] using heven
  exact double_growth_coupled (nextColumns g W v)
    (nextColumns g W (v+1)) (g v) hE hC

private theorem source_centre_indices (L v : Nat) (hL : L = 2*v+1) :
    v < L ∧ v = L-1-v := by
  omega

/-- At the source middle, parity reduces the existing necessary fibres;
no new predecessor enumeration is performed. -/
private theorem source_centre_even_fibre
    (r B a b d : Nat) (hs : SourceExitSupport r 7 B a b d)
    (heven : B%2 = 0) :
    (r = 4 ∧ B = 12) ∨ (r = 5 ∧ B = 2) := by
  unfold SourceExitSupport at hs
  rcases hs with h44 | h47 | h48 | h54 | h57 | h58
  · exact False.elim ((by decide : ¬ (7 : Nat) = 4) h44.2.1)
  · rcases h47.2.2 with h3 | h12
    · have hbad : (3 : Nat)%2 = 0 := by simpa only [h3.1] using heven
      exact False.elim ((by decide : ¬ (3 : Nat)%2 = 0) hbad)
    · exact Or.inl ⟨h47.1, h12.1⟩
  · exact False.elim ((by decide : ¬ (7 : Nat) = 8) h48.2.1)
  · exact False.elim ((by decide : ¬ (7 : Nat) = 4) h54.2.1)
  · rcases h57.2.2 with h2 | h11
    · exact Or.inr ⟨h57.1, h2.1⟩
    · have hbad : (11 : Nat)%2 = 0 := by simpa only [h11.1] using heven
      exact False.elim ((by decide : ¬ (11 : Nat)%2 = 0) hbad)
  · exact False.elim ((by decide : ¬ (7 : Nat) = 8) h58.2.1)

private theorem source_centre_phase
    (t B a b d : Nat)
    (hs : SourceExitSupport (if t%2 = 0 then 4 else 5) 7 B a b d)
    (heven : B%2 = 0) :
    B = (if t%2 = 0 then 12 else 2) := by
  have hf := source_centre_even_fibre
    (if t%2 = 0 then 4 else 5) B a b d hs heven
  by_cases ht : t%2 = 0
  · rw [if_pos ht] at hf ⊢
    rcases hf with h4 | h5
    · exact h4.2
    · exact False.elim ((by decide : ¬ (4 : Nat) = 5) h5.1)
  · rw [if_neg ht] at hf ⊢
    rcases hf with h4 | h5
    · exact False.elim ((by decide : ¬ (5 : Nat) = 4) h4.1)
    · exact h5.2

private theorem six_implies_five (j : Nat) (h : 6 ≤ j) : 5 ≤ j := by
  omega

/-- Preserve the SAME first-exit witness and every source-lift conclusion.
When that witness is the original odd source centre, its four actual
three-column profiles and its parity-dependent source middle are fixed. -/
theorem physical_four_marker_original_source_centre_exit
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
    ∃ v, j+2 ≤ v ∧ 2*v ≤ L ∧ e v ≠ 9 ∧
      (∀ i, j+2 ≤ i → i < v → e i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → State21Ports e N i) ∧
      (∀ i, j+2 ≤ i → i < v →
        nextColumns e N i = 9 ∧
        nextColumns (nextColumns e N) N i = 9 ∧
        nextColumns (nextColumns (nextColumns e N) N) N i = 9) ∧
      (e v = 14 ∨ e v = 17 ∨ e v = 18) ∧
      (∀ i, j+1 ≤ i → i < v → g i = 9) ∧
      (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) ∧
      (∀ i, j ≤ i → i < v →
        q i = (if (i-j)%2 = 0 then 4 else 5)+9*carry q (i+1) ∧
        carry q (i+1) = carry q (L-i)) ∧
      (carry g (v+1) = 0 ∧ e v = g v+10 ∧
        (g v = 4 ∨ g v = 7 ∨ g v = 8)) ∧
      carry q v = carry q (L-v+1) ∧
      g v+10*carry q (v+1) =
        q v+(if (v-1-j)%2 = 0 then 4 else 5)+carry q (L-v) ∧
      SourceExitSupport (if (v-1-j)%2 = 0 then 4 else 5)
        (g v) (q v) (carry q v) (carry q (L-v)) (carry q (v+1)) ∧
      (L = 2*v+1 → OriginalCentreProfile e N v ∧
        q v = (if (v-1-j)%2 = 0 then 12 else 2)) := by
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
  obtain ⟨v, huv, hbound, hnine, hstrip, hports, houtputs, hlabels,
      hgstrip, hgports, hqstrip, hgdata, hqmatch, hsource, hsupport⟩ :=
    ZeroGapMarkerState21SourceExitLift.physical_four_marker_source_exit_lift
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour hc0 hc1 hc2 hsmall hEfour
  change (∀ i, j+2 ≤ i → i ≤ v → State21Ports e N i) at hports
  change (∀ i, j+2 ≤ i → i ≤ v → carry g i = 1 ∧ carry g (W-i) = 0) at hgports
  change carry g (v+1) = 0 ∧ e v = g v+10 ∧
    (g v = 4 ∨ g v = 7 ∨ g v = 8) at hgdata
  change SourceExitSupport (if (v-1-j)%2 = 0 then 4 else 5)
    (g v) (q v) (carry q v) (carry q (L-v)) (carry q (v+1)) at hsupport
  have hcentre :
      L = 2*v+1 → OriginalCentreProfile e N v ∧
        q v = (if (v-1-j)%2 = 0 then 12 else 2) := by
    intro hL
    obtain ⟨_, hW, _, hcg, hN, _, _, _, _, _, _, _, _⟩ :=
      ZeroGapMarkerSecondGrowth.first_marker_two_step_output
        q L j ha h0 h1 h2 h3 (six_implies_five j hj0) hj hx hpre
    change W = L+1 at hW
    change carry g W = 1 at hcg
    change N = L+2 at hN
    have hWcentre : W = 2*v+2 := by
      simpa only [hL, Nat.add_assoc] using hW
    have hNcentre : N = 2*v+3 := by
      simpa only [hL, Nat.add_assoc] using hN
    have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
    have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
    have hgp := hgports v huv (Nat.le_refl v)
    have hcoupled : e (v+1)+20 = 2*e v :=
      actual_growth_centre_coupling g W v ga hWcentre hcg
        hgdata.1 hgp.2 hgdata.2.1
    have hprofile : OriginalCentreProfile e N v :=
      physical_state21_original_centre_profile e N v ea hc0 hc1 hc2
        hsmall (hports v huv (Nat.le_refl v)) hNcentre hcoupled
    have he17 : e v = 17 := hprofile.1.1
    have hg7 : g v = 7 := Nat.add_right_cancel
      (show g v+10 = 7+10 from hgdata.2.1.symm.trans he17)
    have hs : SourceExitSupport (if (v-1-j)%2 = 0 then 4 else 5)
        7 (q v) (carry q v) (carry q (L-v)) (carry q (v+1)) := by
      simpa only [hg7] using hsupport
    obtain ⟨hv, hmirror⟩ := source_centre_indices L v hL
    have heven : q v%2 = 0 := ha.2.2.2.2 v hv hmirror
    exact ⟨hprofile, source_centre_phase (v-1-j) (q v)
      (carry q v) (carry q (L-v)) (carry q (v+1)) hs heven⟩
  exact ⟨v, huv, hbound, hnine, hstrip, hports, houtputs, hlabels,
    hgstrip, hgports, hqstrip, hgdata, hqmatch, hsource, hsupport, hcentre⟩

#print axioms physical_state21_original_centre_profile
#print axioms physical_four_marker_original_source_centre_exit

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre
