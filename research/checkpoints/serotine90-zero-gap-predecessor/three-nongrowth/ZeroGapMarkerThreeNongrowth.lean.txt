import P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth
import P196.Direct196Nongrowth.TripleProductProfiles
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar

/-!
The first low marker after two actual growth steps, followed by three
actual nongrowth steps whose third successor has coefficients at most nine.

The second successor is computed from the same original complete word.
The three zero carries force all three subsequent physical widths to
remain E. The shared product path is the existing actual-profile path.
Only coefficients inside that physical width are converted to Symbols.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerThreeNongrowth

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A nonempty inherited neutral collar restricts the original low marker
to 4, 6, 7, or 8. The empty-collar case j=5 is retained explicitly.
Both earlier growths, their actual carry ports, the second successor,
and all three later nongrowth widths belong to this same source q. -/
theorem first_marker_three_nongrowth_exit
    (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9)
    (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hjlo : 5 ≤ j) (hjhi : j < L-4)
    (hmarker : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let E := nextWidth g W
    carry e E = 0 →
    carry (nextColumns e E) E = 0 →
    carry (nextColumns (nextColumns e E) E) E = 0 →
    (∀ i, i < E →
      nextColumns (nextColumns (nextColumns e E) E) E i ≤ 9) →
    (j = 5 ∨ q j = 4 ∨ q j = 6 ∨ q j = 7 ∨ q j = 8) ∧
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ E = L+2 ∧
    (∀ i, 4 ≤ i → i ≤ j →
      carry q i = 1 ∧ carry q (L-i) = 0) ∧
    (∀ i, 4 ≤ i → i ≤ j →
      carry g i = 0 ∧ carry g (W-i) = 1) ∧
    Admissible E e ∧
    nextWidth e E = E ∧
    nextWidth (nextColumns e E) E = E ∧
    nextWidth (nextColumns (nextColumns e E) E) E = E ∧
    e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 10 ∧ e 3 = 0 ∧ e 4 = 10 ∧
    (∀ i, 5 ≤ i → i < j → e i = 9) ∧ e j = q j := by
  dsimp only
  intro hc0 hc1 hc2 hthird
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let E := nextWidth g W
  obtain ⟨hcq, hW, qports, hcg, hE, gports,
      he0, he1, he2, he3, he4, estrip, emarker⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hjlo hjhi hmarker hpre
  have hW' : W = L+1 := hW
  have hE' : E = L+2 := hE
  have hga : Admissible W g :=
    NormalizationBridge.admissible_next q L ha
  have hea : Admissible E e :=
    NormalizationBridge.admissible_next g W hga
  have hjE : j < E := by omega
  have hce : carry e E = 0 := hc0
  have hcf : carry (nextColumns e E) E = 0 := hc1
  have hch : carry (nextColumns (nextColumns e E) E) E = 0 := hc2
  have hsmall : ∀ i, i < E →
      nextColumns (nextColumns (nextColumns e E) E) E i ≤ 9 := hthird
  have hw0 : nextWidth e E = E := by
    simp only [nextWidth, hce, if_true]
  have hw1 : nextWidth (nextColumns e E) E = E := by
    simp only [nextWidth, hcf, if_true]
  have hw2 : nextWidth (nextColumns (nextColumns e E) E) E = E := by
    simp only [nextWidth, hch, if_true]
  obtain ⟨states, hleft, _, hedges⟩ :=
    _root_.Direct196Nongrowth.TripleProductProfiles.three_nongrowth_product_path
      e E hea.2.2.1 hea.2.2.2.1 hce hcf hch hsmall
  let labels : Nat → _root_.P196.Agent9.InverseFibers.Symbol := fun i =>
    if hi : i < E then
      ⟨e i, by have hb := hea.2.2.1 i hi; omega⟩
    else 0
  have hlabel : ∀ i, i < E → (labels i).val = e i := by
    intro i hi
    simp only [labels, dif_pos hi]
  have hprefix_edges : ∀ i, i ≤ j →
      _root_.Direct196Nongrowth.TripleProduct.edgeB
        (labels i) (states i) (states (i+1)) = true := by
    intro i hi
    have hiE : i < E := by omega
    simpa only [labels, dif_pos hiE] using hedges i hiE
  have hl0 : labels 0 = 1 := by
    apply Fin.ext
    exact (hlabel 0 (by omega)).trans he0
  have hl1 : labels 1 = 0 := by
    apply Fin.ext
    exact (hlabel 1 (by omega)).trans he1
  have hl2 : labels 2 = 10 := by
    apply Fin.ext
    exact (hlabel 2 (by omega)).trans he2
  have hl3 : labels 3 = 0 := by
    apply Fin.ext
    exact (hlabel 3 (by omega)).trans he3
  have hl4 : labels 4 = 10 := by
    apply Fin.ext
    exact (hlabel 4 (by omega)).trans he4
  have hlnines : ∀ i, 5 ≤ i → i < j → labels i = 9 := by
    intro i hilo hihi
    apply Fin.ext
    exact (hlabel i (by omega)).trans (estrip i hilo hihi)
  have hlmarker : (labels j).val = q j :=
    (hlabel j hjE).trans emarker
  have hllow : (labels j).val ≤ 8 := by
    rw [hlmarker]
    exact hmarker
  have hexit : j = 5 ∨ q j = 4 ∨ q j = 6 ∨ q j = 7 ∨ q j = 8 := by
    by_cases hj5 : j = 5
    · exact Or.inl hj5
    · have hj6 : 6 ≤ j := by omega
      obtain ⟨_, _, _, _, _, _, _, _, hallowed⟩ :=
        ZeroGapMarkerTripleCollar.collar_low_marker_exit
          labels states j hleft hprefix_edges
          hl0 hl1 hl2 hl3 hl4 hj6 hlnines hllow
      exact Or.inr (by simpa only [hlmarker] using hallowed)
  exact ⟨hexit, hcq, hW', hcg, hE', qports, gports, hea,
    hw0, hw1, hw2, he0, he1, he2, he3, he4, estrip, emarker⟩

#print axioms first_marker_three_nongrowth_exit

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerThreeNongrowth
