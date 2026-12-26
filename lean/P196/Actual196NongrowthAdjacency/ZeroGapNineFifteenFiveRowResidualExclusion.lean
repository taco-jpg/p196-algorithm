import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates

/-! SOURCE_ONLY_NATIVE_PENDING. Physical arbitrary-width exclusion for the
G/NG/NG/G/NG residual110 history. Every supplied row and finite join is
retained. The complementary NG/G/NG/G/NG history is not excluded here. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowResidualExclusion
open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates
set_option autoImplicit false
set_option Elab.async false

theorem five_row_residual_impossible
    (r q a b p : Nat → Nat) (L j : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+1) a) (hb : Admissible (L+1) b)
    (hp : Admissible (L+2) p)
    (hrG : carry r L = 1) (hqNG : carry q (L+1) = 0)
    (haNG : carry a (L+1) = 0) (hbG : carry b (L+1) = 1)
    (hpNG : carry p (L+2) = 0)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+1 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+1 → nextColumns a (L+1) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+1) k = p k)
    (hgeom : L+2 = 2*j+14) (hj : 4 ≤ j)
    (hInitial : r 0 = 12 ∧ q 0 = 3 ∧ a 0 = 6 ∧ b 0 = 13 ∧ p 0 = 4)
    (hOne : q 1 = 6 ∧ a 1 = 12 ∧ b 1 = 5 ∧ p 1 = 9)
    (hTwo : q 2 = 7 ∧ a 2 = 14 ∧ b 2 = 9 ∧ p 2 = 15)
    (hThree : a 3 = 9 ∧ b 3 = 9 ∧ p 3 = 9)
    (hHead : nextColumns p (L+2) 0 = 9 ∧
      nextColumns p (L+2) 1 = 9 ∧ nextColumns p (L+2) 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p (L+2) i = 9)
    (hTail : nextColumns p (L+2) j = 4 ∧
      nextColumns p (L+2) (j+1) = 17 ∧
      nextColumns p (L+2) (j+2) = 16 ∧
      nextColumns p (L+2) (j+3) = 5 ∧
      nextColumns p (L+2) (j+4) = 9 ∧
      nextColumns p (L+2) (j+5) = 13 ∧
      nextColumns p (L+2) (j+6) = 2) : False := by
  obtain ⟨h12, h23, h34, hEnter, hNine, hT1, hT2, hT3, hT4, hT5, hT6, hT7⟩ :=
    five_row_residual_finite_certificate
  have advance
      (i : Nat) (hi0 : 1 ≤ i) (hi : i < L)
      (source target : StateTree) (out : Nat) (need : CellFilter)
      (hcheck : stepCheck source target out need = true)
      (hs : contains source (actualFive r q a b p L i) = true)
      (hout : nextColumns p (L+2) i = out)
      (hne : need (actualFive r q a b p L i) (r i)
        (carry r (L-(i+1))) (carry q ((L+1)-(i+1)))
        (carry a ((L+1)-(i+1))) (carry b ((L+1)-(i+1)))
        (carry p ((L+2)-(i+1))) = true) :
      contains target (actualFive r q a b p L (i+1)) = true := by
    obtain ⟨hv, hnext⟩ :=
      actual_five_cell_and_next r q a b p L i hr hq ha hb hp
        hrG hqNG haNG hbG hpNG hrq hqa hab hbp hi0 hi
    have ht := checked_transfer source target out need hcheck
      (actualFive r q a b p L i) (r i)
      (carry r (L-(i+1))) (carry q ((L+1)-(i+1)))
      (carry a ((L+1)-(i+1))) (carry b ((L+1)-(i+1)))
      (carry p ((L+2)-(i+1))) hs
      (by simpa only [hout] using hv) hne
    simpa only [hnext] using ht
  rcases hInitial with ⟨hr0, hq0, ha0, hb0, hp0⟩
  have hInitialActual := actual_five_initial r q a b p L hr hq ha hb hp
    hrG hqNG haNG hbG hpNG hrq hqa hab hbp
    hr0 hq0 ha0 hb0 hp0 hHead.1
  have hs1 : contains cut1 (actualFive r q a b p L 1) = true :=
    initial_cut_membership _ hInitialActual
  obtain ⟨hQ1, hA1, hB1, hP1⟩ :=
    actual_five_columns r q a b p L 1 hr hq ha hb
      hrG hqNG haNG hbG hrq hqa hab hbp (by omega) (by omega)
  have hFilter1 : prefixOne (actualFive r q a b p L 1) (r 1)
      (carry r (L-(1+1))) (carry q ((L+1)-(1+1)))
      (carry a ((L+1)-(1+1))) (carry b ((L+1)-(1+1)))
      (carry p ((L+2)-(1+1))) = true := by
    simp only [prefixOne, hQ1, hA1, hB1, hP1,
      hOne.1, hOne.2.1, hOne.2.2.1, hOne.2.2.2]
  have hs2 : contains cut2 (actualFive r q a b p L 2) = true :=
    advance 1 (by omega) (by omega) cut1 cut2 9 prefixOne
      h12 hs1 hHead.2.1 hFilter1
  obtain ⟨hQ2, hA2, hB2, hP2⟩ :=
    actual_five_columns r q a b p L 2 hr hq ha hb
      hrG hqNG haNG hbG hrq hqa hab hbp (by omega) (by omega)
  have hFilter2 : prefixTwo (actualFive r q a b p L 2) (r 2)
      (carry r (L-(2+1))) (carry q ((L+1)-(2+1)))
      (carry a ((L+1)-(2+1))) (carry b ((L+1)-(2+1)))
      (carry p ((L+2)-(2+1))) = true := by
    simp only [prefixTwo, hQ2, hA2, hB2, hP2,
      hTwo.1, hTwo.2.1, hTwo.2.2.1, hTwo.2.2.2]
  have hs3 : contains cut3 (actualFive r q a b p L 3) = true :=
    advance 2 (by omega) (by omega) cut2 cut3 10 prefixTwo
      h23 hs2 hHead.2.2 hFilter2
  obtain ⟨hQ3, hA3, hB3, hP3⟩ :=
    actual_five_columns r q a b p L 3 hr hq ha hb
      hrG hqNG haNG hbG hrq hqa hab hbp (by omega) (by omega)
  have hFilter3 : prefixThree (actualFive r q a b p L 3) (r 3)
      (carry r (L-(3+1))) (carry q ((L+1)-(3+1)))
      (carry a ((L+1)-(3+1))) (carry b ((L+1)-(3+1)))
      (carry p ((L+2)-(3+1))) = true := by
    simp only [prefixThree, hA3, hB3, hP3,
      hThree.1, hThree.2.1, hThree.2.2]
  have hs4 : contains cut4 (actualFive r q a b p L 4) = true :=
    advance 3 (by omega) (by omega) cut3 cut4 9 prefixThree
      h34 hs3 (hNines 3 (by omega) (by omega)) hFilter3
  have hStable4 : contains stableNine (actualFive r q a b p L 4) = true :=
    allStates_of_contains cut4 (contains stableNine)
      (actualFive r q a b p L 4) hEnter hs4
  have reachNine :
      ∀ n, n+4 ≤ j → contains stableNine (actualFive r q a b p L (n+4)) = true := by
    intro n
    induction n with
    | zero => intro _; exact hStable4
    | succ n ih =>
      intro hn
      have hs := ih (by omega)
      exact advance (n+4) (by omega) (by omega) stableNine stableNine 9 keepAll
        hNine hs (hNines (n+4) (by omega) (by omega)) rfl
  have hshift : j-4+4 = j := by omega
  have hAtJ : contains stableNine (actualFive r q a b p L j) = true := by
    simpa only [hshift] using reachNine (j-4) (by omega)
  rcases hTail with ⟨h4, h17, h16, h5, h9, h13, h2⟩
  have hsT1 : contains afterTail1 (actualFive r q a b p L (j+1)) = true :=
    advance j (by omega) (by omega) stableNine afterTail1 4 keepAll
      hT1 hAtJ h4 rfl
  have hsT2 : contains afterTail2 (actualFive r q a b p L (j+2)) = true :=
    advance (j+1) (by omega) (by omega) afterTail1 afterTail2 17 keepAll
      hT2 hsT1 h17 rfl
  have hsT3 : contains afterTail3 (actualFive r q a b p L (j+3)) = true :=
    advance (j+2) (by omega) (by omega) afterTail2 afterTail3 16 keepAll
      hT3 hsT2 h16 rfl
  have hsT4 : contains afterTail4 (actualFive r q a b p L (j+4)) = true :=
    advance (j+3) (by omega) (by omega) afterTail3 afterTail4 5 keepAll
      hT4 hsT3 h5 rfl
  have hsT5 : contains afterTail5 (actualFive r q a b p L (j+5)) = true :=
    advance (j+4) (by omega) (by omega) afterTail4 afterTail5 9 keepAll
      hT5 hsT4 h9 rfl
  have hsT6 : contains afterTail6 (actualFive r q a b p L (j+6)) = true :=
    advance (j+5) (by omega) (by omega) afterTail5 afterTail6 13 keepAll
      hT6 hsT5 h13 rfl
  have hCenter := actual_five_center_compatible r q a b p L j hr hq ha hb hp
    hrG hqNG haNG hbG hpNG hrq hqa hab hbp hgeom
  have hKeepCenter : keepCenter (actualFive r q a b p L (j+6)) (r (j+6))
      (carry r (L-((j+6)+1))) (carry q ((L+1)-((j+6)+1)))
      (carry a ((L+1)-((j+6)+1))) (carry b ((L+1)-((j+6)+1)))
      (carry p ((L+2)-((j+6)+1))) = true := by
    simp [keepCenter, hCenter]
  have hEmpty : contains StateTree.empty (actualFive r q a b p L (j+7)) = true :=
    advance (j+6) (by omega) (by omega) afterTail6 StateTree.empty 2 keepCenter
      hT7 hsT6 h2 hKeepCenter
  change false = true at hEmpty
  cases hEmpty

#print axioms five_row_residual_impossible
end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowResidualExclusion
