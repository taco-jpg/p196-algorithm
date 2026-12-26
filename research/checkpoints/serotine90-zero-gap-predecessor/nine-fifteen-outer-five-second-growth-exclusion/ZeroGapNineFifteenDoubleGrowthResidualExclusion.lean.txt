import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates

/-! SOURCE_ONLY_NATIVE_PENDING. Arbitrary-width physical exclusion for the
G/G/NG/NG/NG residual history. Every supplied row and finite join is retained.
The final output 2 has no valid successor cell, without any centre filter. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthResidualExclusion
open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthCertificates
set_option autoImplicit false
set_option Elab.async false

theorem double_growth_residual_impossible
    (r q a b p : Nat → Nat) (L j : Nat)
    (hr : Admissible L r) (hq : Admissible (L+1) q)
    (ha : Admissible (L+2) a) (hb : Admissible (L+2) b)
    (hp : Admissible (L+2) p)
    (hrG : carry r L = 1) (hqG : carry q (L+1) = 1)
    (haNG : carry a (L+2) = 0) (hbNG : carry b (L+2) = 0)
    (hpNG : carry p (L+2) = 0)
    (hrq : ∀ k, k < L+1 → nextColumns r L k = q k)
    (hqa : ∀ k, k < L+2 → nextColumns q (L+1) k = a k)
    (hab : ∀ k, k < L+2 → nextColumns a (L+2) k = b k)
    (hbp : ∀ k, k < L+2 → nextColumns b (L+2) k = p k)
    (hj : 5 ≤ j) (hroom : j+6 < L)
    (hInitial : r 0 = 9 ∧ q 0 = 10 ∧ a 0 = 1 ∧ b 0 = 2 ∧ p 0 = 4)
    (hpNine : p 1 = 9)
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
  obtain ⟨h12, h23, h34, h45, hEnter, hNine,
      hT1, hT2, hT3, hT4, hT5, hT6, hT7⟩ :=
    double_growth_residual_finite_certificate
  have advance
      (i : Nat) (hi0 : 1 ≤ i) (hi : i < L)
      (source target : StateTree) (out : Nat) (need : CellFilter)
      (hcheck : stepCheck source target out need = true)
      (hs : contains source (actualDouble r q a b p L i) = true)
      (hout : nextColumns p (L+2) i = out)
      (hne : need (actualDouble r q a b p L i) (r i)
        (carry r (L-(i+1))) (carry q ((L+1)-(i+1)))
        (carry a ((L+2)-(i+1))) (carry b ((L+2)-(i+1)))
        (carry p ((L+2)-(i+1))) = true) :
      contains target (actualDouble r q a b p L (i+1)) = true := by
    obtain ⟨hv, hnext⟩ :=
      actual_double_cell_and_next r q a b p L i hr hq ha hb hp
        hrG hqG haNG hbNG hpNG hrq hqa hab hbp hi0 hi
    have ht := checked_transfer source target out need hcheck
      (actualDouble r q a b p L i) (r i)
      (carry r (L-(i+1))) (carry q ((L+1)-(i+1)))
      (carry a ((L+2)-(i+1))) (carry b ((L+2)-(i+1)))
      (carry p ((L+2)-(i+1))) hs
      (by simpa only [hout] using hv) hne
    simpa only [hnext] using ht
  rcases hInitial with ⟨hr0, hq0, ha0, hb0, hp0⟩
  have hInitialActual := actual_double_initial r q a b p L hr hq ha hb hp
    hrG hqG haNG hbNG hpNG hrq hqa hab hbp
    hr0 hq0 ha0 hb0 hp0 hHead.1
  have hs1 : contains cut1 (actualDouble r q a b p L 1) = true :=
    initial_cut_membership _ hInitialActual
  obtain ⟨hQ1, hA1, hB1, hP1⟩ :=
    actual_double_columns r q a b p L 1 hr hq ha hb
      hrG hqG haNG hbNG hrq hqa hab hbp (by omega) (by omega)
  have hFilter1 : prefixOne (actualDouble r q a b p L 1) (r 1)
      (carry r (L-(1+1))) (carry q ((L+1)-(1+1)))
      (carry a ((L+2)-(1+1))) (carry b ((L+2)-(1+1)))
      (carry p ((L+2)-(1+1))) = true := by
    simp [prefixOne, hP1, hpNine]
  have hs2 : contains cut2 (actualDouble r q a b p L 2) = true :=
    advance 1 (by omega) (by omega) cut1 cut2 9 prefixOne
      h12 hs1 hHead.2.1 hFilter1
  have hs3 : contains cut3 (actualDouble r q a b p L 3) = true :=
    advance 2 (by omega) (by omega) cut2 cut3 10 keepAll
      h23 hs2 hHead.2.2 rfl
  have hs4 : contains cut4 (actualDouble r q a b p L 4) = true :=
    advance 3 (by omega) (by omega) cut3 cut4 9 keepAll
      h34 hs3 (hNines 3 (by omega) (by omega)) rfl
  have hs5 : contains cut5 (actualDouble r q a b p L 5) = true :=
    advance 4 (by omega) (by omega) cut4 cut5 9 keepAll
      h45 hs4 (hNines 4 (by omega) (by omega)) rfl
  have hStable5 : contains stableNine (actualDouble r q a b p L 5) = true :=
    allStates_of_contains cut5 (contains stableNine)
      (actualDouble r q a b p L 5) hEnter hs5
  have reachNine :
      ∀ n, n+5 ≤ j → contains stableNine (actualDouble r q a b p L (n+5)) = true := by
    intro n
    induction n with
    | zero => intro _; exact hStable5
    | succ n ih =>
      intro hn
      have hs := ih (by omega)
      exact advance (n+5) (by omega) (by omega) stableNine stableNine 9 keepAll
        hNine hs (hNines (n+5) (by omega) (by omega)) rfl
  have hshift : j-5+5 = j := by omega
  have hAtJ : contains stableNine (actualDouble r q a b p L j) = true := by
    simpa only [hshift] using reachNine (j-5) (by omega)
  rcases hTail with ⟨h4, h17, h16, h5, h9, h13, h2⟩
  have hsT1 : contains afterTail1 (actualDouble r q a b p L (j+1)) = true :=
    advance j (by omega) (by omega) stableNine afterTail1 4 keepAll
      hT1 hAtJ h4 rfl
  have hsT2 : contains afterTail2 (actualDouble r q a b p L (j+2)) = true :=
    advance (j+1) (by omega) (by omega) afterTail1 afterTail2 17 keepAll
      hT2 hsT1 h17 rfl
  have hsT3 : contains afterTail3 (actualDouble r q a b p L (j+3)) = true :=
    advance (j+2) (by omega) (by omega) afterTail2 afterTail3 16 keepAll
      hT3 hsT2 h16 rfl
  have hsT4 : contains afterTail4 (actualDouble r q a b p L (j+4)) = true :=
    advance (j+3) (by omega) (by omega) afterTail3 afterTail4 5 keepAll
      hT4 hsT3 h5 rfl
  have hsT5 : contains afterTail5 (actualDouble r q a b p L (j+5)) = true :=
    advance (j+4) (by omega) (by omega) afterTail4 afterTail5 9 keepAll
      hT5 hsT4 h9 rfl
  have hsT6 : contains afterTail6 (actualDouble r q a b p L (j+6)) = true :=
    advance (j+5) (by omega) (by omega) afterTail5 afterTail6 13 keepAll
      hT6 hsT5 h13 rfl
  have hEmpty : contains StateTree.empty (actualDouble r q a b p L (j+7)) = true :=
    advance (j+6) (by omega) (by omega) afterTail6 StateTree.empty 2 keepAll
      hT7 hsT6 h2 rfl
  change false = true at hEmpty
  cases hEmpty

#print axioms double_growth_residual_impossible
end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthResidualExclusion
