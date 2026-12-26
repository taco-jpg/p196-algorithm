import Lean
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates

/-! SOURCE_ONLY_NATIVE_PENDING.
Same G/NG/NG/NG rows, complete joins and supplied width.
Central-zero alternatives000,010,100 are excluded;17/16 remains.
Earlier certificate bodies are imported through ordinary public Reuse aliases.
The new100 contradiction uses actual a ports; their meeting is derived.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes
open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private abbrev acceptedFrontier : Nat → List StackState := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.frontier
private abbrev acceptedStableNine : List StackState := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.stableNine
private abbrev stepCheck := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.stepCheck
private abbrev afterFour := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.afterFour
private abbrev afterFourEight := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.afterFourEight
private abbrev afterFourSeventeen := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.afterFourSeventeen
private abbrev four_seventeen_ok := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.four_seventeen_ok
private abbrev physical_transfer_reuse := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.physical_transfer_reuse
private abbrev case011_cut3 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case011_cut3
private abbrev case011_cut4 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case011_cut4
private abbrev case011_cut5 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case011_cut5
private abbrev case011_cut6 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case011_cut6
private abbrev case011_step2 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case011_step2
private abbrev case011_step3 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case011_step3
private abbrev case011_step4 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case011_step4
private abbrev case011_step5 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case011_step5
private abbrev case101_cut3 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case101_cut3
private abbrev case101_cut4 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case101_cut4
private abbrev case101_cut5 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case101_cut5
private abbrev case101_cut6 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case101_cut6
private abbrev case101_step2 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case101_step2
private abbrev case101_step3 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case101_step3
private abbrev case101_step4 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case101_step4
private abbrev case101_step5 := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.case101_step5
private abbrev initial_stack := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.initial_stack
private abbrev certificate_at := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.certificate_at
private abbrev stable_certificate := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.stable_certificate
private abbrev physical_transfer := _root_.P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.Reuse.physical_transfer

private theorem zero_zero_central_reject :
    stepCheck (acceptedFrontier 23) [] 2 false = true := by decide

private def case100_cut7 : List StackState := [
  ⟨3, 0, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨3, 0, 1, 1, 0, 0, 1, 1, 1⟩,
  ⟨12, 1, 0, 1, 0, 0, 1, 1, 1⟩,
  ⟨12, 1, 1, 1, 0, 0, 1, 1, 1⟩
]

private theorem one_zero_central_step :
    stepCheck case101_cut6 case100_cut7 2 false = true := by decide

private theorem one_zero_a_ports_differ (s : StackState)
    (hs : s ∈ case100_cut7) : s.aLow ≠ s.aHigh := by
  have ht : case100_cut7.all (fun t => decide (t.aLow ≠ t.aHigh)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) s hs)

private theorem actual_a_central_ports_equal
    (q a b p : Nat → Nat) (L j : Nat) (hgeom : L+1 = 2*j+14) :
    (actualStack q a b p L (j+7)).aLow =
      (actualStack q a b p L (j+7)).aHigh := by
  change carry a (j+7) = carry a ((L+1)-(j+7))
  have hcut : (L+1)-(j+7) = j+7 := by omega
  rw [hcut]

/-- Other central-zero tails cannot follow the SAME supplied growing row
and three nongrowing rows at the stated minimum-gap width. -/
theorem four_predecessor_central_zero_other_than_seventeen_sixteen_impossible
    (q a b p : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (ha : Admissible (L+1) a)
    (hb : Admissible (L+1) b) (hp : Admissible (L+1) p)
    (hgeom : L+1 = 2*j+14) (hj : 14 ≤ j)
    (hqG : carry q L = 1)
    (haNG : carry a (L+1) = 0) (hbNG : carry b (L+1) = 0)
    (hpNG : carry p (L+1) = 0)
    (hqa : ∀ i, i < L+1 → nextColumns q L i = a i)
    (hab : ∀ i, i < L+1 → nextColumns a (L+1) i = b i)
    (hbp : ∀ i, i < L+1 → nextColumns b (L+1) i = p i)
    (hpNine : p 1 = 9)
    (hhead : nextColumns p (L+1) 0 = 9 ∧
      nextColumns p (L+1) 1 = 9 ∧ nextColumns p (L+1) 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p (L+1) i = 9)
    (hTail : nextColumns p (L+1) j = 4 ∧
      ((nextColumns p (L+1) (j+1) = 8 ∧
        (nextColumns p (L+1) (j+2) = 7 ∨
         nextColumns p (L+1) (j+2) = 16)) ∨
       (nextColumns p (L+1) (j+1) = 17 ∧
        nextColumns p (L+1) (j+2) = 7)) ∧
      nextColumns p (L+1) (j+3) = 5 ∧
      nextColumns p (L+1) (j+4) = 9 ∧
      nextColumns p (L+1) (j+5) = 13 ∧
      nextColumns p (L+1) (j+6) = 2) : False := by
  have hRefNines : (List.range 14).all
      (fun i => decide (3 ≤ i → sharedRow 0 i = 9)) = true := by decide
  have hPrefixOut : ∀ i, i < 14 → nextColumns p (L+1) i = sharedRow 0 i := by
    intro i hi
    by_cases hz : i = 0
    · subst hz
      exact hhead.1.trans (by decide)
    by_cases ho : i = 1
    · subst ho
      exact hhead.2.1.trans (by decide)
    by_cases ht : i = 2
    · subst ht
      exact hhead.2.2.trans (by decide)
    have href : 3 ≤ i → sharedRow 0 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp hRefNines) i (List.mem_range.mpr hi))
    exact (hNines i (by omega) (by omega)).trans (href (by omega)).symm
  have hstart := (initial_stack) q a b p L hq ha hb hp
    hqG haNG hbNG hpNG hqa hab hbp hhead.1
  have reachPrefix :
      ∀ n, n ≤ 13 → actualStack q a b p L (n+1) ∈ acceptedFrontier (n+1) := by
    intro n
    induction n with
    | zero => intro _; exact hstart
    | succ n ih =>
      intro hn
      have hs := ih (by omega)
      have hc := (certificate_at) (n+1) (by omega) (by omega)
      have hnine : decide (n+1 = 1) = true → p (n+1) = 9 := by
        intro he
        have heq : n+1 = 1 := of_decide_eq_true he
        simpa only [heq] using hpNine
      exact (physical_transfer) q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (n+1) (by omega) (by omega)
        (acceptedFrontier (n+1)) (acceptedFrontier ((n+1)+1))
        (sharedRow 0 (n+1)) (decide (n+1 = 1)) hc hs
        (hPrefixOut (n+1) (by omega)) hnine
  have h14 := reachPrefix 13 (by decide)
  change actualStack q a b p L 14 ∈ acceptedStableNine at h14
  have reachNine :
      ∀ n, n+14 ≤ j → actualStack q a b p L (n+14) ∈ acceptedStableNine := by
    intro n
    induction n with
    | zero => intro _; exact h14
    | succ n ih =>
      intro hn
      have hs := ih (by omega)
      exact (physical_transfer) q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (n+14) (by omega) (by omega)
        acceptedStableNine acceptedStableNine 9 false
        (stable_certificate) hs
        (hNines (n+14) (by omega) (by omega))
        (by intro h; cases h)
  have hshift : j-14+14 = j := by omega
  have hSuffix0 : actualStack q a b p L j ∈ acceptedFrontier 17 := by
    simpa only [hshift] using reachNine (j-14) (by omega)
  rcases hTail with ⟨h4, hCases, h5, h9, h13, h2⟩
  have hSuffix1 : actualStack q a b p L (j+1) ∈ acceptedFrontier 18 :=
    (physical_transfer) q a b p L hq ha hb hp
      hqG haNG hbNG hpNG hqa hab hbp j (by omega) (by omega)
      (acceptedFrontier 17) (acceptedFrontier 18) (sharedRow 0 17) false
      ((certificate_at) 17 (by decide) (by decide)) hSuffix0
      (h4.trans (by decide)) (by intro h; cases h)
  have hAfterFour : actualStack q a b p L (j+1) ∈ afterFour := hSuffix1
  have hCenter := actual_a_central_ports_equal q a b p L j hgeom
  rcases hCases with ⟨h8, hRest⟩ | ⟨h17, h7⟩
  · have hSuffix2 : actualStack q a b p L (j+2) ∈ acceptedFrontier 19 :=
      (physical_transfer) q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+1) (by omega) (by omega)
        (acceptedFrontier 18) (acceptedFrontier 19) (sharedRow 0 18) false
        ((certificate_at) 18 (by decide) (by decide)) hSuffix1
        (h8.trans (by decide)) (by intro h; cases h)
    rcases hRest with h7 | h16
    · have hSuffix3 :
          actualStack q a b p L (j+3) ∈ acceptedFrontier 20 :=
        (physical_transfer) q a b p L hq ha hb hp hqG haNG hbNG hpNG
          hqa hab hbp (j+2) (by omega) (by omega)
          (acceptedFrontier 19) (acceptedFrontier 20) (sharedRow 0 19) false
          ((certificate_at) 19 (by decide) (by decide)) hSuffix2
          (h7.trans (by decide)) (by intro h; cases h)
      have hSuffix4 :
          actualStack q a b p L (j+4) ∈ acceptedFrontier 21 :=
        (physical_transfer) q a b p L hq ha hb hp hqG haNG hbNG hpNG
          hqa hab hbp (j+3) (by omega) (by omega)
          (acceptedFrontier 20) (acceptedFrontier 21) (sharedRow 0 20) false
          ((certificate_at) 20 (by decide) (by decide)) hSuffix3
          (h5.trans (by decide)) (by intro h; cases h)
      have hSuffix5 :
          actualStack q a b p L (j+5) ∈ acceptedFrontier 22 :=
        (physical_transfer) q a b p L hq ha hb hp hqG haNG hbNG hpNG
          hqa hab hbp (j+4) (by omega) (by omega)
          (acceptedFrontier 21) (acceptedFrontier 22) (sharedRow 0 21) false
          ((certificate_at) 21 (by decide) (by decide)) hSuffix4
          (h9.trans (by decide)) (by intro h; cases h)
      have hSuffix6 :
          actualStack q a b p L (j+6) ∈ acceptedFrontier 23 :=
        (physical_transfer) q a b p L hq ha hb hp hqG haNG hbNG hpNG
          hqa hab hbp (j+5) (by omega) (by omega)
          (acceptedFrontier 22) (acceptedFrontier 23) (sharedRow 0 22) false
          ((certificate_at) 22 (by decide) (by decide)) hSuffix5
          (h13.trans (by decide)) (by intro h; cases h)
      have hEmpty : actualStack q a b p L (j+6+1) ∈ ([] : List StackState) :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+6) (by omega) (by omega)
          (acceptedFrontier 23) [] 2 false zero_zero_central_reject hSuffix6 h2
          (by intro h; cases h)
      cases hEmpty
    · have hm2 : actualStack q a b p L (j+2) ∈ afterFourEight := hSuffix2
      have hm3 : actualStack q a b p L (j+2+1) ∈ case011_cut3 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+2) (by omega) (by omega)
          afterFourEight case011_cut3 16 false case011_step2 hm2 h16
          (by intro h; cases h)
      have hm4 : actualStack q a b p L (j+3+1) ∈ case011_cut4 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+3) (by omega) (by omega)
          case011_cut3 case011_cut4 5 false case011_step3 hm3 h5
          (by intro h; cases h)
      have hm5 : actualStack q a b p L (j+4+1) ∈ case011_cut5 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+4) (by omega) (by omega)
          case011_cut4 case011_cut5 9 false case011_step4 hm4 h9
          (by intro h; cases h)
      have hm6 : actualStack q a b p L (j+5+1) ∈ case011_cut6 :=
        physical_transfer_reuse q a b p L hq ha hb hp
          hqG haNG hbNG hpNG hqa hab hbp (j+5) (by omega) (by omega)
          case011_cut5 case011_cut6 13 false case011_step5 hm5 h13
          (by intro h; cases h)
      change actualStack q a b p L ((j+5)+1) ∈ ([] : List StackState) at hm6
      cases hm6
  · have hm2 : actualStack q a b p L (j+2) ∈ afterFourSeventeen :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+1) (by omega) (by omega)
        afterFour afterFourSeventeen 17 false four_seventeen_ok hAfterFour h17
        (by intro h; cases h)
    have hm3 : actualStack q a b p L ((j+2)+1) ∈ case101_cut3 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+2) (by omega) (by omega)
        afterFourSeventeen case101_cut3 7 false case101_step2 hm2 h7
        (by intro h; cases h)
    have hm4 : actualStack q a b p L (j+3+1) ∈ case101_cut4 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+3) (by omega) (by omega)
        case101_cut3 case101_cut4 5 false case101_step3 hm3 h5
        (by intro h; cases h)
    have hm5 : actualStack q a b p L (j+4+1) ∈ case101_cut5 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+4) (by omega) (by omega)
        case101_cut4 case101_cut5 9 false case101_step4 hm4 h9
        (by intro h; cases h)
    have hm6 : actualStack q a b p L (j+5+1) ∈ case101_cut6 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+5) (by omega) (by omega)
        case101_cut5 case101_cut6 13 false case101_step5 hm5 h13
        (by intro h; cases h)
    have hm7 : actualStack q a b p L (j+6+1) ∈ case100_cut7 :=
      physical_transfer_reuse q a b p L hq ha hb hp
        hqG haNG hbNG hpNG hqa hab hbp (j+6) (by omega) (by omega)
        case101_cut6 case100_cut7 2 false one_zero_central_step hm6 h2
        (by intro h; cases h)
    exact (one_zero_a_ports_differ (actualStack q a b p L (j+7)) hm7) hCenter

#print axioms four_predecessor_central_zero_other_than_seventeen_sixteen_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes
