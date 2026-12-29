import P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth
import P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth
import P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Retain both complete supplied full22 fifth-profile results and a complete
SAME six-witness ancestor packet. Its G3 in{15,16} branch has six matched
S4/Q4/U4 profiles and the SAME incoming B4=S4+10.
No new actual premise, predecessor choice, parity claim or terminal bound. -/
namespace P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthAncestors
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000Terminal100FourthLow
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineSecondPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineCorrelatedFourth
open P196.Direct196Nongrowth.TerminalTenNineNineRefinedFourth
open P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink
open P196.Direct196Nongrowth.Earlier000Terminal100UpstreamFourth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000Terminal100HighFourthAncestors
open P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts
open P196.Direct196Nongrowth.Earlier000FifteenFifth
open P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthPhysical
open P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth
open P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 600000

def TwelveFifthAncestorLink
    (s q u b : Nat → Nat) (J K g3 : Nat) : Prop :=
    (g3 = 15 ∨ g3 = 16) →
    TwelveFifthProfiles (s 4) (q 4) (u 4)
      (carry s (J - 5)) (carry q (K - 4)) ∧
    b 4 = s 4 + 10 ∧ s 4 ≤ 6 ∧
    (b 4 = 10 ∨ b 4 = 12 ∨ b 4 = 14 ∨ b 4 = 15 ∨ b 4 = 16) ∧
    (g3 = 15 →
      u 4 = 9 ∧
      ((q 4 = 5 ∧ s 4 = 2 ∧ b 4 = 12 ∧
        carry s (J - 5) = 0 ∧ carry q (K - 4) = 0) ∨
       (q 4 = 14 ∧ s 4 = 6 ∧ b 4 = 16 ∧
        carry s (J - 5) = 1 ∧ carry q (K - 4) = 1)))

private theorem high_case_second_one (g h d1 d2 : Nat)
    (hRef : RefinedFourthScalars g h d1 d2)
    (hCase : g = 15 ∨ g = 16) : d2 = 1 := by
  rcases hRef with hLow | hZero | hOne
  · rcases hLow.2.2.2 with hg | hg | hg | hg | hg <;>
      rcases hCase with h15 | h16 <;> omega
  · rcases hZero.2.2.2 with hg | hg | hg <;>
      rcases hCase with h15 | h16 <;> omega
  · exact hOne.2.2.1

private theorem high_case_twelve
    (s q u b : Nat → Nat) (J H g3 h d1 d2 : Nat)
    (hLink : TerminalHighAncestorLink s q u b J H g3 h d1 d2)
    (hDOne : d2 = 1) (hCase : g3 = 15 ∨ g3 = 16) :
    s 3 = 12 := by
  rcases (hLink hDOne).2.2 with h13 | hLarge
  · have hBad := h13.2.2.2.1
    rcases hCase with h15 | h16 <;> omega
  · exact hLarge.1

private theorem profiles_incoming_values
    (s q u x y b : Nat)
    (hP : TwelveFifthProfiles s q u x y) (hB : b = s + 10) :
    b = 10 ∨ b = 12 ∨ b = 14 ∨ b = 15 ∨ b = 16 := by
  rcases hP with h1 | h2 | h3 | h4 | h5 | h6
  · have hs := h1.2.2.1
    omega
  · have hs := h2.2.2.1
    omega
  · have hs := h3.2.2.1
    omega
  · have hs := h4.2.2.1
    omega
  · have hs := h5.2.2.1
    omega
  · have hs := h6.2.2.1
    omega

private theorem profiles_incoming_nine
    (s q u x y b : Nat)
    (hP : TwelveFifthProfiles s q u x y)
    (hB : b = s + 10) (hU : u = 9) :
    u = 9 ∧
    ((q = 5 ∧ s = 2 ∧ b = 12 ∧ x = 0 ∧ y = 0) ∨
     (q = 14 ∧ s = 6 ∧ b = 16 ∧ x = 1 ∧ y = 1)) := by
  rcases hP with h1 | h2 | h3 | h4 | h5 | h6
  · have hu := h1.1
    omega
  · have hu := h2.1
    omega
  · have hu := h3.1
    omega
  · have hu := h4.1
    omega
  · rcases h5 with ⟨_, hq, hs, hx, hy⟩
    exact ⟨hU, Or.inl ⟨hq, hs, by omega, hx, hy⟩⟩
  · rcases h6 with ⟨_, hq, hs, hx, hy⟩
    exact ⟨hU, Or.inr ⟨hq, hs, by omega, hx, hy⟩⟩

theorem actual196000_terminal100_twelve_fifth_ancestors
    (T L W Z : Nat) (p g d : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 1)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0)
    (hG : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9)
    (hcG : carry (columnSum g W) W = 1)
    (hlater : ∀ s, T - 3 < s → s ≤ T → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0)
    (hD2 : columnSum d Z 2 ≤ 9) 
    (hD3 : columnSum d Z 3 ≤ 9) :
    (((((((PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalFourthClassification (columnSum g W) (columnSum d Z) W) ∧
    (PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalSecondClassification (columnSum g W) (columnSum d Z) W) ∧
    CorrelatedFourthScalars (columnSum g W 3)
      (carry (columnSum g W) (W - 4)) (carry (columnSum g W) (W - 3))
      (columnSum d Z 1) (columnSum d Z 2)) ∧
    RefinedFourthScalars (columnSum g W 3) (carry (columnSum g W) (W - 3))
      (columnSum d Z 1) (columnSum d Z 2)) ∧
    TerminalAncestorFourthLink (columnSum p L 3) (columnSum g W 3)
      (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
    (((TerminalFourthNineContract T L W Z p g d ∧
    (∃ a K e J,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
    (∃ a K e J b H,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5))) ∧
    (∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum d Z 2 = 1 →
       HighFourthPorts (u 3) (v 3) (r 3) (columnSum g W 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
       HighFourthFifthBounds u v r (columnSum g W 3))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum g W 3 = 15 →
       FifteenFifthEquations (u 4) (v 4) (r 4) (columnSum g W 4)
         (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) ∧
       u 4 = 9 ∧ v 4 = 9 ∧ r 4 = 18 ∧
       carry u (L - 5) = 0 ∧ carry v (L - 5) = 0 ∧
       columnSum g W 4 = 17 + carry r (L - 5) ∧
       (columnSum g W 4 = 17 ∨ columnSum g W 4 = 18))) ∧
    (((((((PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalFourthClassification (columnSum g W) (columnSum d Z) W) ∧
    (PriorFourthContract T L W Z p g d ∧
    ActualTerminalFourthMap g d W Z ∧
    TerminalSecondClassification (columnSum g W) (columnSum d Z) W) ∧
    CorrelatedFourthScalars (columnSum g W 3)
      (carry (columnSum g W) (W - 4)) (carry (columnSum g W) (W - 3))
      (columnSum d Z 1) (columnSum d Z 2)) ∧
    RefinedFourthScalars (columnSum g W 3) (carry (columnSum g W) (W - 3))
      (columnSum d Z 1) (columnSum d Z 2)) ∧
    TerminalAncestorFourthLink (columnSum p L 3) (columnSum g W 3)
      (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
    (((TerminalFourthNineContract T L W Z p g d ∧
    (∃ a K e J,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K)) ∧
    (∃ a K e J b H,
      Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5))) ∧
    (∃ a K e J b H,
      (Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1))) ∧
    (∃ a K e J b H,
      ((Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum d Z 2 = 1 →
       HighFourthPorts (u 3) (v 3) (r 3) (columnSum g W 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) ∧
       HighFourthFifthBounds u v r (columnSum g W 3))) ∧
    (let u := columnSum p L
     let v := nextColumns u L
     let r := nextColumns v L
     columnSum g W 3 = 16 →
       5 ≤ u 4 ∧
       HighSixteenFifthResult (u 4) (v 4) (r 4) (columnSum g W 4)
         (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)))) ∧
    (∃ a K e J b H,
      (((Canonical (orbit 196 (T - 7)) a K ∧
      Canonical (orbit 196 (T - 8)) e J ∧
      Canonical (orbit 196 (T - 9)) b H ∧
      AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L ∧
      AncestorFourthResult (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      3 ≤ T - 8 ∧ 6 ≤ H ∧ J = H + 1 ∧
      FiveSevenFourGrowingIncoming (columnSum b H) H ∧
      (∀ i, i < J → nextColumns (columnSum b H) H i = columnSum e J i) ∧
      (iterPairs (columnSum b H) H 3).1 = L ∧
      (∀ i, i < L → (iterPairs (columnSum b H) H 3).2 i = columnSum p L i) ∧
      (columnSum e J 3 = 11 → columnSum e J 4 = 18 → 8 ≤ columnSum e J 5)) ∧
      columnSum e J 3 ≤ 12 ∧
      AncestorFourthFourBranches (columnSum e J) (columnSum a K) (columnSum p L) J K ∧
      (columnSum e J 3 = 12 →
        columnSum b H 2 = 2 ∧ columnSum b H 3 = 9 ∧
        carry (columnSum b H) 3 = 0 ∧ carry (columnSum b H) 4 = 0 ∧
        carry (columnSum b H) (H - 2) = 0 ∧
        carry (columnSum b H) (H - 3) = 1 ∧
        carry (columnSum b H) (H - 4) = 1)) ∧
      TerminalHighAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J H (columnSum g W 3)
        (carry (columnSum g W) (W - 3)) (columnSum d Z 1) (columnSum d Z 2)) ∧
      TwelveFifthAncestorLink (columnSum e J) (columnSum a K)
        (columnSum p L) (columnSum b H) J K (columnSum g W 3)) := by
  have hFifteen := actual196000_terminal100_fifteen_fifth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  have hSixteen := actual196000_terminal100_high_sixteen_fifth
    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3
  let u := columnSum p L
  have hOld := hSixteen.1
  have hBase := hOld.1
  have hRefined := hBase.1.1
  obtain ⟨a, K, e, J, b, H, hWitness, hLink⟩ := hBase.2.2
  refine ⟨hFifteen, hSixteen, a, K, e, J, b, H, ⟨hWitness, hLink⟩, ?_⟩
  intro hCase
  have hDOne : columnSum d Z 2 = 1 := high_case_second_one
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hRefined.2 hCase
  have hTwelve : columnSum e J 3 = 12 := high_case_twelve
    (columnSum e J) (columnSum a K) u (columnSum b H) J H
    (columnSum g W 3) (carry (columnSum g W) (W - 3))
    (columnSum d Z 1) (columnSum d Z 2) hLink hDOne hCase
  have hOriginal := hWitness.1
  obtain ⟨ha, he, hb, hHistory, hAncestor, _, hH6, _, hGrowingB, hMapB, _, _, _⟩ :=
    hOriginal
  have hs : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  have hq : Admissible K (columnSum a K) := canonical_admissible _ _ _ ha
  have hBadm : Admissible H (columnSum b H) := canonical_admissible _ _ _ hb
  have hRange : u 4 = 5 ∨ u 4 = 6 ∨ u 4 = 9 := by
    rcases hCase with hG15 | hG16
    · have hU9 : u 4 = 9 := (hFifteen.2 hG15).2.1
      exact Or.inr (Or.inr hU9)
    · exact (hSixteen.2 hG16).2.1
  have hFifth := physical_twelve_fifth_six_profiles
    (columnSum e J) (columnSum a K) u J K L
    hs hq hHistory hAncestor hTwelve hRange
  have hProfiles : TwelveFifthProfiles (columnSum e J 4) (columnSum a K 4) (u 4)
      (carry (columnSum e J) (J - 5)) (carry (columnSum a K) (K - 4)) :=
    hFifth.2.2.2.1
  have hSmall : columnSum e J 4 ≤ 6 := hFifth.2.2.2.2
  have hBoundary := hWitness.2.2.2 hTwelve
  obtain ⟨_, hB3, _, hLowB4, _, _, hBackB4⟩ := hBoundary
  have hH5 : 5 ≤ H := Nat.le_trans (by decide : 5 ≤ 6) hH6
  have h4J : 4 < J := Nat.lt_of_lt_of_le (by decide : 4 < 7) hAncestor.1
  have hMapB4 := hMapB 4 h4J
  have hOutSmall : nextColumns (columnSum b H) H 4 ≤ 6 := by
    simpa only [hMapB4] using hSmall
  have hMatchRaw := growing_nine_fifth_reconstruct
    (columnSum b H) H hBadm hH5 hGrowingB.1 hB3 hLowB4 hBackB4 hOutSmall
  have hMatch : columnSum b H 4 = columnSum e J 4 + 10 := by
    simpa only [hMapB4] using hMatchRaw
  have hBValues := profiles_incoming_values
    (columnSum e J 4) (columnSum a K 4) (u 4)
    (carry (columnSum e J) (J - 5)) (carry (columnSum a K) (K - 4))
    (columnSum b H 4) hProfiles hMatch
  refine ⟨hProfiles, hMatch, hSmall, hBValues, ?_⟩
  intro hG15
  have hU9 : u 4 = 9 := (hFifteen.2 hG15).2.1
  exact profiles_incoming_nine
    (columnSum e J 4) (columnSum a K 4) (u 4)
    (carry (columnSum e J) (J - 5)) (carry (columnSum a K) (K - 4))
    (columnSum b H 4) hProfiles hMatch hU9

#print axioms actual196000_terminal100_twelve_fifth_ancestors
end P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthAncestors
