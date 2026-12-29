import P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : AncestorFourthResult s q u J K)
    (hTwelve : s 3 = 12)
    (hRange : u 4 = 5 ∨ u 4 = 6 ∨ u 4 = 9) :
    AncestorHistory s q u J K L ∧
    AncestorFourthResult s q u J K ∧
    (u 4 = 5 ∨ u 4 = 6 ∨ u 4 = 9) ∧
    (((u 4) = 5 ∧ (q 4) = 1 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 5 ∧ (q 4) = 10 ∧ (s 4) = 4 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 6 ∧ (q 4) = 2 ∧ (s 4) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 6 ∧ (q 4) = 11 ∧ (s 4) = 5 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 1) ∨
    ((u 4) = 9 ∧ (q 4) = 5 ∧ (s 4) = 2 ∧ (carry s (J - 5)) = 0 ∧ (carry q (K - 4)) = 0) ∨
    ((u 4) = 9 ∧ (q 4) = 14 ∧ (s 4) = 6 ∧ (carry s (J - 5)) = 1 ∧ (carry q (K - 4)) = 1)) ∧ s 4 ≤ 6 := by
  exact physical_twelve_fifth_six_profiles s q u J K L hs hq hHistory hAncestor hTwelve hRange

example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b)
    (hH : 5 ≤ H) (hGrow : carry b H = 1)
    (hThird : b 3 = 9) (hLow : carry b 4 = 0)
    (hBack : carry b (H - 4) = 1)
    (hSmall : nextColumns b H 4 ≤ 6) :
    b 4 = nextColumns b H 4 + 10 := by
  exact growing_nine_fifth_reconstruct b H hb hH hGrow hThird hLow hBack hSmall

#print axioms physical_twelve_fifth_six_profiles
#print axioms growing_nine_fifth_reconstruct
