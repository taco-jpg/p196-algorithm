import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.one_zero_large_source_fixed_nine; full explicit outer arguments: 12
example (S P : Nat → Nat) (K i : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ a, a < K → nextColumns S K a = P a)
    (hi : i < K) (hSlow : carry S i = 1)
    (hSback : backCarry S K i = 0)
    (hPback : backCarry P K i = 0)
    (hLower : 8 ≤ S i) :
    S i = 9 ∧ P i = 9 ∧ carry S (i + 1) = 1 ∧
      backCarry S K (i + 1) = 0 ∧
      backCarry P K (i + 1) = 0 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.one_zero_large_source_fixed_nine S P K i hS hSng hSP hi hSlow hSback hPback hLower

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.three_four_ten_nine_room; full explicit outer arguments: 9
example (S : Nat → Nat) (K : Nat) (hS : Admissible K S)
    (hK5 : 5 ≤ K) (h1 : S 1 = 4) (h2 : S 2 = 10)
    (h3 : S 3 = 9) (hLow4 : carry S 4 = 1)
    (hBack4 : backCarry S K 4 = 0) :
    9 ≤ K := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.three_four_ten_nine_room S K hS hK5 h1 h2 h3 hLow4 hBack4

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.two_step_three_four_ten_fixed_nine; full explicit outer arguments: 21
example (q r S P : Nat → Nat) (N H K : Nat)
    (hq : Admissible N q)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hK : nextWidth r H = K)
    (hRS : ∀ i, i < K → nextColumns r H i = S i)
    (hK5 : 5 ≤ K)
    (h0 : S 0 = 3) (h1 : S 1 = 4) (h2 : S 2 = 10)
    (hSng : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hSlow : carry S 3 = 1) (hSback : backCarry S K 3 = 0)
    (hPback : backCarry P K 3 = 0) :
    carry r H = 1 ∧ 9 ≤ K ∧
      S 3 = 9 ∧ P 3 = 9 ∧ carry S 4 = 1 ∧
      backCarry S K 4 = 0 ∧ backCarry P K 4 = 0 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.two_step_three_four_ten_fixed_nine q r S P N H K hq hH hQR hK hRS hK5 h0 h1 h2 hSng hSP hSlow hSback hPback

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.one_zero_large_source_fixed_nine
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.three_four_ten_nine_room
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore.two_step_three_four_ten_fixed_nine
