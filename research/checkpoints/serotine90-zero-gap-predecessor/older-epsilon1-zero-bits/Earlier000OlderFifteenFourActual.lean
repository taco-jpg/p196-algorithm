import Lean
import P196.Actual196FourteenSourceEighteenOneGrowing

/-! SOURCE_ONLY_UNCOMPILED.
The epsilon1 G family has a SAME actual nongrowing predecessor.
Existing seven-high bounds select its first two bits without a new inverse proof. -/
namespace P196.Direct196Nongrowth.Earlier000OlderFifteenFourActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenOneGrowing
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons prefix_three prefix_four)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "acceptedFifteenNongrowingRelation" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Actual196FourteenSourceEighteenOneGrowing
    `Actual196FourteenSourceEighteenOneGrowing.actual_fifteen_nongrowing_relation))

theorem actual_fifteen_four_family_zero_bits
    (t L a b x : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (haBit : a < 2) (hbBit : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,3+9*a,4+9*b,x]) :
    a = 0 ∧ b = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3+9*a,4+9*b,x] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 3 = [7,11,11] := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,hzero,hno⟩ :=
    acceptedFifteenNongrowingRelation
      t L (3+9*a) (4+9*b) x d hL hd hp
  have hnoKeep := hno
  obtain ⟨A,u,s1,hs0,hA,hu,hy0,hv0,tail0⟩ := nongrowing_uncons hno
  have hAdata := nongrowing_inverse_unique 15 A 0 0 u
    (by decide) (by decide) (by decide) hA (by decide) hu hy0 hv0
  have hA7 : A = 7 := by simpa using hAdata.1
  have hu1 : u = 1 := by simpa using hAdata.2.1
  have lowA : SevenColumn.carry A 0 = 0 := by rw [hA7]; decide
  rw [lowA,hu1] at tail0
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hBdata := nongrowing_inverse_unique (3+9*a) B 0 1 v
    (by omega) (by omega) (by omega) hB (by decide) hv hy1 hv1
  rw [hBdata.2.2] at tail1
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  have hCdata := nongrowing_inverse_unique (4+9*b) C 1 v w
    (by omega) (by omega) (by omega) hC (by decide) hw hy2 hv2
  have hBform := hBdata.1
  have hvform := hBdata.2.1
  have hCform := hCdata.1
  have shape : wordPrefix (columnSum e K) 4 = A :: B :: C :: s3 := by
    rw [hs0,hs1,hs2]
  have e0 : columnSum e K 0 = 7 := by
    have h := congrArg (fun xs : List Nat => xs.getD 0 0) shape
    change columnSum e K 0 = A at h
    exact h.trans hA7
  have e1 : columnSum e K 1 = B := by
    have h := congrArg (fun xs : List Nat => xs.getD 1 0) shape
    change columnSum e K 1 = B at h
    exact h
  have e2 : columnSum e K 2 = C := by
    have h := congrArg (fun xs : List Nat => xs.getD 2 0) shape
    change columnSum e K 2 = C at h
    exact h
  have ha0 : a = 0 := by
    by_cases h : a = 0
    · exact h
    · have ha1 : a = 1 := by omega
      have hB16 : B = 16 := by omega
      have hCsmall : C ≤ 6 := by omega
      have hprefix : wordPrefix (columnSum e K) 4 =
          [7,16,C,columnSum e K 3] := by
        rw [prefix_four,e0,e1,e2,hB16]
      have hbound := (actual_seven_high_third_bounds
        (t-1) K 16 C (columnSum e K 3) e (by omega) he
        hprefix (Or.inr rfl)).2 rfl
      omega
  have hB11 : B = 11 := by omega
  have hb0 : b = 0 := by
    by_cases h : b = 0
    · exact h
    · have hb1 : b = 1 := by omega
      have hC16 : C = 16 := by omega
      have hprefix : wordPrefix (columnSum e K) 4 =
          [7,11,16,columnSum e K 3] := by
        rw [prefix_four,e0,e1,e2,hB11,hC16]
      have hbound := (actual_seven_high_third_bounds
        (t-1) K 11 16 (columnSum e K 3) e (by omega) he
        hprefix (Or.inl rfl)).1 rfl
      omega
  have hC11 : C = 11 := by omega
  have hprefix : wordPrefix (columnSum e K) 3 = [7,11,11] := by
    rw [prefix_three,e0,e1,e2,hB11,hC11]
  exact ⟨ha0,hb0,e,K,he,hKL,hwidth,hcols,hzero,hnoKeep,hprefix⟩

#print axioms actual_fifteen_four_family_zero_bits
end P196.Direct196Nongrowth.Earlier000OlderFifteenFourActual
