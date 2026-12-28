import NormalOneFourteenNextAncestor
namespace P196.Research.NormalOneFourteenWrapFilter
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.UniformOneBoundary P196.Research.NormalOneFourteenExit
open P196.Research.NormalOneFourteenCompletePorts P196.Research.FrameHighExitNext
open P196.Research.NormalOneFourteenFiltered
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalOneFourteenNextAncestor

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

def FourteenWrapRows (k q u t r z a b c : Nat) : Prop :=
  ((k = 7 ∧ ((q = 14 ∧ u = 5 ∧ t = 11 ∧ r = 2 ∧ z = 6 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
      (q = 14 ∧ u = 6 ∧ t = 13 ∧ r = 7 ∧ z = 15 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (q = 15 ∧ u = 7 ∧ t = 15 ∧ r = 11 ∧ z = 3 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (q = 15 ∧ u = 7 ∧ t = 15 ∧ r = 11 ∧ z = 4 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (q = 15 ∧ u = 8 ∧ t = 17 ∧ r = 15 ∧ z = 12 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (q = 15 ∧ u = 8 ∧ t = 18 ∧ r = 16 ∧ z = 13 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (q = 15 ∧ u = 8 ∧ t = 18 ∧ r = 16 ∧ z = 14 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (q = 15 ∧ u = 8 ∧ t = 18 ∧ r = 17 ∧ z = 15 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
      (q = 16 ∧ u = 9 ∧ t = 0 ∧ r = 0 ∧ z = 2 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (q = 16 ∧ u = 11 ∧ t = 4 ∧ r = 9 ∧ z = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0))) ∨
    (k = 9 ∧ ((q = 14 ∧ u = 5 ∧ t = 11 ∧ r = 2 ∧ z = 5 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      (q = 14 ∧ u = 6 ∧ t = 13 ∧ r = 6 ∧ z = 14 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
      (q = 14 ∧ u = 9 ∧ t = 9 ∧ r = 9 ∧ z = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (q = 15 ∧ u = 7 ∧ t = 15 ∧ r = 11 ∧ z = 3 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (q = 15 ∧ u = 8 ∧ t = 17 ∧ r = 15 ∧ z = 12 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (q = 15 ∧ u = 9 ∧ t = 9 ∧ r = 9 ∧ z = 0 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
      (q = 16 ∧ u = 10 ∧ t = 2 ∧ r = 4 ∧ z = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (q = 16 ∧ u = 11 ∧ t = 4 ∧ r = 8 ∧ z = 18 ∧ a = 1 ∧ b = 0 ∧ c = 1))))

private theorem wrap_scalar (k q u t r z a b c n v w x y d : Nat)
    (hK : k = 7 ∨ k = 9) (hx : x ≤ 1) (hy : y ≤ 1) (hd : d ≤ 1)
    (hRows : FourteenFilteredRows q u t r z a b c)
    (hAffine : n + k = 2 * u)
    (hu : (n + x) / 10 = a) (ht : (v + y) / 10 = b) (hr : (w + d) / 10 = c)
    (hv : v = (n + (u + 1) / 10) % 10 + (n + x) % 10)
    (hw : w = (v + t / 10) % 10 + (v + y) % 10) : FourteenWrapRows k q u t r z a b c := by
  have xx : x = 0 ∨ x = 1 := by clear hK hy hd hRows hAffine hu ht hr hv hw; omega
  have yy : y = 0 ∨ y = 1 := by clear hK hx hd hRows hAffine hu ht hr hv hw xx; omega
  have dd : d = 0 ∨ d = 1 := by clear hK hx hy hRows hAffine hu ht hr hv hw xx yy; omega
  have ne : n = 2 * u - k := by omega
  subst n
  unfold FourteenFilteredRows at hRows
  rcases hRows with ⟨rfl,hRows⟩ | ⟨rfl,hRows⟩ | ⟨rfl,hRows⟩
  · rcases hRows with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
      rcases hK with rfl | rfl <;> rcases xx with rfl | rfl <;>
      rcases yy with rfl | rfl <;> rcases dd with rfl | rfl <;>
      subst v w <;> simp [FourteenWrapRows] at hAffine hu ht hr ⊢
  · rcases hRows with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
      rcases hK with rfl | rfl <;> rcases xx with rfl | rfl <;>
      rcases yy with rfl | rfl <;> rcases dd with rfl | rfl <;>
      subst v w <;> simp [FourteenWrapRows] at hAffine hu ht hr ⊢
  · rcases hRows with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
      rcases hK with rfl | rfl <;> rcases xx with rfl | rfl <;>
      rcases yy with rfl | rfl <;> rcases dd with rfl | rfl <;>
      subst v w <;> simp [FourteenWrapRows] at hAffine hu ht hr ⊢


theorem same_fourteen_wrap_next_rows
    (U : Nat → Nat) (L i k : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hi : i + 2 < L) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hUl : carry U (i + 1) = 1) (hTl : carry (T U L) (i + 1) = 0)
    (hRows : FourteenFilteredRows (Q U L i) (U (i + 1)) (T U L (i + 1))
      (R U L (i + 1)) (Q U L (i + 1)) (carry U (L - (i + 2)))
      (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))))
    (hK : k = 7 ∨ k = 9) (hAffine : U (i + 2) + k = 2 * U (i + 1)) :
    FourteenWrapRows k (Q U L i) (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
      (Q U L (i + 1)) (carry U (L - (i + 2)))
      (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
  have lowU : carry U (i + 2) = (U (i + 1) + 1) / 10 := by
    have e := row_low U (i + 1)
    rw [hUl] at e
    simpa only [Nat.add_assoc] using e
  have lowT : carry (T U L) (i + 2) = T U L (i + 1) / 10 := by
    have e := row_low (T U L) (i + 1)
    rw [hTl,Nat.add_zero] at e
    simpa only [Nat.add_assoc] using e
  have eu : (U (i + 2) + carry U (L - (i + 3))) / 10 = carry U (L - (i + 2)) := by
    simpa only [Nat.add_assoc] using (row_high U L (i + 2) hU hi).symm
  have et : (T U L (i + 2) + carry (T U L) (L - (i + 3))) / 10 = carry (T U L) (L - (i + 2)) := by
    simpa only [Nat.add_assoc] using (row_high (T U L) L (i + 2) hT hi).symm
  have er : (R U L (i + 2) + carry (R U L) (L - (i + 3))) / 10 = carry (R U L) (L - (i + 2)) := by
    simpa only [Nat.add_assoc] using (row_high (R U L) L (i + 2) hR hi).symm
  have emitT : T U L (i + 2) = (U (i + 2) + (U (i + 1) + 1) / 10) % 10 + (U (i + 2) + carry U (L - (i + 3))) % 10 := by
    simpa only [T,lowU,Nat.add_assoc] using row_ng U L (i + 2) hU hi hcU
  have emitR : R U L (i + 2) = (T U L (i + 2) + T U L (i + 1) / 10) % 10 + (T U L (i + 2) + carry (T U L) (L - (i + 3))) % 10 := by
    simpa only [R,lowT,Nat.add_assoc] using row_ng (T U L) L (i + 2) hT hi hcT
  exact wrap_scalar k (Q U L i) (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (U (i + 2)) (T U L (i + 2)) (R U L (i + 2))
    (carry U (L - (i + 3))) (carry (T U L) (L - (i + 3))) (carry (R U L) (L - (i + 3)))
    hK (row_bit U L (L - (i + 3)) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - (i + 3)) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - (i + 3)) hR (Nat.sub_le _ _))
    hRows hAffine eu et er emitT emitR

theorem same_u26_nine_one_fourteen_wrap_filters
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hFourteen : U 29 = 14) :
    (((((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
    carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    FourteenNextValues (Q U L 29) (U 30) ∧
    ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧
      carry P (W - 30) = 0 ∧ Matched A V 30 (P 30)) ∨
     (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧
      carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧
      carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ FourteenAncestorRows (Q U L 29) (P 30)) ∧
    ¬ HighExitBad (Q U L 29) (Q U L 30)) ∧
    FourteenFilteredRows (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31)) ∧
    (P 30 = 10 → 33 ≤ V ∧ 35 ≤ L)) ∧
    (P 30 ≤ 7 → P 30 ≤ P (30 + 1) + 1 ∧ P (30 + 1) ≤ P 30 + 10 ∧
    P 30 ≤ U (30 + 1) ∧ U (30 + 1) ≤ P 30 + 10 ∧
    ((P 30 ≤ P (30 + 1) ∧ P (30 + 1) ≤ P 30 + 9 ∧
      Matched A V (30 + 1) (P (30 + 1) - P 30) ∧ 30 + 2 < V ∧ 30 + 4 < L) ∨
     (0 < P 30 ∧ P (30 + 1) + 1 = P 30 ∧ U (30 + 1) + 1 = 2 * P 30 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 1 ∧ carry A (V - (30 + 1)) = 0 ∧
      carry A (V - (30 + 2)) = 0 ∧ carry A (30 + 2) = 1 ∧
      carry P (W - (30 + 1)) = 0) ∨
     (P (30 + 1) = P 30 + 10 ∧ U (30 + 1) = 2 * P 30 + 1 ∧
      A (30 + 1) = 9 ∧ carry A (V - 30) = 0 ∧ carry A (V - (30 + 1)) = 1 ∧
      carry A (V - (30 + 2)) = 1 ∧ carry A (30 + 2) = 0 ∧
      carry P (W - (30 + 1)) = 1 ∧ 30 + 4 ≤ V ∧ 30 + 6 ≤ L)))) ∧
    (P 30 ≤ 7 →
      (P 31 = P 30 + 10 → FourteenWrapRows 7 (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
      (P 31 + 1 = P 30 → FourteenWrapRows 9 (Q U L 29) (U 30) (T U L 30) (R U L 30) (Q U L 30) (carry U (L - 31)) (carry (T U L) (L - 31)) (carry (R U L) (L - 31)))) := by
  have previous := same_u26_nine_one_fourteen_next_ancestor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  intro pSmall
  obtain ⟨_pLo,_pHi,_uLo,_uHi,nextCases⟩ := previous.2 pSmall
  obtain ⟨⟨⟨older,_v32,l34,_ancestor⟩,_filter⟩,rows,_room⟩ := previous.1
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_match29,ul30,tl30,_rl30,_values,ports⟩ := older
  have u30 : U 30 = P 30 + 4 := by
    rcases ports with normal | upper
    · exact normal.2.2.2.1
    · omega
  constructor
  · intro pUpper
    have affine : U 31 + 7 = 2 * U 30 := by
      rcases nextCases with normal | lower | upper
      · have pHi : P 31 ≤ P 30 + 9 := normal.2.1
        omega
      · have pNext : P 31 + 1 = P 30 := lower.2.1
        omega
      · have uNext : U 31 = 2 * P 30 + 1 := upper.2.1
        omega
    exact same_fourteen_wrap_next_rows U L 29 7 hU hT hR (by omega) hcU hcT
      ul30 tl30 rows (Or.inl rfl) affine
  · intro pLower
    have affine : U 31 + 9 = 2 * U 30 := by
      rcases nextCases with normal | lower | upper
      · have pLo : P 30 ≤ P 31 := normal.1
        omega
      · have uNext : U 31 + 1 = 2 * P 30 := lower.2.2.1
        omega
      · have pNext : P 31 = P 30 + 10 := upper.1
        omega
    exact same_fourteen_wrap_next_rows U L 29 9 hU hT hR (by omega) hcU hcT
      ul30 tl30 rows (Or.inr rfl) affine

#print axioms same_fourteen_wrap_next_rows
#print axioms same_u26_nine_one_fourteen_wrap_filters
end P196.Research.NormalOneFourteenWrapFilter
