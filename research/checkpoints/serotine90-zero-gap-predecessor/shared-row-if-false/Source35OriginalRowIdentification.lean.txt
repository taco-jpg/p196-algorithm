import P196.Agent104P620Witness.ActualPrefix
import P196.Agent104P620Witness.PalindromeBridge

/-!
SOURCE_ONLY_UNCOMPILED.
This is a supplied-history identification. It does not call either history
producer or choose a new representation. Canonical identity is finite:
digits and columns agree within their exact width; physical carries agree
at all valid cuts. The previous duplicate corridor helper is not imported.
-/
namespace P196Research82.Source35OriginalRowIdentification

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

/-- Finite physical identity; values outside the canonical width are not equated. -/
def SamePhysicalRow (d e : Nat → Nat) (L W : Nat) : Prop :=
  L = W ∧
  (∀ j, j < L → d j = e j) ∧
  (∀ j, j < L → columnSum d L j = columnSum e W j) ∧
  (∀ j, j ≤ L → carry (columnSum d L) j = carry (columnSum e W) j) ∧
  (∀ j, carry (columnSum d L) (L-j) = carry (columnSum e W) (W-j)) ∧
  (∀ j, j < L → output (columnSum d L) j = output (columnSum e W) j) ∧
  (∀ j, extended (columnSum d L) L j = extended (columnSum e W) W j) ∧
  nextWidth (columnSum d L) L = nextWidth (columnSum e W) W ∧
  (∀ j, j < nextWidth (columnSum d L) L →
    nextColumns (columnSum d L) L j = nextColumns (columnSum e W) W j)

/-- Literal thirty-eight-field nongrowing branch of the supplied donor. -/
def DonorNongrowingRows
    (T L : Nat) (q z dy dx a : Nat → Nat) (u v w H : Nat) : Prop :=
    (Canonical ( orbit 196 ( T - 14 ) ) z L) ∧
    (carry ( columnSum z L ) L = 0) ∧
    (nextWidth ( columnSum z L ) L = L) ∧
    (wordPrefix ( columnSum z L ) 4 = [ 5 , 2 , 2 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum z L ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum z L ) ( L - i ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum z L ) i = q i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum z L ) L i = columnSum q L i ) )) ∧
    (Canonical ( orbit 196 ( T - 15 ) ) dy L) ∧
    (carry ( columnSum dy L ) L = 0) ∧
    (nextWidth ( columnSum dy L ) L = L) ∧
    (wordPrefix ( columnSum dy L ) 4 = [ 2 , 11 , 0 , 13 ]) ∧
    (wordPrefix ( carry ( columnSum dy L ) ) 5 = [ 0 , 0 , 1 , 0 , 1 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dy L ) ( L - i ) ) 5 = [ 0 , 1 , 0 , 1 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dy L ) i = z i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dy L ) L i = columnSum z L i ) )) ∧
    (Canonical ( orbit 196 ( T - 16 ) ) dx L) ∧
    (carry ( columnSum dx L ) L = 0) ∧
    (nextWidth ( columnSum dx L ) L = L) ∧
    (wordPrefix ( columnSum dx L ) 4 = [ 1 , 5 , 10 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum dx L ) ) 5 = [ 0 , 0 , 0 , 1 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dx L ) ( L - i ) ) 5 = [ 0 , 0 , 1 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dx L ) i = dy i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dx L ) L i = columnSum dy L i ) )) ∧
    (Canonical ( orbit 196 ( T - 17 ) ) a ( L - 1 )) ∧
    (carry ( columnSum a ( L - 1 ) ) ( L - 1 ) = 1) ∧
    (nextWidth ( columnSum a ( L - 1 ) ) ( L - 1 ) = L) ∧
    (wordPrefix ( columnSum a ( L - 1 ) ) 4 = [ 10 , 4 + 9 * u , 6 + 9 * v , 9 * w ]) ∧
    (wordPrefix ( carry ( columnSum a ( L - 1 ) ) ) 5 = [ 0 , 1 , u , v , w ]) ∧
    (wordPrefix ( fun i => carry ( columnSum a ( L - 1 ) ) ( ( L - 1 ) - i ) ) 5 = [ 1 , u , v , w , H ]) ∧
    (( ∀ i , ( i < L → extended ( columnSum a ( L - 1 ) ) ( L - 1 ) i = dx i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum a ( L - 1 ) ) ( L - 1 ) i = columnSum dx L i ) )) ∧
    (u ≤ 1) ∧
    (v ≤ 1) ∧
    (w ≤ 1) ∧
    (H ≤ 1) ∧
    (w ≤ v) ∧
    (( w = 1 → H = 1 ))

/-- Literal seventeen-field growing branch of the supplied donor. -/
def DonorGrowingRows
    (T L : Nat) (q z dy : Nat → Nat) (H : Nat) : Prop :=
    (Canonical ( orbit 196 ( T - 14 ) ) z ( L - 1 )) ∧
    (carry ( columnSum z ( L - 1 ) ) ( L - 1 ) = 1) ∧
    (nextWidth ( columnSum z ( L - 1 ) ) ( L - 1 ) = L) ∧
    (wordPrefix ( columnSum z ( L - 1 ) ) 4 = [ 9 , 14 , 9 , 2 ]) ∧
    (wordPrefix ( carry ( columnSum z ( L - 1 ) ) ) 5 = [ 0 , 0 , 1 , 1 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum z ( L - 1 ) ) ( ( L - 1 ) - i ) ) 5 = [ 1 , 1 , 0 , 0 , H ]) ∧
    (( ∀ i , ( i < L → extended ( columnSum z ( L - 1 ) ) ( L - 1 ) i = q i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum z ( L - 1 ) ) ( L - 1 ) i = columnSum q L i ) )) ∧
    (H ≤ 1) ∧
    (Canonical ( orbit 196 ( T - 15 ) ) dy ( L - 1 )) ∧
    (carry ( columnSum dy ( L - 1 ) ) ( L - 1 ) = 0) ∧
    (nextWidth ( columnSum dy ( L - 1 ) ) ( L - 1 ) = ( L - 1 )) ∧
    (wordPrefix ( columnSum dy ( L - 1 ) ) 4 = [ 4 , 17 , 9 , 0 ]) ∧
    (wordPrefix ( carry ( columnSum dy ( L - 1 ) ) ) 5 = [ 0 , 0 , 1 , 1 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dy ( L - 1 ) ) ( ( L - 1 ) - i ) ) 5 = [ 0 , 1 , 0 , 0 , 1 ]) ∧
    (( ∀ i , ( i < ( L - 1 ) → output ( columnSum dy ( L - 1 ) ) i = z i ) )) ∧
    (( ∀ i , ( i < ( L - 1 ) → nextColumns ( columnSum dy ( L - 1 ) ) ( L - 1 ) i = columnSum z ( L - 1 ) i ) ))

/-- The exact donor disjunction, with its original witnesses and full joins. -/
def DonorRows (T L : Nat) (q : Nat → Nat) : Prop :=
  (∃ z dy dx a : Nat → Nat, ∃ u v w H : Nat,
    DonorNongrowingRows T L q z dy dx a u v w H) ∨
  (∃ z dy : Nat → Nat, ∃ H : Nat, DonorGrowingRows T L q z dy H)

theorem canonical_same_physical_row
    (n : Nat) (d e : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical n e W) :
    SamePhysicalRow d e L W := by
  obtain ⟨hWidth, hDigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hd he
  subst W
  have hColumns : ∀ j, j < L → columnSum d L j = columnSum e L j := by
    intro j hj
    have hRef : L-1-j < L := by omega
    simp only [columnSum, reflected, hDigits j hj,
      hDigits (L-1-j) hRef]
  have hCarry := carry_congr_upto (columnSum d L) (columnSum e L) L hColumns
  have hOutput := output_congr_upto (columnSum d L) (columnSum e L) L hColumns
  have hExtended := extended_congr_upto (columnSum d L) (columnSum e L) L hColumns
  have hTerminal := hCarry L (Nat.le_refl L)
  have hNextWidth : nextWidth (columnSum d L) L =
      nextWidth (columnSum e L) L := by
    simp only [nextWidth, hTerminal]
  have hNextColumns : ∀ j, j < nextWidth (columnSum d L) L →
      nextColumns (columnSum d L) L j = nextColumns (columnSum e L) L j := by
    intro j hj
    by_cases hc : carry (columnSum d L) L = 0
    · have hec : carry (columnSum e L) L = 0 := hTerminal.symm.trans hc
      have hjL : j < L := by simpa only [nextWidth, if_pos hc] using hj
      have hRef : L-1-j < L := by omega
      simp only [nextColumns, hc, hec, if_pos, columnSum, reflected]
      rw [hOutput j hjL, hOutput (L-1-j) hRef]
    · have hec : carry (columnSum e L) L ≠ 0 := by
        intro heZero
        exact hc (hTerminal.trans heZero)
      simp only [nextColumns, hc, hec, if_neg, if_false, columnSum, reflected]
      rw [hExtended j, hExtended (L+1-1-j)]
  refine ⟨rfl, hDigits, hColumns, hCarry, ?_, hOutput,
    hExtended, hNextWidth, hNextColumns⟩
  intro j
  exact hCarry (L-j) (Nat.sub_le L j)


theorem same_source35_original_rows
    (T L W : Nat) (q r x y : Nat → Nat)
    (hT : 18 ≤ T) (hW : 4 ≤ W)
    (hOld : DonorRows T L q)
    (hr : Canonical (orbit 196 ((T-18)+1)) r W)
    (hx : Canonical (orbit 196 ((T-18)+2)) x (W+1))
    (hy : Canonical (orbit 196 ((T-18)+3)) y (W+1))
    (hXZero : columnSum x (W+1) 0 = 1)
    (hXNG : carry (columnSum x (W+1)) (W+1) = 0)
    (hRX : ∀ j, j < W+1 →
      nextColumns (columnSum r W) W j = columnSum x (W+1) j)
    (hXY : ∀ j, j < W+1 →
      nextColumns (columnSum x (W+1)) (W+1) j = columnSum y (W+1) j) :
    DonorRows T L q ∧
    ∃ z dy dx a : Nat → Nat, ∃ u v w H : Nat,
      DonorNongrowingRows T L q z dy dx a u v w H ∧
      L = W+1 ∧
      SamePhysicalRow a r (L-1) W ∧
      SamePhysicalRow dx x L (W+1) ∧
      SamePhysicalRow dy y L (W+1) ∧
      carry (columnSum r W) W = 1 ∧
      nextWidth (columnSum r W) W = W+1 ∧
      carry (columnSum y (W+1)) (W+1) = 0 ∧
      nextWidth (columnSum y (W+1)) (W+1) = W+1 ∧
      wordPrefix (columnSum x (W+1)) 4 = [1,5,10,6] ∧
      wordPrefix (columnSum y (W+1)) 4 = [2,11,0,13] ∧
      (∀ j, j < W+1 → extended (columnSum r W) W j = x j) ∧
      (∀ j, j < W+1 → output (columnSum x (W+1)) j = y j) ∧
      (∀ j, j < W+1 →
        nextColumns (columnSum r W) W j = columnSum x (W+1) j) ∧
      (∀ j, j < W+1 →
        nextColumns (columnSum x (W+1)) (W+1) j = columnSum y (W+1) j) := by
  have hTimeR : (T-18)+1 = T-17 := by omega
  have hTimeX : (T-18)+2 = T-16 := by omega
  have hTimeY : (T-18)+3 = T-15 := by omega
  have hrT : Canonical (orbit 196 (T-17)) r W := by
    simpa only [hTimeR] using hr
  have hxT : Canonical (orbit 196 (T-16)) x (W+1) := by
    simpa only [hTimeX] using hx
  have hyT : Canonical (orbit 196 (T-15)) y (W+1) := by
    simpa only [hTimeY] using hy
  have hxAdm := NormalizationBridge.canonical_admissible
    (orbit 196 ((T-18)+2)) x (W+1) hx
  have hLowZero : carry (columnSum x (W+1)) 0 = 0 := rfl
  have hLowOne : carry (columnSum x (W+1)) 1 = 0 := by
    change (columnSum x (W+1) 0 + carry (columnSum x (W+1)) 0) / 10 = 0
    rw [hXZero, hLowZero]
  have hYSmall : columnSum y (W+1) 0 ≤ 3 := by
    have hBackBound := carry_bounded (columnSum x (W+1)) (W+1)
      hxAdm.2.2.1 W (by omega)
    have hEquation := next_column_no_overflow (columnSum x (W+1)) (W+1) 0
      (by omega) hxAdm.2.2.2.1 hXNG
    have hYEquation : columnSum y (W+1) 0 =
        2 + carry (columnSum x (W+1)) W := by
      simpa only [hXY 0 (by omega), hXZero, hLowZero, hLowOne, hXNG,
        Nat.zero_add, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel,
        Nat.mul_zero, Nat.mul_one] using hEquation
    omega
  have hOldCopy := hOld
  rcases hOldCopy with hNG | hG
  · obtain ⟨z, dy, dx, a, u, v, w, H, hNG⟩ := hNG
    have hNGCopy := hNG
    obtain ⟨hz, hzNG, hzWidth, hzHead, hzLow, hzHigh, hzDigits, hzColumns, hdy, hdyNG, hdyWidth, hdyHead, hdyLow, hdyHigh, hdyDigits, hdyColumns, hdx, hdxNG, hdxWidth, hdxHead, hdxLow, hdxHigh, hdxDigits, hdxColumns, ha, haG, haWidth, haHead, haLow, haHigh, haDigits, haColumns, hu, hv, hw, hH, hwv, hwH⟩ := hNGCopy
    have hMatchA := canonical_same_physical_row
      (orbit 196 (T-17)) a r (L-1) W ha hrT
    have hMatchX := canonical_same_physical_row
      (orbit 196 (T-16)) dx x L (W+1) hdx hxT
    have hMatchY := canonical_same_physical_row
      (orbit 196 (T-15)) dy y L (W+1) hdy hyT
    have hLW : L = W+1 := hMatchX.1
    have hAW : L-1 = W := hMatchA.1
    have hAParts := hMatchA
    obtain ⟨_hAW, _hADigits, _hAColumns, hACarry, _hAReflected,
      _hAOutput, hAExtended, _hANextWidth, _hANextColumns⟩ := hAParts
    have hXParts := hMatchX
    obtain ⟨_hXW, hXDigits, hXColumns, _hXCarry, _hXReflected,
      hXOutput, _hXExtended, _hXNextWidth, _hXNextColumns⟩ := hXParts
    have hYParts := hMatchY
    obtain ⟨_hYW, hYDigits, hYColumns, hYCarry, _hYReflected,
      _hYOutput, _hYExtended, _hYNextWidth, _hYNextColumns⟩ := hYParts
    have hRG : carry (columnSum r W) W = 1 := by
      have h := (hACarry (L-1) (Nat.le_refl (L-1))).symm.trans haG
      simpa only [hAW] using h
    have hRWidth : nextWidth (columnSum r W) W = W+1 := by
      simp only [nextWidth, hRG, Nat.one_ne_zero, if_false]
    have hYNG : carry (columnSum y (W+1)) (W+1) = 0 := by
      have h := (hYCarry L (Nat.le_refl L)).symm.trans hdyNG
      simpa only [hLW] using h
    have hYWidth : nextWidth (columnSum y (W+1)) (W+1) = W+1 := by
      simp only [nextWidth, hYNG, if_true]
    have hXHead : wordPrefix (columnSum x (W+1)) 4 = [1,5,10,6] := by
      change [columnSum x (W+1) 0, columnSum x (W+1) 1,
        columnSum x (W+1) 2, columnSum x (W+1) 3] = [1,5,10,6]
      change [columnSum dx L 0, columnSum dx L 1,
        columnSum dx L 2, columnSum dx L 3] = [1,5,10,6] at hdxHead
      rw [← hXColumns 0 (by omega), ← hXColumns 1 (by omega),
        ← hXColumns 2 (by omega), ← hXColumns 3 (by omega)]
      exact hdxHead
    have hYHead : wordPrefix (columnSum y (W+1)) 4 = [2,11,0,13] := by
      change [columnSum y (W+1) 0, columnSum y (W+1) 1,
        columnSum y (W+1) 2, columnSum y (W+1) 3] = [2,11,0,13]
      change [columnSum dy L 0, columnSum dy L 1,
        columnSum dy L 2, columnSum dy L 3] = [2,11,0,13] at hdyHead
      rw [← hYColumns 0 (by omega), ← hYColumns 1 (by omega),
        ← hYColumns 2 (by omega), ← hYColumns 3 (by omega)]
      exact hdyHead
    have hRXDigits : ∀ j, j < W+1 → extended (columnSum r W) W j = x j := by
      intro j hj
      calc
        extended (columnSum r W) W j =
            extended (columnSum a (L-1)) (L-1) j := (hAExtended j).symm
        _ = dx j := haDigits j (by omega)
        _ = x j := hXDigits j (by omega)
    have hXYDigits : ∀ j, j < W+1 → output (columnSum x (W+1)) j = y j := by
      intro j hj
      calc
        output (columnSum x (W+1)) j =
            output (columnSum dx L) j := (hXOutput j (by omega)).symm
        _ = dy j := hdxDigits j (by omega)
        _ = y j := hYDigits j (by omega)
    exact ⟨hOld, z, dy, dx, a, u, v, w, H, hNG, hLW,
      hMatchA, hMatchX, hMatchY, hRG, hRWidth, hYNG, hYWidth,
      hXHead, hYHead, hRXDigits, hXYDigits, hRX, hXY⟩
  · obtain ⟨gz, gy, H, hG⟩ := hG
    obtain ⟨hgz, hgzG, hgzWidth, hgzHead, hgzLow, hgzHigh, hgzDigits, hgzColumns, hgH, hgy, hgyNG, hgyWidth, hgyHead, hgyLow, hgyHigh, hgyDigits, hgyColumns⟩ := hG
    have hMatchY := canonical_same_physical_row
      (orbit 196 (T-15)) gy y (L-1) (W+1) hgy hyT
    have hYColumns := hMatchY.2.2.1
    have hGYZero : columnSum gy (L-1) 0 = 4 := by
      change [columnSum gy (L-1) 0, columnSum gy (L-1) 1,
        columnSum gy (L-1) 2, columnSum gy (L-1) 3] = [4,17,9,0] at hgyHead
      exact (List.cons.inj hgyHead).1
    have hPositive : 0 < L-1 := hgy.1
    have hYZero := hYColumns 0 hPositive
    omega

#print axioms canonical_same_physical_row
#print axioms same_source35_original_rows

end P196Research82.Source35OriginalRowIdentification
