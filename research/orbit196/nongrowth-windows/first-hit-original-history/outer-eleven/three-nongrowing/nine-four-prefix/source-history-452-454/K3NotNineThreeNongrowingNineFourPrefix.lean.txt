import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual
import P196.Direct196Nongrowth.GrowingMatchedOffset

/-!
SOURCE_ONLY_UNCOMPILED. Original8 and its complete earlier-history result
are retained. Only the G0=11/three-NG/G1=9/U1=4 first Support family is refined.
The other two G1=9 families remain explicit through the unchanged old result.
The admitted-offset source is reused at c=3; no generic phase theorem is reproved.
No finite-ray or global196 exclusion is asserted by this initial prefix result.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingNineFourPrefix
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_window (digit c value : Nat)
    (hd : digit ≤ 9) (he : digit + 10*c = value) :
    10*c ≤ value ∧ value ≤ 9+10*c := by
  omega

private theorem low_window (q : Nat → Nat) (i : Nat) :
    10*carry q (i+1) ≤ q i+carry q i ∧
      q i+carry q i ≤ 9+10*carry q (i+1) := by
  exact scalar_window (output q i) (carry q (i+1))
    (q i+carry q i) (output_bounded q i) (column_equation q i)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem scalar_outer_one (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem scalar_offset_three_upper (u a c b n : Nat)
    (hn : n≤1) (hHigh : a+b≤9+10*c)
    (he : u+10*(c+b)=a+(3+9*b)+b+n) : u≤13 := by
  omega

private theorem scalar_support_four (b c h k j : Nat)
    (hs : Support 4 b c 9 h k j) :
    b=9 ∧ c=9 ∧ h=1 ∧ k=1 ∧ j=1 := by
  unfold Support at hs
  omega

private theorem scalar_nine_step (x y h k : Nat)
    (hx : x≤13) (hh : h≤1) (hk : k≤1)
    (hIn : 1=(x+h)/10)
    (hMap : y=x%10+(x+h)%10)
    (hNext : 1=(y+k)/10) :
    x=9 ∧ y=9 ∧ h=1 ∧ k=1 := by
  omega

private theorem incoming_one_four_third_upper
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 3≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=4) :
    nextColumns a N 2≤13 := by
  have hFinal := carry_bounded a N ha.2.2.1 N (Nat.le_refl N)
  have hGrow : carry a N=1 := by
    by_cases hZero : carry a N=0
    · have hBack0 : backCarry a N 0=0 := by
        simpa only [backCarry, Nat.sub_zero] using hZero
      have hBackEq := back_column_equation a N 0 ha.2.2.2.1 ha.1
      have hBackBound : backOutput a N 0≤9 :=
        output_bounded a (N-1-0)
      rw [hBack0] at hBackEq
      have hA0Bound : a 0≤9 := by omega
      have hLowEq := column_equation a 0
      change output a 0+10*carry a 1=a 0 at hLowEq
      have hCarry1 : carry a 1=0 := by omega
      have hCarry0 : carry a 0=0 := rfl
      have hNoGrow := next_column_no_overflow a N 0 ha.1 ha.2.2.2.1 hZero
      simp only [Nat.zero_add, Nat.sub_zero, hCarry0, hCarry1, hZero,
        h0, Nat.mul_zero, Nat.add_zero] at hNoGrow
      have hPos : 0<a 0 := ha.2.1
      omega
    · omega
  have hOuter := next_column_overflow_outer a N ha.1 hGrow
  rw [h0] at hOuter
  have hLowOneBound := carry_bounded a N ha.2.2.1 1 (by omega)
  obtain ⟨hA0,hLow1⟩ := scalar_outer_one (a 0) (carry a 1)
    ha.2.1 hLowOneBound hOuter
  have hBack0 : backCarry a N 0=1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have hMatched :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      a N 1 1 3 1 ha ⟨by decide, by omega⟩ hGrow
      (by simpa only [Nat.sub_self] using hA0)
      hLow1 (by simpa only [Nat.sub_self] using hBack0) h1
      ⟨by decide, by decide⟩
  have hA1 : a 1=3+9*backCarry a N 1 := hMatched.1
  have hLow2 : carry a 2=backCarry a N 1 := hMatched.2
  have hTwo := growing_balance a N 2 ha (by decide) (by omega) hGrow
  change nextColumns a N 2+10*(carry a 3+backCarry a N 1)=
    a 2+a 1+carry a 2+backCarry a N 2 at hTwo
  rw [hA1,hLow2] at hTwo
  have hHighTwo := (low_window a 2).2
  rw [hLow2] at hHighTwo
  have hBackTwoBound := backCarry_bounded a N 2 ha.2.2.1
  exact scalar_offset_three_upper (nextColumns a N 2) (a 2)
    (carry a 3) (backCarry a N 1) (backCarry a N 2)
    hBackTwoBound hHighTwo hTwo

private theorem scalar_three_nines (x y v w hn kn jn : Nat)
    (hd : ThirdData 4 9 9 1 1 1 x y v w hn kn jn)
    (hx13 : x≤13) :
    x=9 ∧ y=9 ∧ v=9 ∧ w=9 ∧ hn=1 ∧ kn=1 ∧ jn=1 := by
  rcases hd with ⟨_hx,_hy,_hv,hhn,hkn,hjn,hIn,hYMap,hMid,hVMap,hLast,hWMap⟩
  have hYMap0 : y=x%10+(x+hn)%10 := by simpa using hYMap
  obtain ⟨hX,hY,hHN,hKN⟩ :=
    scalar_nine_step x y hn kn hx13 hhn hkn hIn hYMap0 hMid
  have hY13 : y≤13 := by rw [hY]; decide
  have hVMap0 : v=y%10+(y+kn)%10 := by simpa using hVMap
  obtain ⟨_hY,hV,_hKN,hJN⟩ :=
    scalar_nine_step y v kn jn hY13 hkn hjn hMid hVMap0 hLast
  have hW : w=9 := by simpa [hV,hJN] using hWMap
  exact ⟨hX,hY,hV,hW,hHN,hKN,hJN⟩

theorem global_not_nine_three_nongrowing_nine_four_prefix
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=9 →
      columnSum p L 1=4 →
      columnSum p L 2=9 ∧ T (columnSum p L) L 2=9 ∧
      R (columnSum p L) L 2=9 ∧ columnSum g W 2=9 ∧
      carry (columnSum p L) (L-3)=1 ∧
      carry (T (columnSum p L) L) (L-3)=1 ∧
      carry (R (columnSum p L) L) (L-3)=1 := by
  have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3
  refine ⟨hOld,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hGNine hUFour
  let u := columnSum p L
  change u 1=4 at hUFour
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,_hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
  have hWL : W=L := by omega
  have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
    intro i hi
    have hm := hMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  have hQEleven : Q u L 0=11 := (hQMap 0 (by omega)).trans hEleven
  have hQNine : Q u L 1=9 := (hQMap 1 (by omega)).trans hGNine
  have hU0 : u 0=1 :=
    (outer_chain u L hu (by omega) hcU hcT hcR hQEleven).1
  obtain ⟨a,N,ha,hLower,_⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-7)
  have ht : 110≤t := hCommon.1
  have hN : 3≤N := by omega
  let A := columnSum a N
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  have hpStep : Canonical (step (orbit 196 (t-7))) p L := by
    change Canonical (orbit 196 (t-7+1)) p L
    rw [show t-7+1=t-6 by omega]
    exact hp
  obtain ⟨b,hb,hRep⟩ := representation_next
    (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)
  obtain ⟨hNL,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep
  have hActualMap : ∀ i, i<L → nextColumns A N i=u i := by
    intro i hi
    exact (hRep i (by omega)).symm.trans (hSame i (by omega))
  have hUpper := incoming_one_four_third_upper A N hA hN
    ((hActualMap 0 (by omega)).trans hU0)
    ((hActualMap 1 (by omega)).trans hUFour)
  rw [hActualMap 2 (by omega)] at hUpper
  have hAllowed : Allowed (Q u L 1) := by rw [hQNine]; decide
  have hSD : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) := by
    rcases second_column_data u L hu (by omega) hcU hcT hcR hQEleven with
      ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
    exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩
  have hSupport := (scalar_support_iff _ _ _ _ _ _ _).mp hSD
  rw [hUFour,hQNine] at hSupport
  obtain ⟨hT1,hR1,hBU,hBT,hBR⟩ :=
    scalar_support_four (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport
  have hThird : ThirdData (u 1) (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2))
      (u 2) (T u L 2) (R u L 2) (Q u L 2)
      (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) :=
    third_column_data u L hu (by omega) hcU hcT hcR hQEleven
  rw [hUFour,hT1,hR1,hBU,hBT,hBR] at hThird
  obtain ⟨hU2,hT2,hR2,hQ2,hHU3,hHT3,hHR3⟩ :=
    scalar_three_nines (u 2) (T u L 2) (R u L 2) (Q u L 2)
      (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3))
      hThird hUpper
  exact ⟨hU2,hT2,hR2,(hQMap 2 (by omega)).symm.trans hQ2,hHU3,hHT3,hHR3⟩

#print axioms global_not_nine_three_nongrowing_nine_four_prefix
end Direct196Nongrowth.K3NotNineThreeNongrowingNineFourPrefix
