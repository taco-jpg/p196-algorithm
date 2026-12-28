import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroSecondCoefficients
import P196.Direct196Nongrowth.GrowingMatchedOffset

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the entire selected original8 parent.
The U2eleven arm has a SAME canonical t-7 incoming prefix [1,7,11].
Its valid fourth-column interval is [4,15], with the previous reflected
bit retained. G2eleven instead forces three zero reflected windows and
U3≤1, so that correlated branch is excluded. No caller guard, room,
width, new occurrence or native acceptance is asserted.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroSecondCoefficients
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_support_zero (a b c h k j : Nat)
    (hs : Support a b c 0 h k j) :
    a=7 ∧ b=15 ∧ c=10 ∧ h=1 ∧ k=0 ∧ j=0 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨ha,hb,hc,hz,hh,hk,hj⟩
  all_goals omega

private theorem index_one_lt (N : Nat) (hN : 3≤N) : 1<N := by
  omega

private theorem index_two_lt (N : Nat) (hN : 3≤N) : 2<N := by
  omega

private theorem second_eleven_first (y h : Nat)
    (hh : h≤1) (he : y=11%10+(11+h)%10) :
    y=2+h ∧ y≤3 := by
  omega

private theorem second_middle_linear (y v k : Nat)
    (hy : y≤3) (hk : k≤1)
    (he : v=(y+1)%10+(y+k)%10) :
    v=2*y+1+k ∧ v≤8 := by
  omega

private theorem second_last_linear (v w j : Nat)
    (hv : v≤8) (hj : j≤1)
    (he : w=(v+1)%10+(v+j)%10) : w=2*v+1+j := by
  omega

private theorem fourth_index_three (N : Nat) (hN : 4≤N) : 3<N := by
  omega

private theorem fourth_index_back (N : Nat) : N-1-3=N-4 := by
  omega

private theorem fourth_incoming_width (t N : Nat)
    (ht : 110≤t) (hWidth : t-7+11≤4*N) : 4≤N := by
  omega

private theorem fourth_predecessor_clock (t : Nat)
    (ht : 110≤t) : t-7+1=t-6 := by
  omega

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

private theorem eleven_final_eleven (v j : Nat)
    (hj : j≤1) (he : 11=2*v+1+j) : v=5 ∧ j=0 := by
  omega

private theorem eleven_middle_two (y k : Nat)
    (hk : k≤1) (he : 5=2*y+1+k) : y=2 ∧ k=0 := by
  omega

private theorem eleven_first_zero (h : Nat)
    (he : 2=2+h) : h=0 := by
  omega

private theorem eleven_third_forced (y v h k j : Nat)
    (hd : ThirdData 7 15 10 1 0 0 11 y v 11 h k j) :
    y=2 ∧ v=5 ∧ h=0 ∧ k=0 ∧ j=0 := by
  rcases hd with ⟨_hx,_hy,_hv,hh,hk,hj,_hcU,hU,_hcT,hT,_hcR,hR⟩
  change y=11%10+(11+h)%10 at hU
  change v=(y+1)%10+(y+k)%10 at hT
  change 11=(v+1)%10+(v+j)%10 at hR
  have hFirst := second_eleven_first y h hh hU
  have hMiddle := second_middle_linear y v k hFirst.2 hk hT
  have hLast := second_last_linear v 11 j hMiddle.2 hj hR
  have hFinal := eleven_final_eleven v j hj hLast
  have hMid := eleven_middle_two y k hk
    (by simpa only [hFinal.1] using hMiddle.1)
  have hFirstZero := eleven_first_zero h
    (by simpa only [hMid.1] using hFirst.1)
  exact ⟨hMid.1,hFinal.1,hFirstZero,hMid.2,hFinal.2⟩

private theorem eleven_zero_window (x h : Nat)
    (he : (x+h)/10=0) : x≤9 := by
  omega

private theorem eleven_middle_four (y v k : Nat)
    (hWindow : (y+k)/10=0)
    (he : v=y%10+(y+k)%10) (hv : v≤9) : y≤4 := by
  omega

private theorem eleven_first_one (x y h : Nat)
    (hWindow : (x+h)/10=0)
    (he : y=(x+1)%10+(x+h)%10) (hy : y≤4) : x≤1 := by
  omega

/-- The three actual zero reflected windows remain correlated. This
solver-free assembly uses only the first two SAME nongrowing emissions. -/
private theorem eleven_three_windows_small (x y v h k j : Nat)
    (hUWindow : (x+h)/10=0)
    (hTWindow : (y+k)/10=0)
    (hRWindow : (v+j)/10=0)
    (hU : y=(x+1)%10+(x+h)%10)
    (hT : v=y%10+(y+k)%10) : x≤1 := by
  have hV := eleven_zero_window v j hRWindow
  have hY := eleven_middle_four y v k hTWindow hT hV
  exact eleven_first_one x y h hUWindow hU hY

/-- The previous reflected bit belongs in the ordinary window. The
valid lower endpoint is four, not five. -/
private theorem incoming_eleven_window_scalar (u a c b n : Nat)
    (hb : b≤1) (hn : n≤1)
    (hLow : 10*c≤a+b) (hHigh : a+b≤9+10*c)
    (he : u+10*(c+b)=a+(5+9*b)+b+n) :
    4≤u ∧ u≤15 := by
  omega

private theorem eleven_incoming_conflict (x : Nat)
    (hLow : 4≤x) (hHigh : x≤1) : False := by
  omega

private theorem eleven_remaining_set (g : Nat)
    (hSet : g=11 ∨ g=13 ∨ g=14 ∨ g=15 ∨ g=16)
    (hNo : g≠11) : g=13 ∨ g=14 ∨ g=15 ∨ g=16 := by
  omega

/-- A private same-source inlet for this actual consumer. It reuses the
admitted full14 offset6 then5 and both ordinary windows at column3. -/
private theorem incoming_eleven_fourth_window
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 4≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=7)
    (h2 : nextColumns a N 2=11) :
    4≤nextColumns a N 3 ∧ nextColumns a N 3≤15 := by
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

  have hSix :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      a N 1 1 6 1 ha ⟨by decide,by omega⟩ hGrow
      (by simpa only [Nat.sub_self] using hA0) hLow1
      (by simpa only [Nat.sub_self] using hBack0) h1 ⟨by decide,by decide⟩
  have hFive :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      a N 2 6 5 (backCarry a N 1) ha ⟨by decide,by omega⟩ hGrow
      hSix.1 hSix.2 rfl h2 ⟨by decide,by decide⟩
  have hThree := growing_balance a N 3 ha (by decide) (by omega) hGrow
  change nextColumns a N 3+10*(carry a 4+backCarry a N 2)=
    a 3+a 2+carry a 3+backCarry a N 3 at hThree
  rw [hFive.1,hFive.2] at hThree
  have hLow := (low_window a 3).1
  have hHigh := (low_window a 3).2
  rw [hFive.2] at hLow hHigh
  exact incoming_eleven_window_scalar (nextColumns a N 3) (a 3)
    (carry a 4) (backCarry a N 2) (backCarry a N 3)
    (backCarry_bounded a N 2 ha.2.2.1)
    (backCarry_bounded a N 3 ha.2.2.1) hLow hHigh hThree

/-- The original U2eleven branch excludes G2eleven and retains the
complete existing parent over every SAME earlier witness. -/
theorem global_not_nine_three_nongrowing_zero_eleven_fourth_profile
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (
    ((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      (columnSum p L 2=10 → columnSum g W 2=4 ∨ columnSum g W 2=5 ∨
        columnSum g W 2=6 ∨ columnSum g W 2=7 ∨ columnSum g W 2=10) ∧
      (columnSum p L 2=11 → columnSum g W 2=11 ∨ columnSum g W 2=13 ∨
        columnSum g W 2=14 ∨ columnSum g W 2=15 ∨ columnSum g W 2=16) ∧
      (columnSum e ell 2=1 ∨ columnSum e ell 2=2 ∨
        columnSum e ell 2=4 ∨ columnSum e ell 2=5 ∨
        columnSum e ell 2=6 ∨ columnSum e ell 2=7)
    ) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum p L 2=11 →
      (4≤columnSum p L 3 ∧ columnSum p L 3≤15) ∧
      columnSum g W 2≠11 ∧
      (columnSum g W 2=13 ∨ columnSum g W 2=14 ∨
        columnSum g W 2=15 ∨ columnSum g W 2=16) := by
  have hParent := global_not_nine_three_nongrowing_zero_second_coefficients
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hUEleven
  have hSets := hParent.2 p L hHistory hEleven hcU hcT hcR hZero
  let u := columnSum p L
  change u 2=11 at hUEleven
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,_hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hT : Admissible L (T u L) := by
    simpa only [T,nextWidth,hcU,if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R,nextWidth,hcT,if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]
  have hWL : W=L := hWidth.symm.trans hWidthZero
  have hL3 : 3≤L := Nat.le_trans (by decide : 3≤29) hL
  have hL4 : 4≤L := Nat.le_trans (by decide : 4≤29) hL
  have hI3 : 3<L := fourth_index_three L hL4
  have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
    intro i hi
    have hm := hMap i (by simpa only [hWL] using hi)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hm
  have hQEleven : Q u L 0=11 := (hQMap 0 hu.1).trans hEleven
  have hQZero : Q u L 1=0 := (hQMap 1 (index_one_lt L hL3)).trans hZero
  have hAllowed : Allowed (Q u L 1) := by
    simp [Allowed,hQZero]
  have hData : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) := by
    rcases second_column_data u L hu hL3 hcU hcT hcR hQEleven with
      ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
    exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩
  have hSupport := (scalar_support_iff _ _ _ _ _ _ _).mp hData
  rw [hQZero] at hSupport
  obtain ⟨hU1,hT1,hR1,hUBack,hTBack,hRBack⟩ := scalar_support_zero
    (u 1) (T u L 1) (R u L 1)
    (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport
  have hThird : ThirdData (u 1) (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2))
      (u 2) (T u L 2) (R u L 2) (Q u L 2)
      (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) :=
    third_column_data u L hu hL3 hcU hcT hcR hQEleven
  rw [hU1,hT1,hR1,hUBack,hTBack,hRBack,hUEleven] at hThird
  obtain ⟨hU0,_hT0,_hR0,hULow1,hTLow1,hRLow1,_hUB1,_hTB1,_hRB1⟩ :=
    outer_chain u L hu hL3 hcU hcT hcR hQEleven
  have hULow2 : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [hU1,hULow1]
    rfl
  have hTLow2 : carry (T u L) 2=1 := by
    change (T u L 1+carry (T u L) 1)/10=1
    rw [hT1,hTLow1]
    rfl
  have hRLow2 : carry (R u L) 2=1 := by
    change (R u L 1+carry (R u L) 1)/10=1
    rw [hR1,hRLow1]
    rfl
  have hULow3 : carry u 3=1 := by
    change (u 2+carry u 2)/10=1
    rw [hUEleven,hULow2]
    rfl
  obtain ⟨a,N,ha,hLower,_hUpperWidth⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-7)
  have ht : 110≤t := hCommon.1
  have hN4 : 4≤N := fourth_incoming_width t N ht hLower
  let A := columnSum a N
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  have hpStep : Canonical (step (orbit 196 (t-7))) p L := by
    change Canonical (orbit 196 (t-7+1)) p L
    rw [fourth_predecessor_clock t ht]
    exact hp
  obtain ⟨b,hb,hRep⟩ := representation_next
    (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)
  obtain ⟨hNL,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep
  have hActualMap : ∀ i, i<L → nextColumns A N i=u i := by
    intro i hi
    have hiNext : i<nextWidth A N := by
      rw [hNL]
      exact hi
    exact (hRep i hiNext).symm.trans (hSame i hiNext)
  have hIncoming := incoming_eleven_fourth_window A N hA hN4
    ((hActualMap 0 hu.1).trans hU0)
    ((hActualMap 1 (index_one_lt L hL3)).trans hU1)
    ((hActualMap 2 (index_two_lt L hL3)).trans hUEleven)
  rw [hActualMap 3 hI3] at hIncoming
  have hNoEleven : columnSum g W 2≠11 := by
    intro hGEleven
    have hQEleven2 : Q u L 2=11 :=
      (hQMap 2 (index_two_lt L hL3)).trans hGEleven
    have hThirdEleven := hThird
    rw [hQEleven2] at hThirdEleven
    obtain ⟨hT2,hR2,hUBack3,hTBack3,hRBack3⟩ := eleven_third_forced
      (T u L 2) (R u L 2) (carry u (L-3))
      (carry (T u L) (L-3)) (carry (R u L) (L-3)) hThirdEleven
    have hTLow3 : carry (T u L) 3=0 := by
      change (T u L 2+carry (T u L) 2)/10=0
      rw [hT2,hTLow2]
      rfl
    have _hRLow3 : carry (R u L) 3=0 := by
      change (R u L 2+carry (R u L) 2)/10=0
      rw [hR2,hRLow2]
      rfl
    have hUWindow := (folded_carry_transition u L 3 hI3 hu.2.2.2.1).2
    have hTWindow := (folded_carry_transition (T u L) L 3 hI3 hT.2.2.2.1).2
    have hRWindow := (folded_carry_transition (R u L) L 3 hI3 hR.2.2.2.1).2
    rw [fourth_index_back L,hUBack3] at hUWindow
    rw [fourth_index_back L,hTBack3] at hTWindow
    rw [fourth_index_back L,hRBack3] at hRWindow
    have hUEmit := folded_emission_no_overflow u L 3 hI3 hu.2.2.2.1 hcU
    have hTEmit := folded_emission_no_overflow (T u L) L 3 hI3 hT.2.2.2.1 hcT
    simp only [fourth_index_back L,hULow3] at hUEmit
    simp only [fourth_index_back L,hTLow3,Nat.add_zero] at hTEmit
    change T u L 3=(u 3+1)%10+(u 3+carry u (L-4))%10 at hUEmit
    change R u L 3=T u L 3%10+(T u L 3+carry (T u L) (L-4))%10 at hTEmit
    have hSmall := eleven_three_windows_small (u 3) (T u L 3) (R u L 3)
      (carry u (L-4)) (carry (T u L) (L-4)) (carry (R u L) (L-4))
      hUWindow.symm hTWindow.symm hRWindow.symm hUEmit hTEmit
    exact eleven_incoming_conflict (u 3) hIncoming.1 hSmall
  exact ⟨hIncoming,hNoEleven,
    eleven_remaining_set (columnSum g W 2) (hSets.2.1 hUEleven) hNoEleven⟩

#print axioms global_not_nine_three_nongrowing_zero_eleven_fourth_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile
