import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile

/-!
SOURCE_ONLY_UNCOMPILED. Retain the complete original8 parent.
The SAME zero/U2eleven/G2thirteen arm has two correlated fourth columns.
Existing E guards force E3=V3=9 and their exact reflected ports. The
actual t-7 incoming row is retained with its width and complete map.
Output-five uses direct offset-zero arithmetic, never the positive-offset
API at zero. No caller guard, room, width or new occurrence is assumed.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenThirteenFourthProfile

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile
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

private theorem scalar_head_zero (x z y : Nat)
    (hs : HeadCases 11 0 x z y) : x=2 ∧ z=2 := by
  unfold HeadCases at hs
  omega

private theorem scalar_guard_two (s t : Nat)
    (hg : DoubleLowGuard 2 s t) : s=0 := by
  unfold DoubleLowGuard at hg
  omega

private theorem scalar_zero_quotient (b : Nat)
    (hb : b≤1) : b/10=0 := by
  omega

private theorem index_one_one (N : Nat) : N-1-1=N-2 := by
  omega

private theorem index_one_two (N : Nat) : N-1-2=N-3 := by
  omega

private theorem index_two_add (N : Nat) (hN : 3≤N) : N-2+1=N-1 := by
  omega

private theorem eleven_first_zero (h : Nat)
    (he : 2=2+h) : h=0 := by
  omega

private theorem thirteen_index_three_add (N : Nat) (hN : 4≤N) :
    N-3+1=N-2 := by
  omega

private theorem thirteen_final_six (v j : Nat)
    (hj : j≤1) (he : 13=2*v+1+j) : v=6 ∧ j=0 := by
  omega

private theorem thirteen_middle_two (y k : Nat)
    (hk : k≤1) (he : 6=2*y+1+k) : y=2 ∧ k=1 := by
  omega

private theorem thirteen_third_forced (y v h k j : Nat)
    (hd : ThirdData 7 15 10 1 0 0 11 y v 13 h k j) :
    y=2 ∧ v=6 ∧ h=0 ∧ k=1 ∧ j=0 := by
  rcases hd with ⟨_hx,_hy,_hv,hh,hk,hj,_hcU,hU,_hcT,hT,_hcR,hR⟩
  change y=11%10+(11+h)%10 at hU
  change v=(y+1)%10+(y+k)%10 at hT
  change 13=(v+1)%10+(v+j)%10 at hR
  have hFirst := second_eleven_first y h hh hU
  have hMiddle := second_middle_linear y v k hFirst.2 hk hT
  have hLast := second_last_linear v 13 j hMiddle.2 hj hR
  have hFinal := thirteen_final_six v j hj hLast
  have hMid := thirteen_middle_two y k hk
    (by simpa only [hFinal.1] using hMiddle.1)
  have hFirstZero := eleven_first_zero h
    (by simpa only [hMid.1] using hFirst.1)
  exact ⟨hMid.1,hFinal.1,hFirstZero,hMid.2,hFinal.2⟩

private theorem thirteen_second_e_four (e c b n : Nat)
    (hn : n≤1) (hc : c=13/10) (hb : b=(13+n)/10)
    (he : e+10*c=13+b) : e=4 ∧ c=1 ∧ b=1 := by
  omega

private theorem thirteen_guard_four (b v : Nat)
    (hb : b≤1) (hv : v≤1) (hg : DoubleLowGuard 4 b v) :
    b=1 ∧ v=1 := by
  unfold DoubleLowGuard at hg
  omega

private theorem thirteen_e_upper (g e c b : Nat)
    (hg : g≤18) (hb : b≤1)
    (hc : c=(g+1)/10)
    (he : e+10*(c+1)=g+13+1+b) : e≤13 := by
  omega

private theorem thirteen_e_v_nine (e v c b n : Nat)
    (he : e≤13) (hb : b≤1) (hn : n≤1)
    (hc : c=e/10)
    (hEBack : 1=(e+b)/10) (hVBack : 1=(v+n)/10)
    (hMap : v+10*(c+1)=2*e+b) :
    e=9 ∧ v=9 ∧ c=0 ∧ b=1 ∧ n=1 := by
  omega

private theorem thirteen_g_two_cases (g c b n : Nat)
    (hg : g≤18) (hn : n≤1)
    (hc : c=(g+1)/10) (hb : b=(g+n)/10)
    (he : 9+10*(c+1)=g+13+1+b) :
    (g=5 ∧ c=0 ∧ b=0) ∨ (g=14 ∧ c=1 ∧ b=1) := by
  omega

private theorem thirteen_last_five (v j : Nat)
    (hj : j≤1) (hw : (v+j)/10=0)
    (he : 5=v%10+(v+j)%10) : v=2 ∧ j=1 := by
  omega

private theorem thirteen_last_fourteen (v j : Nat)
    (hj : j≤1) (hw : (v+j)/10=0)
    (he : 14=v%10+(v+j)%10) : v=7 ∧ j=0 := by
  omega

private theorem thirteen_middle_eleven (y k : Nat)
    (hk : k≤1) (hw : (y+k)/10=1)
    (he : 2=y%10+(y+k)%10) : y=11 ∧ k=0 := by
  omega

private theorem thirteen_middle_thirteen (y k : Nat)
    (hk : k≤1) (hw : (y+k)/10=1)
    (he : 7=y%10+(y+k)%10) : y=13 ∧ k=1 := by
  omega

private theorem thirteen_first_five (x h : Nat)
    (hh : h≤1) (hw : (x+h)/10=0)
    (he : 11=(x+1)%10+(x+h)%10) : x=5 ∧ h=0 := by
  omega

private theorem thirteen_first_six (x h : Nat)
    (hh : h≤1) (hw : (x+h)/10=0)
    (he : 13=(x+1)%10+(x+h)%10) : x=6 ∧ h=0 := by
  omega

private theorem thirteen_row_five (x y v h k j : Nat)
    (hh : h≤1) (hk : k≤1) (hj : j≤1)
    (hUBack : (x+h)/10=0) (hTBack : (y+k)/10=1)
    (hRBack : (v+j)/10=0)
    (hU : y=(x+1)%10+(x+h)%10)
    (hT : v=y%10+(y+k)%10)
    (hR : 5=v%10+(v+j)%10) :
    x=5 ∧ y=11 ∧ v=2 ∧ h=0 ∧ k=0 ∧ j=1 := by
  have hLast := thirteen_last_five v j hj hRBack hR
  have hMiddle := thirteen_middle_eleven y k hk hTBack
    (by simpa only [hLast.1] using hT)
  have hFirst := thirteen_first_five x h hh hUBack
    (by simpa only [hMiddle.1] using hU)
  exact ⟨hFirst.1,hMiddle.1,hLast.1,hFirst.2,hMiddle.2,hLast.2⟩

private theorem thirteen_row_fourteen (x y v h k j : Nat)
    (hh : h≤1) (hk : k≤1) (hj : j≤1)
    (hUBack : (x+h)/10=0) (hTBack : (y+k)/10=1)
    (hRBack : (v+j)/10=0)
    (hU : y=(x+1)%10+(x+h)%10)
    (hT : v=y%10+(y+k)%10)
    (hR : 14=v%10+(v+j)%10) :
    x=6 ∧ y=13 ∧ v=7 ∧ h=0 ∧ k=1 ∧ j=0 := by
  have hLast := thirteen_last_fourteen v j hj hRBack hR
  have hMiddle := thirteen_middle_thirteen y k hk hTBack
    (by simpa only [hLast.1] using hT)
  have hFirst := thirteen_first_six x h hh hUBack
    (by simpa only [hMiddle.1] using hU)
  exact ⟨hFirst.1,hMiddle.1,hLast.1,hFirst.2,hMiddle.2,hLast.2⟩

/-- Offset zero is handled by the exact scalar equation, not by the
positive-offset theorem. The upper coefficient bound is essential. -/
private theorem thirteen_incoming_five_boundary (a c b n z : Nat)
    (ha : a≤18) (hb : b≤1) (hn : n≤1) (hz : z≤1)
    (hLow : 10*c≤a+b) (hBack : n=(a+z)/10)
    (he : 5+10*(c+b)=a+(5+9*b)+b+n) :
    (a=0 ∧ c=0 ∧ n=0) ∨
    (a=9 ∧ c=1 ∧ b=1 ∧ n=1 ∧ z=1) := by
  omega

/-- The SAME incoming [1,7,11] row. Offset6 then5 are admitted
positive-offset applications. The output-five branch is proved directly. -/
private theorem thirteen_incoming_ports
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 4≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=7)
    (h2 : nextColumns a N 2=11) :
    carry a N=1 ∧
    a 2=5+9*backCarry a N 2 ∧ carry a 3=backCarry a N 2 ∧
    (nextColumns a N 3=5 →
      (a 3=0 ∧ carry a 4=0 ∧ backCarry a N 3=0) ∨
      (a 2=14 ∧ a 3=9 ∧ carry a 3=1 ∧ carry a 4=1 ∧
        backCarry a N 2=1 ∧ backCarry a N 3=1 ∧ backCarry a N 4=1)) ∧
    (nextColumns a N 3=6 →
      a 3=1+9*backCarry a N 3 ∧ carry a 4=backCarry a N 3) := by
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
  refine ⟨hGrow,hFive.1,hFive.2,?_,?_⟩
  · intro hOutputFive
    have hEq := growing_balance a N 3 ha (by decide) (by omega) hGrow
    change nextColumns a N 3+10*(carry a 4+backCarry a N 2)=
      a 3+a 2+carry a 3+backCarry a N 3 at hEq
    rw [hOutputFive,hFive.1,hFive.2] at hEq
    have hLow := (low_window a 3).1
    rw [hFive.2] at hLow
    have hBack : backCarry a N 3=(a 3+backCarry a N 4)/10 := by
      simpa only [backCarry,fourth_index_back N] using
        (folded_carry_transition a N 3 (fourth_index_three N hN) ha.2.2.2.1).2
    have hCases := thirteen_incoming_five_boundary (a 3) (carry a 4)
      (backCarry a N 2) (backCarry a N 3) (backCarry a N 4)
      (ha.2.2.1 3 (fourth_index_three N hN))
      (backCarry_bounded a N 2 ha.2.2.1)
      (backCarry_bounded a N 3 ha.2.2.1)
      (backCarry_bounded a N 4 ha.2.2.1) hLow hBack hEq
    rcases hCases with hZero | ⟨hA3,hC4,hB2,hB3,hB4⟩
    · exact Or.inl hZero
    · have hA2 : a 2=14 := by
        simpa only [hB2] using hFive.1
      have hC3 : carry a 3=1 := hFive.2.trans hB2
      exact Or.inr ⟨hA2,hA3,hC3,hC4,hB2,hB3,hB4⟩
  · intro hOutputSix
    exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      a N 3 5 1 (backCarry a N 2) ha
      ⟨by decide,fourth_index_three N hN⟩ hGrow
      hFive.1 hFive.2 rfl hOutputSix ⟨by decide,by decide⟩

/-- Preserve the full parent and expose both correlated fourth profiles
on the SAME original history, including the actual incoming source ports. -/
theorem global_not_nine_three_nongrowing_zero_eleven_thirteen_fourth_profile
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (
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
        columnSum g W 2=15 ∨ columnSum g W 2=16)
    ) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum p L 2=11 →
      columnSum g W 2=13 →
      T (columnSum p L) L 2=2 ∧
      R (columnSum p L) L 2=6 ∧
      carry (columnSum p L) 3=1 ∧
      carry (T (columnSum p L) L) 3=0 ∧
      carry (R (columnSum p L) L) 3=0 ∧
      backCarry (columnSum p L) L 3=0 ∧
      backCarry (T (columnSum p L) L) L 3=1 ∧
      backCarry (R (columnSum p L) L) L 3=0 ∧
      columnSum e ell 2=4 ∧
      columnSum e ell 3=9 ∧
      nextColumns (columnSum e ell) ell 3=9 ∧
      carry (columnSum e ell) 3=0 ∧
      carry (nextColumns (columnSum e ell) ell) 3=0 ∧
      backCarry (columnSum e ell) ell 3=1 ∧
      backCarry (nextColumns (columnSum e ell) ell) ell 3=1 ∧
      carry (columnSum e ell) 4=0 ∧
      carry (nextColumns (columnSum e ell) ell) 4=0 ∧
      backCarry (columnSum e ell) ell 4=1 ∧
      backCarry (nextColumns (columnSum e ell) ell) ell 4=1 ∧
      (
        (columnSum p L 3=5 ∧ T (columnSum p L) L 3=11 ∧
          R (columnSum p L) L 3=2 ∧ columnSum g W 3=5 ∧
          carry (columnSum p L) 4=0 ∧
          carry (T (columnSum p L) L) 4=1 ∧
          carry (R (columnSum p L) L) 4=0 ∧
          backCarry (columnSum p L) L 4=0 ∧
          backCarry (T (columnSum p L) L) L 4=0 ∧
          backCarry (R (columnSum p L) L) L 4=1 ∧
          carry (columnSum g W) 4=0 ∧
          backCarry (columnSum g W) W 3=0) ∨
        (columnSum p L 3=6 ∧ T (columnSum p L) L 3=13 ∧
          R (columnSum p L) L 3=7 ∧ columnSum g W 3=14 ∧
          carry (columnSum p L) 4=0 ∧
          carry (T (columnSum p L) L) 4=1 ∧
          carry (R (columnSum p L) L) 4=0 ∧
          backCarry (columnSum p L) L 4=0 ∧
          backCarry (T (columnSum p L) L) L 4=1 ∧
          backCarry (R (columnSum p L) L) L 4=0 ∧
          carry (columnSum g W) 4=1 ∧
          backCarry (columnSum g W) W 3=1)
      ) ∧
      ∃ (a : Nat → Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧
        4≤N ∧ nextWidth (columnSum a N) N=L ∧
        (∀ i, i<L → nextColumns (columnSum a N) N i=columnSum p L i) ∧
        carry (columnSum a N) N=1 ∧
        columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
        carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
        (columnSum p L 3=5 →
          (columnSum a N 3=0 ∧ carry (columnSum a N) 4=0 ∧
            backCarry (columnSum a N) N 3=0) ∨
          (columnSum a N 2=14 ∧ columnSum a N 3=9 ∧
            carry (columnSum a N) 3=1 ∧ carry (columnSum a N) 4=1 ∧
            backCarry (columnSum a N) N 2=1 ∧
            backCarry (columnSum a N) N 3=1 ∧
            backCarry (columnSum a N) N 4=1)) ∧
        (columnSum p L 3=6 →
          columnSum a N 3=1+9*backCarry (columnSum a N) N 3 ∧
          carry (columnSum a N) 4=backCarry (columnSum a N) N 3) := by
  have hParent := global_not_nine_three_nongrowing_zero_eleven_fourth_profile
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hUEleven hGThirteen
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
  have hQThirteen2 : Q u L 2=13 :=
    (hQMap 2 (index_two_lt L hL3)).trans hGThirteen
  rw [hQThirteen2] at hThird
  obtain ⟨hT2,hR2,hUBack3,hTBack3,hRBack3⟩ := thirteen_third_forced
    (T u L 2) (R u L 2) (carry u (L-3))
    (carry (T u L) (L-3)) (carry (R u L) (L-3)) hThird
  have hTLow3 : carry (T u L) 3=0 := by
    change (T u L 2+carry (T u L) 2)/10=0
    simpa only [hT2,hTLow2]
  have hRLow3 : carry (R u L) 3=0 := by
    change (R u L 2+carry (R u L) 2)/10=0
    simpa only [hR2,hRLow2]
  have hHeads := hParent.1.1.1.1.1
  rw [hEleven,hZero] at hHeads
  obtain ⟨hE0,hE1⟩ := scalar_head_zero
    (columnSum e ell 0) (columnSum e ell 1) (columnSum d ell 0) hHeads
  rcases hK3 with ⟨_hFinal,_hLow,hg,hgrow,_hLater,hfull,_hNotNine⟩
  let G := columnSum g W
  let E := columnSum e ell
  let V := nextColumns E ell
  change G 0=11 at hEleven
  change G 1=0 at hZero
  change G 2=13 at hGThirteen
  change E 0=2 at hE0
  change E 1=2 at hE1
  change carry G W=1 at hgrow
  have hG : Admissible W G :=
    NormalizationBridge.canonical_admissible _ g W hg
  have hProfile := hfull.previous.original.entry.full.profiled
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  have hE : Admissible ell E :=
    NormalizationBridge.canonical_admissible _ e ell hProfile.run.start
  have hECarries := hProfile.run.literal_carries t ell 3 d e
  have hENongrow : carry E ell=0 := hECarries.1
  have hV : Admissible ell V := by
    simpa only [nextWidth,hENongrow,if_true] using
      NormalizationBridge.admissible_next E ell hE
  have hW4 : 4≤W := by simpa only [hWL] using hL4
  have hW3 : 3≤W := Nat.le_trans (by decide : 3≤4) hW4
  have hEll4 : 4≤ell := by
    rw [← hIncomingWidth]
    exact Nat.le_trans hW4 (Nat.le_succ W)
  have hEll3 : 3≤ell := Nat.le_trans (by decide : 3≤4) hEll4
  have hGLow1 : carry G 1=1 := by
    change (G 0+0)/10=1
    simpa only [hEleven]
  have hGLow2 : carry G 2=0 := by
    change (G 1+carry G 1)/10=0
    simpa only [hZero,hGLow1]
  have hELow1 : carry E 1=0 := by
    change (E 0+0)/10=0
    simpa only [hE0]
  have hELow2 : carry E 2=0 := by
    change (E 1+carry E 1)/10=0
    simpa only [hE1,hELow1]
  have hGBackEq1 := (folded_carry_transition G W 1
    (index_one_lt W hW3) hG.2.2.2.1).2
  rw [index_one_one W,hZero] at hGBackEq1
  simp only [Nat.zero_add] at hGBackEq1
  have hGBack1 : carry G (W-1)=0 :=
    hGBackEq1.trans (scalar_zero_quotient (carry G (W-2))
      (carry_bounded G W hG.2.2.1 (W-2) (Nat.sub_le W 2)))
  have hGuard1 := (hProfile.three (by rfl) 1
    (index_one_lt ell hEll3)).1
  change DoubleLowGuard (E 1)
    (carry E 1+carry E (ell-1-1))
    (carry V 1+carry V (ell-1-1)) at hGuard1
  rw [hE1,hELow1,index_one_one ell] at hGuard1
  have hESum := scalar_guard_two _ _ hGuard1
  have hEBack2 : carry E (ell-2)=0 := (Nat.add_eq_zero.mp hESum).2
  have hEBack1 : carry E (ell-1)=0 := by
    have heq := (folded_carry_transition E ell 1
      (index_one_lt ell hEll3) hE.2.2.2.1).2
    rw [index_one_one ell,hE1,hEBack2] at heq
    exact heq
  have hV0 : V 0=4 := by
    have heq := folded_emission_no_overflow E ell 0 hE.1 hE.2.2.2.1 hENongrow
    simpa only [hE0,Nat.sub_zero,hEBack1,
      show carry E 0=0 from rfl,Nat.add_zero] using heq
  have hV1 : V 1=4 := by
    have heq := folded_emission_no_overflow E ell 1
      (index_one_lt ell hEll3) hE.2.2.2.1 hENongrow
    simpa only [hE1,hELow1,index_one_one ell,hEBack2,Nat.add_zero] using heq
  have hVLow1 : carry V 1=0 := by
    change (V 0+0)/10=0
    simpa only [hV0]
  have hVLow2 : carry V 2=0 := by
    change (V 1+carry V 1)/10=0
    simpa only [hV1,hVLow1]
  have hGLow3Eq : carry G 3=13/10 := by
    change (G 2+carry G 2)/10=13/10
    rw [hGThirteen,hGLow2,Nat.add_zero]
  have hGBackEq2 := (folded_carry_transition G W 2
    (index_two_lt W hW3) hG.2.2.2.1).2
  rw [index_one_two W,hGThirteen] at hGBackEq2
  have hEG2 := hfull.previous.original.entry.incoming_columns 2
    (index_two_lt ell hEll3)
  change nextColumns G W 2=E 2 at hEG2
  have hGrow2 := next_column_overflow_interior G W 2
    (by decide) (index_two_lt W hW3) hG.2.2.2.1 hgrow
  rw [hEG2,index_two_add W hW3,hGBack1,hZero,hGLow2,hGThirteen] at hGrow2
  have hSecond := thirteen_second_e_four (E 2) (carry G 3)
    (carry G (W-2)) (carry G (W-3))
    (carry_bounded G W hG.2.2.1 (W-3) (Nat.sub_le W 3))
    hGLow3Eq hGBackEq2
    (by simpa only [Nat.zero_add,Nat.add_zero] using hGrow2)
  obtain ⟨hE2,hGLow3,hGBack2⟩ := hSecond
  have hELow3 : carry E 3=0 := by
    change (E 2+carry E 2)/10=0
    simpa only [hE2,hELow2]
  have hGuard2 := (hProfile.three (by rfl) 2
    (index_two_lt ell hEll3)).1
  change DoubleLowGuard (E 2)
    (carry E 2+carry E (ell-1-2))
    (carry V 2+carry V (ell-1-2)) at hGuard2
  simp only [hE2,hELow2,hVLow2,index_one_two ell,Nat.zero_add] at hGuard2
  obtain ⟨hEBack3,hVBack3⟩ := thirteen_guard_four
    (carry E (ell-3)) (carry V (ell-3))
    (carry_bounded E ell hE.2.2.1 (ell-3) (Nat.sub_le ell 3))
    (carry_bounded V ell hV.2.2.1 (ell-3) (Nat.sub_le ell 3)) hGuard2
  have hV2 : V 2=9 := by
    have heq := folded_emission_no_overflow E ell 2
      (index_two_lt ell hEll3) hE.2.2.2.1 hENongrow
    simpa only [hE2,hELow2,index_one_two ell,hEBack3,Nat.add_zero] using heq
  have hVLow3 : carry V 3=0 := by
    change (V 2+carry V 2)/10=0
    simpa only [hV2,hVLow2]
  have hEG3 := hfull.previous.original.entry.incoming_columns 3
    (fourth_index_three ell hEll4)
  change nextColumns G W 3=E 3 at hEG3
  have hGrow3 := next_column_overflow_interior G W 3
    (by decide) (fourth_index_three W hW4) hG.2.2.2.1 hgrow
  rw [hEG3,thirteen_index_three_add W hW4,hGBack2,hGThirteen,hGLow3] at hGrow3
  have hGLow4Eq : carry G 4=(G 3+1)/10 := by
    change (G 3+carry G 3)/10=(G 3+1)/10
    rw [hGLow3]
  have hEUpper := thirteen_e_upper (G 3) (E 3) (carry G 4)
    (carry G (W-3))
    (hG.2.2.1 3 (fourth_index_three W hW4))
    (carry_bounded G W hG.2.2.1 (W-3) (Nat.sub_le W 3))
    hGLow4Eq hGrow3
  have hEBackEq3 := (folded_carry_transition E ell 3
    (fourth_index_three ell hEll4) hE.2.2.2.1).2
  have hVBackEq3 := (folded_carry_transition V ell 3
    (fourth_index_three ell hEll4) hV.2.2.2.1).2
  rw [fourth_index_back ell,hEBack3] at hEBackEq3
  rw [fourth_index_back ell,hVBack3] at hVBackEq3
  have hELow4Eq : carry E 4=E 3/10 := by
    change (E 3+carry E 3)/10=E 3/10
    rw [hELow3,Nat.add_zero]
  have hEMap3 := next_column_no_overflow E ell 3
    (fourth_index_three ell hEll4) hE.2.2.2.1 hENongrow
  simp only [hEBack3,hELow3,fourth_index_back ell,Nat.add_zero] at hEMap3
  have hNine := thirteen_e_v_nine (E 3) (V 3) (carry E 4)
    (carry E (ell-4)) (carry V (ell-4)) hEUpper
    (carry_bounded E ell hE.2.2.1 (ell-4) (Nat.sub_le ell 4))
    (carry_bounded V ell hV.2.2.1 (ell-4) (Nat.sub_le ell 4))
    hELow4Eq hEBackEq3 hVBackEq3 hEMap3
  obtain ⟨hE3,hV3,hELow4,hEBack4,hVBack4⟩ := hNine
  have hVLow4 : carry V 4=0 := by
    change (V 3+carry V 3)/10=0
    simpa only [hV3,hVLow3]
  have hGBackEq3 := (folded_carry_transition G W 3
    (fourth_index_three W hW4) hG.2.2.2.1).2
  rw [fourth_index_back W] at hGBackEq3
  have hGCases := thirteen_g_two_cases (G 3) (carry G 4)
    (carry G (W-3)) (carry G (W-4))
    (hG.2.2.1 3 (fourth_index_three W hW4))
    (carry_bounded G W hG.2.2.1 (W-4) (Nat.sub_le W 4))
    hGLow4Eq hGBackEq3 (by simpa only [hE3] using hGrow3)
  have hUWindow := (folded_carry_transition u L 3 hI3 hu.2.2.2.1).2
  have hTWindow := (folded_carry_transition (T u L) L 3 hI3 hT.2.2.2.1).2
  have hRWindow := (folded_carry_transition (R u L) L 3 hI3 hR.2.2.2.1).2
  rw [fourth_index_back L,hUBack3] at hUWindow
  rw [fourth_index_back L,hTBack3] at hTWindow
  rw [fourth_index_back L,hRBack3] at hRWindow
  have hUEmit := folded_emission_no_overflow u L 3 hI3 hu.2.2.2.1 hcU
  have hTEmit := folded_emission_no_overflow (T u L) L 3 hI3 hT.2.2.2.1 hcT
  have hREmit := folded_emission_no_overflow (R u L) L 3 hI3 hR.2.2.2.1 hcR
  simp only [fourth_index_back L,hULow3] at hUEmit
  simp only [fourth_index_back L,hTLow3,Nat.add_zero] at hTEmit
  simp only [fourth_index_back L,hRLow3,Nat.add_zero] at hREmit
  change T u L 3=(u 3+1)%10+(u 3+carry u (L-4))%10 at hUEmit
  change R u L 3=T u L 3%10+(T u L 3+carry (T u L) (L-4))%10 at hTEmit
  change Q u L 3=R u L 3%10+(R u L 3+carry (R u L) (L-4))%10 at hREmit
  rw [hQMap 3 hI3] at hREmit
  change G 3=R u L 3%10+(R u L 3+carry (R u L) (L-4))%10 at hREmit
  have hUB4Bound := carry_bounded u L hu.2.2.1 (L-4) (Nat.sub_le L 4)
  have hTB4Bound := carry_bounded (T u L) L hT.2.2.1 (L-4) (Nat.sub_le L 4)
  have hRB4Bound := carry_bounded (R u L) L hR.2.2.1 (L-4) (Nat.sub_le L 4)
  have hRows :
      (
        (columnSum p L 3=5 ∧ T (columnSum p L) L 3=11 ∧
          R (columnSum p L) L 3=2 ∧ columnSum g W 3=5 ∧
          carry (columnSum p L) 4=0 ∧
          carry (T (columnSum p L) L) 4=1 ∧
          carry (R (columnSum p L) L) 4=0 ∧
          backCarry (columnSum p L) L 4=0 ∧
          backCarry (T (columnSum p L) L) L 4=0 ∧
          backCarry (R (columnSum p L) L) L 4=1 ∧
          carry (columnSum g W) 4=0 ∧
          backCarry (columnSum g W) W 3=0) ∨
        (columnSum p L 3=6 ∧ T (columnSum p L) L 3=13 ∧
          R (columnSum p L) L 3=7 ∧ columnSum g W 3=14 ∧
          carry (columnSum p L) 4=0 ∧
          carry (T (columnSum p L) L) 4=1 ∧
          carry (R (columnSum p L) L) 4=0 ∧
          backCarry (columnSum p L) L 4=0 ∧
          backCarry (T (columnSum p L) L) L 4=1 ∧
          backCarry (R (columnSum p L) L) L 4=0 ∧
          carry (columnSum g W) 4=1 ∧
          backCarry (columnSum g W) W 3=1)
      ) := by
    rcases hGCases with ⟨hG3,hGLow4,hGBack3⟩ | ⟨hG3,hGLow4,hGBack3⟩
    · obtain ⟨hU3,hT3,hR3,hUB4,hTB4,hRB4⟩ := thirteen_row_five
        (u 3) (T u L 3) (R u L 3) (carry u (L-4))
        (carry (T u L) (L-4)) (carry (R u L) (L-4))
        hUB4Bound hTB4Bound hRB4Bound
        hUWindow.symm hTWindow.symm hRWindow.symm hUEmit hTEmit
        (by simpa only [hG3] using hREmit)
      have hULow4 : carry u 4=0 := by
        change (u 3+carry u 3)/10=0
        simpa only [hU3,hULow3]
      have hTLow4 : carry (T u L) 4=1 := by
        change (T u L 3+carry (T u L) 3)/10=1
        simpa only [hT3,hTLow3]
      have hRLow4 : carry (R u L) 4=0 := by
        change (R u L 3+carry (R u L) 3)/10=0
        simpa only [hR3,hRLow3]
      exact Or.inl
        ⟨hU3,hT3,hR3,hG3,hULow4,hTLow4,hRLow4,hUB4,hTB4,hRB4,hGLow4,hGBack3⟩
    · obtain ⟨hU3,hT3,hR3,hUB4,hTB4,hRB4⟩ := thirteen_row_fourteen
        (u 3) (T u L 3) (R u L 3) (carry u (L-4))
        (carry (T u L) (L-4)) (carry (R u L) (L-4))
        hUB4Bound hTB4Bound hRB4Bound
        hUWindow.symm hTWindow.symm hRWindow.symm hUEmit hTEmit
        (by simpa only [hG3] using hREmit)
      have hULow4 : carry u 4=0 := by
        change (u 3+carry u 3)/10=0
        simpa only [hU3,hULow3]
      have hTLow4 : carry (T u L) 4=1 := by
        change (T u L 3+carry (T u L) 3)/10=1
        simpa only [hT3,hTLow3]
      have hRLow4 : carry (R u L) 4=0 := by
        change (R u L 3+carry (R u L) 3)/10=0
        simpa only [hR3,hRLow3]
      exact Or.inr
        ⟨hU3,hT3,hR3,hG3,hULow4,hTLow4,hRLow4,hUB4,hTB4,hRB4,hGLow4,hGBack3⟩
  refine ⟨hT2,hR2,hULow3,hTLow3,hRLow3,hUBack3,hTBack3,hRBack3,
    hE2,hE3,hV3,hELow3,hVLow3,hEBack3,hVBack3,hELow4,hVLow4,
    hEBack4,hVBack4,hRows,?_⟩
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
  have hPorts := thirteen_incoming_ports A N hA hN4
    ((hActualMap 0 hu.1).trans hU0)
    ((hActualMap 1 (index_one_lt L hL3)).trans hU1)
    ((hActualMap 2 (index_two_lt L hL3)).trans hUEleven)
  rw [hActualMap 3 hI3] at hPorts
  exact ⟨a,N,ha,hN4,hNL,hActualMap,hPorts⟩

#print axioms global_not_nine_three_nongrowing_zero_eleven_thirteen_fourth_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenThirteenFourthProfile
