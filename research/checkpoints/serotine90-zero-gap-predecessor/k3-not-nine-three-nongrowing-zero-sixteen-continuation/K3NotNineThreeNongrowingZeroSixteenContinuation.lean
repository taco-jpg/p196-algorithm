import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile
import P196.Direct196Nongrowth.GrowingMatchedOffset

/-! SOURCE_ONLY_UNCOMPILED.
The entire original8 parent is retained. The SAME G1zero/G2sixteen
selection forces a correlated two-column continuation; G2sixteen itself
is not asserted impossible. All actual E guards and the t-7 predecessor
come from the original frame. No caller width or guard is added. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenContinuation

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
open P196.Direct196Nongrowth.GrowingMatchedOffset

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

private theorem eleven_three_windows_small (x y v h k j : Nat)
    (hUWindow : (x+h)/10=0)
    (hTWindow : (y+k)/10=0)
    (hRWindow : (v+j)/10=0)
    (hU : y=(x+1)%10+(x+h)%10)
    (hT : v=y%10+(y+k)%10) : x≤1 := by
  have hV := eleven_zero_window v j hRWindow
  have hY := eleven_middle_four y v k hTWindow hT hV
  exact eleven_first_one x y h hUWindow hU hY

private theorem scalar_head_zero (x z y : Nat)
    (hs : HeadCases 11 0 x z y) : x=2 ∧ z=2 := by
  unfold HeadCases at hs
  omega

private theorem fourth_index_three (N : Nat) (hN : 4≤N) : 3<N := by
  omega


private theorem sixteen_index (N i : Nat) (hN : 6≤N) (hi : i≤5) : i<N := by omega

private theorem sixteen_incoming_width (t N : Nat)
    (ht : 110≤t) (hWidth : t-7+11≤4*N) : 6≤N := by omega

private theorem sixteen_back_index (N i : Nat) : N-1-i=N-(i+1) := by omega

private theorem sixteen_back_rec (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) :
    backCarry q N i=(q i+backCarry q N (i+1))/10 := by
  have he := (folded_carry_transition q N i hi hq.2.2.2.1).2
  simpa only [backCarry,sixteen_back_index] using he

private theorem sixteen_emission (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) (hZero : carry q N=0) :
    nextColumns q N i=(q i+carry q i)%10+
      (q i+backCarry q N (i+1))%10 := by
  have he := folded_emission_no_overflow q N i hi hq.2.2.2.1 hZero
  simpa only [backCarry,sixteen_back_index] using he

private theorem sixteen_zero_window (x b : Nat)
    (h : 0=(x+b)/10) : x≤9 := by omega

private theorem sixteen_one_window (x b : Nat)
    (hb : b≤1) (h : 1=(x+b)/10) : 9≤x := by omega

private theorem sixteen_high_back (x b : Nat)
    (hx : 10≤x ∧ x≤18) (hb : b≤1) : (x+b)/10=1 := by omega

private theorem sixteen_guard_seven (s v : Nat)
    (h : DoubleLowGuard 7 s v) : s=0 := by
  unfold DoubleLowGuard at h
  omega

private theorem sixteen_guard_two (s v : Nat)
    (h : DoubleLowGuard 2 s v) : s=0 := by
  unfold DoubleLowGuard at h
  omega

private theorem sixteen_guard_zero_no_nine (e b v : Nat)
    (hWindow : 0=(e+b)/10) (hGuard : DoubleLowGuard e b v) : e≠9 := by
  intro hNine
  have hb : b=0 := by omega
  have hg : DoubleLowGuard 9 0 v := by simpa only [hNine,hb] using hGuard
  have hs := (double_guard_nine 0 v).mp hg
  omega

private theorem sixteen_guard_zero_upper (e b v : Nat)
    (hWindow : 0=(e+b)/10) (hEight : e≠8)
    (hGuard : DoubleLowGuard e b v) : e≤7 := by
  have hn := sixteen_guard_zero_no_nine e b v hWindow hGuard
  omega

private theorem sixteen_ten_set_conflict (g : Nat)
    (hSet : g=4 ∨ g=5 ∨ g=6 ∨ g=7 ∨ g=10) (h : g=16) : False := by omega

private theorem sixteen_last_seven (v b : Nat)
    (hb : b≤1) (h : 16=2*v+1+b) : v=7 ∧ b=1 := by omega

private theorem sixteen_middle_three (y b : Nat)
    (hb : b≤1) (h : 7=2*y+1+b) : y=3 ∧ b=0 := by omega

private theorem sixteen_first_one (b : Nat) (h : 3=2+b) : b=1 := by omega

private theorem sixteen_third_forced (y v h k n : Nat)
    (hd : ThirdData 7 15 10 1 0 0 11 y v 16 h k n) :
    y=3 ∧ v=7 ∧ h=1 ∧ k=0 ∧ n=1 := by
  rcases hd with ⟨_hx,_hy,_hv,hh,hk,hn,_hcU,hU,_hcT,hT,_hcR,hR⟩
  change y=11%10+(11+h)%10 at hU
  change v=(y+1)%10+(y+k)%10 at hT
  change 16=(v+1)%10+(v+n)%10 at hR
  have hFirst := second_eleven_first y h hh hU
  have hMiddle := second_middle_linear y v k hFirst.2 hk hT
  have hLast := second_last_linear v 16 n hMiddle.2 hn hR
  have hEnd := sixteen_last_seven v n hn hLast
  have hMid := sixteen_middle_three y k hk
    (by simpa only [hEnd.1] using hMiddle.1)
  have hStart := sixteen_first_one h
    (by simpa only [hMid.1] using hFirst.1)
  exact ⟨hMid.1,hEnd.1,hStart,hMid.2,hEnd.2⟩

private theorem sixteen_e_two (e : Nat) (h : e+10=16+1) : e=7 := by omega

private theorem sixteen_g_next (g e c b n : Nat)
    (hg : g≤18) (hn : n≤1)
    (hLow : c=(g+1)/10) (hBack : b=(g+n)/10)
    (hBalance : e+10*(c+1)=g+16+1+b)
    (hE : e≤9) (hEight : e≠8) (hNine : e≠9) :
    (g=0 ∧ e=7) ∨ (g=9 ∧ e=6+b) := by omega

private theorem sixteen_e_nine (g e b : Nat)
    (h : (g=0 ∧ e=7) ∨ (g=9 ∧ e=6+b)) (hg : g=9) : e=6+b := by omega

private theorem sixteen_last_cases (r g b : Nat)
    (hr : r≤18) (hb : b≤1) (hWindow : 1=(r+b)/10)
    (hEmit : g=r%10+(r+b)%10) (hG : g=0 ∨ g=9) :
    (r=10 ∧ g=0 ∧ b=0) ∨
    (r=9 ∧ g=9 ∧ b=1) ∨ (r=14 ∧ g=9 ∧ b=1) := by omega

private theorem sixteen_middle_ten (y b : Nat)
    (hWindow : 0=(y+b)/10) (hb : b≤1)
    (hEmit : 10=y%10+(y+b)%10) : y=5 ∧ b=0 := by omega

private theorem sixteen_middle_nine (y b : Nat)
    (hWindow : 0=(y+b)/10) (hb : b≤1)
    (hEmit : 9=y%10+(y+b)%10) : y=4 ∧ b=1 := by omega

private theorem sixteen_middle_fourteen (y b : Nat)
    (hWindow : 0=(y+b)/10) (hb : b≤1)
    (hEmit : 14=y%10+(y+b)%10) : y=7 ∧ b=0 := by omega

private theorem sixteen_first_five (x b : Nat)
    (hx : x≤15) (hb : b≤1) (hWindow : 1=(x+b)/10)
    (hEmit : 5=(x+1)%10+(x+b)%10) : x=12 ∧ b=0 := by omega

private theorem sixteen_first_four (x b : Nat)
    (hx : x≤15) (hb : b≤1) (hWindow : 1=(x+b)/10)
    (hEmit : 4=(x+1)%10+(x+b)%10) : x=11 ∧ b=1 := by omega

private theorem sixteen_first_seven (x b : Nat)
    (hx : x≤15) (hb : b≤1) (hWindow : 1=(x+b)/10)
    (hEmit : 7=(x+1)%10+(x+b)%10) : x=13 ∧ b=0 := by omega

private theorem sixteen_three_rows (x y r g h k n : Nat)
    (hx : x≤15) (hr : r≤18) (hh : h≤1) (hk : k≤1) (hn : n≤1)
    (hUWindow : 1=(x+h)/10) (hTWindow : 0=(y+k)/10)
    (hRWindow : 1=(r+n)/10)
    (hU : y=(x+1)%10+(x+h)%10)
    (hT : r=y%10+(y+k)%10) (hR : g=r%10+(r+n)%10)
    (hG : g=0 ∨ g=9) :
    (x=12 ∧ y=5 ∧ r=10 ∧ g=0 ∧ h=0 ∧ k=0 ∧ n=0) ∨
    (x=11 ∧ y=4 ∧ r=9 ∧ g=9 ∧ h=1 ∧ k=1 ∧ n=1) ∨
    (x=13 ∧ y=7 ∧ r=14 ∧ g=9 ∧ h=0 ∧ k=0 ∧ n=1) := by
  rcases sixteen_last_cases r g n hr hn hRWindow hR hG with ha | hb | hc
  · obtain ⟨hr0,hg0,hn0⟩ := ha
    obtain ⟨hy,hk0⟩ := sixteen_middle_ten y k hTWindow hk
      (by simpa only [hr0] using hT)
    obtain ⟨hx0,hh0⟩ := sixteen_first_five x h hx hh hUWindow
      (by simpa only [hy] using hU)
    exact Or.inl ⟨hx0,hy,hr0,hg0,hh0,hk0,hn0⟩
  · obtain ⟨hr0,hg0,hn0⟩ := hb
    obtain ⟨hy,hk0⟩ := sixteen_middle_nine y k hTWindow hk
      (by simpa only [hr0] using hT)
    obtain ⟨hx0,hh0⟩ := sixteen_first_four x h hx hh hUWindow
      (by simpa only [hy] using hU)
    exact Or.inr (Or.inl ⟨hx0,hy,hr0,hg0,hh0,hk0,hn0⟩)
  · obtain ⟨hr0,hg0,hn0⟩ := hc
    obtain ⟨hy,hk0⟩ := sixteen_middle_fourteen y k hTWindow hk
      (by simpa only [hr0] using hT)
    obtain ⟨hx0,hh0⟩ := sixteen_first_seven x h hx hh hUWindow
      (by simpa only [hy] using hU)
    exact Or.inr (Or.inr ⟨hx0,hy,hr0,hg0,hh0,hk0,hn0⟩)

private theorem sixteen_incoming_seven_lower (u a c b n : Nat)
    (hb : b≤1) (hLow : 10*c≤a+b)
    (h : u+10*(c+b)=a+(7+9*b)+b+n) : 6≤u := by omega

private theorem sixteen_incoming_eight_lower (u a c b n : Nat)
    (hb : b≤1) (hLow : 10*c≤a+b)
    (h : u+10*(c+b)=a+(8+9*b)+b+n) : 7≤u := by omega

private theorem sixteen_incoming_six_upper (u a c b n : Nat)
    (hn : n≤1) (hHigh : a+b≤9+10*c)
    (h : u+10*(c+b)=a+(6+9*b)+b+n) : u≤16 := by omega

private theorem sixteen_bounds_conflict (x : Nat)
    (hLow : 6≤x) (hHigh : x≤1) : False := by omega

private theorem sixteen_thirteen_u (x y b : Nat)
    (hx : 7≤x) (hb : b≤1)
    (hWindow : 0=(x+b)/10) (hy : y≤9)
    (hEmit : y=(x+1)%10+(x+b)%10) :
    x=9 ∧ y=9 ∧ b=0 := by omega

private theorem sixteen_thirteen_r (r b : Nat)
    (hr : r≤18) (hb : b≤1) (hWindow : 0=(9+b)/10)
    (hEmit : r=9%10+(9+b)%10) : r=18 ∧ b=0 := by omega

private theorem sixteen_thirteen_g (g b : Nat)
    (hb : b≤1) (hEmit : g=(18+1)%10+(18+b)%10) :
    17≤g ∧ g≤18 := by omega

private theorem sixteen_high_e (e g : Nat)
    (hg : 17≤g) (h : e+20=g+9+1+1) : 8≤e := by omega

private theorem sixteen_e_conflict (e : Nat)
    (hLow : 8≤e) (hHigh : e≤7) : False := by omega

private theorem sixteen_next_rows (x y r h k : Nat)
    (hx : x≤16) (hh : h≤1) (hk : k≤1) (hr : 9≤r)
    (hUWindow : 1=(x+h)/10) (hTWindow : 1=(y+k)/10)
    (hU : y=(x+1)%10+(x+h)%10)
    (hT : r=y%10+(y+k)%10) :
    (x=14 ∧ y=9 ∧ r=9 ∧ h=0 ∧ k=1) ∨
    (x=16 ∧ y=14 ∧ r=9 ∧ h=1 ∧ k=1) := by omega

private theorem sixteen_nine_back (b : Nat)
    (hb : b≤1) (h : 1=(9+b)/10) : b=1 := by omega

private theorem sixteen_incoming_sixteen (a c b n z : Nat)
    (ha : a≤18) (hb : b≤1) (hn : n≤1) (hz : z≤1)
    (hLow : c=(a+b)/10) (hBack : n=(a+z)/10)
    (h : 16+10*(c+b)=a+(6+9*b)+b+n) :
    a=9 ∧ c=0 ∧ b=0 ∧ n=1 ∧ z=1 := by omega

private theorem sixteen_incoming_nine_upper (u a c : Nat)
    (hHigh : a≤9+10*c) (h : u+10*(c+1)=a+9+1) : u≤9 := by omega

private theorem sixteen_next_conflict (u v b : Nat)
    (hu : u≤9) (hv : 9≤v) (hb : b≤1)
    (hWindow : 1=(u+b)/10)
    (hEmit : v=(u+1)%10+(u+b)%10) : False := by omega

private theorem sixteen_e_phases (e f b : Nat)
    (hb : b≤1) (he : e=6+b) (hf : f+10*(1+b)=19+b) :
    (b=0 ∧ e=6 ∧ f=9) ∨ (b=1 ∧ e=7 ∧ f=0) := by omega

private theorem sixteen_nine_equal (b n : Nat)
    (hn : n≤1) (h : b=(9+n)/10) : b=n := by omega

private theorem sixteen_back_zero (b n : Nat)
    (hn : n≤1) (h : b=(0+n)/10) : b=0 := by omega

private theorem sixteen_guard_nine_one (b v : Nat)
    (hb : b≤1) (h : DoubleLowGuard 9 b v) : b=1 := by
  have hs := (double_guard_nine b v).mp h
  omega


private theorem sixteen_incoming_start
    (a : Nat→Nat) (N : Nat) (ha : Admissible N a) (hN : 6≤N)
    (h0 : nextColumns a N 0=1) (h1 : nextColumns a N 1=7)
    (h2 : nextColumns a N 2=11) :
    carry a N=1 ∧
    a 2=5+9*backCarry a N 2 ∧ carry a 3=backCarry a N 2 := by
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
  exact ⟨hGrow,hFive⟩

/-- Preserve original8 and the complete parent; G2sixteen itself remains a conditional branch. -/
theorem global_not_nine_three_nongrowing_zero_sixteen_continuation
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
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=16 →
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    ∃ (a : Nat→Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
      carry (columnSum a N) N=1 ∧
      (∀ i, i<L → nextColumns (columnSum a N) N i=u i) ∧
      columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      columnSum a N 3=6+9*backCarry (columnSum a N) N 3 ∧
      carry (columnSum a N) 4=backCarry (columnSum a N) N 3 ∧
      columnSum a N 4=8+9*backCarry (columnSum a N) N 4 ∧
      carry (columnSum a N) 5=backCarry (columnSum a N) N 4 ∧
      u 2=11 ∧ T u L 2=3 ∧ R u L 2=7 ∧
      u 3=11 ∧ T u L 3=4 ∧ R u L 3=9 ∧ G 3=9 ∧
      u 4=14 ∧ T u L 4=9 ∧ R u L 4=9 ∧ G 4=9 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=0 ∧
      backCarry u L 3=1 ∧ backCarry (T u L) L 3=0 ∧ backCarry (R u L) L 3=1 ∧
      carry u 4=1 ∧ carry (T u L) 4=0 ∧ carry (R u L) 4=0 ∧
      backCarry u L 4=1 ∧ backCarry (T u L) L 4=1 ∧ backCarry (R u L) L 4=1 ∧
      carry u 5=1 ∧ carry (T u L) 5=0 ∧ carry (R u L) 5=0 ∧
      backCarry u L 5=0 ∧ backCarry (T u L) L 5=1 ∧ backCarry (R u L) L 5=1 ∧
      E 2=7 ∧ carry E 2=0 ∧ carry E 3=0 ∧ carry E 4=0 ∧ carry E 5=0 ∧
      backCarry E ell 3=0 ∧
      carry G 3=1 ∧ carry G 4=1 ∧ carry G 5=1 ∧
      ((E 3=6 ∧ E 4=9 ∧
        backCarry G W 3=0 ∧ backCarry G W 4=0 ∧ backCarry G W 5=0 ∧
        backCarry E ell 4=1 ∧ backCarry E ell 5=1) ∨
       (E 3=7 ∧ E 4=0 ∧
        backCarry G W 3=1 ∧ backCarry G W 4=1 ∧ backCarry G W 5=1 ∧
        backCarry E ell 4=0 ∧ backCarry E ell 5≤1)) := by
  have hParent := global_not_nine_three_nongrowing_zero_eleven_fourth_profile
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGSixteen
  have hCoefficients := hParent.1
  have hZeroParent := hCoefficients.1
  have hBase := hZeroParent.2 p L hHistory hEleven hcU hcT hcR hZero
  have hSets := hCoefficients.2 p L hHistory hEleven hcU hcT hcR hZero
  have hUEleven : columnSum p L 2=11 := by
    rcases hBase.2 with hTen | hEleven2
    · exact False.elim (sixteen_ten_set_conflict (columnSum g W 2)
        (hSets.1 hTen) hGSixteen)
    · exact hEleven2
  have hIncomingOld := (hParent.2 p L hHistory hEleven hcU hcT hcR hZero hUEleven).1
  have hHeads := hZeroParent.1.1.1
  rw [hEleven,hZero] at hHeads
  obtain ⟨hE0,hE1⟩ := scalar_head_zero
    (columnSum e ell 0) (columnSum e ell 1) (columnSum d ell 0) hHeads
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
  have hL6 : 6≤L := Nat.le_trans (by decide : 6≤29) hL
  have hI1 : 1<L := sixteen_index L 1 hL6 (by decide)
  have hI2 : 2<L := sixteen_index L 2 hL6 (by decide)
  have hI4 : 4<L := sixteen_index L 4 hL6 (by decide)
  have hI5 : 5<L := sixteen_index L 5 hL6 (by decide)
  have hQSixteen : Q u L 2=16 := (hQMap 2 hI2).trans hGSixteen
  rw [hQSixteen] at hThird
  obtain ⟨hT2,hR2,hUB3,hTB3,hRB3⟩ := sixteen_third_forced
    (T u L 2) (R u L 2) (carry u (L-3))
    (carry (T u L) (L-3)) (carry (R u L) (L-3)) hThird
  change backCarry u L 3=1 at hUB3
  change backCarry (T u L) L 3=0 at hTB3
  change backCarry (R u L) L 3=1 at hRB3
  have hTLow3 : carry (T u L) 3=0 := by
    change (T u L 2+carry (T u L) 2)/10=0
    rw [hT2,hTLow2]
    rfl
  have hRLow3 : carry (R u L) 3=0 := by
    change (R u L 2+carry (R u L) 2)/10=0
    rw [hR2,hRLow2]
    rfl
  subst W
  let G := columnSum g L
  let E := columnSum e ell
  change G 0=11 at hEleven
  change G 1=0 at hZero
  change G 2=16 at hGSixteen
  change E 0=2 at hE0
  change E 1=2 at hE1
  rcases hK3 with ⟨_hFinal,_hLow,hg,hgrow,_hLater,hfull,_hNotNine⟩
  change carry G L=1 at hgrow
  have hG : Admissible L G :=
    NormalizationBridge.canonical_admissible _ _ _ hg
  have hProfile := hfull.previous.original.entry.full.profiled
  have hE : Admissible ell E :=
    NormalizationBridge.canonical_admissible _ _ _ hProfile.run.start
  have hEll : L+1=ell := hfull.previous.original.entry.incoming_width
  have hEll6 : 6≤ell := by
    rw [←hEll]
    exact Nat.le_trans hL6 (Nat.le_succ L)
  have hEI2 : 2<ell := sixteen_index ell 2 hEll6 (by decide)
  have hEI3 : 3<ell := sixteen_index ell 3 hEll6 (by decide)
  have hEI4 : 4<ell := sixteen_index ell 4 hEll6 (by decide)
  have hEG : ∀ i, i<ell → nextColumns G L i=E i :=
    hfull.previous.original.entry.incoming_columns
  have hGuardAt (i : Nat) (hi : i<ell) :
      DoubleLowGuard (E i) (carry E i+backCarry E ell (i+1))
        (carry (nextColumns E ell) i+backCarry (nextColumns E ell) ell (i+1)) := by
    have h := (hProfile.three (by rfl) i hi).1
    simpa only [backCarry,sixteen_back_index] using h
  have hGL1 : carry G 1=1 := by
    change (G 0+carry G 0)/10=1
    rw [hEleven]
    rfl
  have hGL2 : carry G 2=0 := by
    change (G 1+carry G 1)/10=0
    rw [hZero,hGL1]
    rfl
  have hGL3 : carry G 3=1 := by
    change (G 2+carry G 2)/10=1
    rw [hGSixteen,hGL2]
    rfl
  have hEL1 : carry E 1=0 := by
    change (E 0+carry E 0)/10=0
    rw [hE0]
    rfl
  have hEL2 : carry E 2=0 := by
    change (E 1+carry E 1)/10=0
    rw [hE1,hEL1]
    rfl
  have hGB1Rec := sixteen_back_rec G L 1 hG hI1
  rw [hZero] at hGB1Rec
  have hGB1 : backCarry G L 1=0 :=
    sixteen_back_zero _ _ (backCarry_bounded G L 2 hG.2.2.1) hGB1Rec
  have hGB2Rec := sixteen_back_rec G L 2 hG hI2
  rw [hGSixteen] at hGB2Rec
  have hGB2 : backCarry G L 2=1 := hGB2Rec.trans
    (sixteen_high_back 16 (backCarry G L 3) ⟨by decide,by decide⟩
      (backCarry_bounded G L 3 hG.2.2.1))
  have hGrow2 := growing_balance G L 2 hG (by decide) hI2 hgrow
  rw [hEG 2 hEI2,hGL3,hGB1,hGSixteen,hZero,hGL2,hGB2] at hGrow2
  have hE2 : E 2=7 := sixteen_e_two (E 2) (by simpa only [Nat.zero_add,Nat.add_zero] using hGrow2)
  have hGuard2 := hGuardAt 2 hEI2
  rw [hE2,hEL2] at hGuard2
  have hEB3 : backCarry E ell 3=0 := by
    simpa only [Nat.zero_add] using sixteen_guard_seven _ _ hGuard2
  have hEL3 : carry E 3=0 := by
    change (E 2+carry E 2)/10=0
    rw [hE2,hEL2]
    rfl
  have hE3Window := sixteen_back_rec E ell 3 hE hEI3
  rw [hEB3] at hE3Window
  have hE3Upper := sixteen_zero_window _ _ hE3Window
  have hGuard3 := hGuardAt 3 hEI3
  rw [hEL3] at hGuard3
  simp only [Nat.zero_add] at hGuard3
  have hE3Eight : E 3≠8 := (hProfile.three (by rfl) 3 hEI3).2.2.2.1
  have hE3Nine := sixteen_guard_zero_no_nine _ _ _ hE3Window hGuard3
  have hGrow3 := growing_balance G L 3 hG (by decide) hI3 hgrow
  rw [hEG 3 hEI3,hGB2,hGSixteen,hGL3] at hGrow3
  have hG3Balance :
      E 3+10*(carry G 4+1)=G 3+16+1+backCarry G L 3 := hGrow3
  have hG3Low : carry G 4=(G 3+1)/10 := by
    change (G 3+carry G 3)/10=(G 3+1)/10
    rw [hGL3]
  have hG3Back := sixteen_back_rec G L 3 hG hI3
  have hG3Cases := sixteen_g_next (G 3) (E 3) (carry G 4)
    (backCarry G L 3) (backCarry G L 4) (hG.2.2.1 3 hI3)
    (backCarry_bounded G L 4 hG.2.2.1) hG3Low hG3Back hG3Balance
    hE3Upper hE3Eight hE3Nine
  have hG3Set : G 3=0 ∨ G 3=9 := by
    rcases hG3Cases with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1

  have hU3Window := sixteen_back_rec u L 3 hu hI3
  have hT3Window := sixteen_back_rec (T u L) L 3 hT hI3
  have hR3Window := sixteen_back_rec (R u L) L 3 hR hI3
  rw [hUB3] at hU3Window
  rw [hTB3] at hT3Window
  rw [hRB3] at hR3Window
  have hUEmit3 := sixteen_emission u L 3 hu hI3 hcU
  have hTEmit3 := sixteen_emission (T u L) L 3 hT hI3 hcT
  have hREmit3 := sixteen_emission (R u L) L 3 hR hI3 hcR
  change T u L 3=(u 3+carry u 3)%10+(u 3+backCarry u L 4)%10 at hUEmit3
  change R u L 3=(T u L 3+carry (T u L) 3)%10+
    (T u L 3+backCarry (T u L) L 4)%10 at hTEmit3
  change Q u L 3=(R u L 3+carry (R u L) 3)%10+
    (R u L 3+backCarry (R u L) L 4)%10 at hREmit3
  rw [hULow3] at hUEmit3
  rw [hTLow3,Nat.add_zero] at hTEmit3
  rw [hRLow3,Nat.add_zero,hQMap 3 hI3] at hREmit3
  have hRows3 := sixteen_three_rows (u 3) (T u L 3) (R u L 3) (G 3)
    (backCarry u L 4) (backCarry (T u L) L 4) (backCarry (R u L) L 4)
    hIncomingOld.2 (hR.2.2.1 3 hI3)
    (backCarry_bounded u L 4 hu.2.2.1)
    (backCarry_bounded (T u L) L 4 hT.2.2.1)
    (backCarry_bounded (R u L) L 4 hR.2.2.1)
    hU3Window hT3Window hR3Window hUEmit3 hTEmit3 hREmit3 hG3Set

  obtain ⟨a,N,ha,hLower,_hUpperWidth⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-7)
  have ht : 110≤t := hCommon.1
  have hN6 : 6≤N := sixteen_incoming_width t N ht hLower
  have hIN3 : 3<N := sixteen_index N 3 hN6 (by decide)
  have hIN4 : 4<N := sixteen_index N 4 hN6 (by decide)
  have hIN5 : 5<N := sixteen_index N 5 hN6 (by decide)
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
  obtain ⟨hAGrow,hA2,hAL3⟩ := sixteen_incoming_start A N hA hN6
    ((hActualMap 0 hu.1).trans hU0)
    ((hActualMap 1 hI1).trans hU1)
    ((hActualMap 2 hI2).trans hUEleven)
  have hWidthA : N+1=L := by
    simpa only [nextWidth,hAGrow,Nat.one_ne_zero,if_false] using hNL

  have hKept3 : u 3=11 ∧ T u L 3=4 ∧ R u L 3=9 ∧ G 3=9 ∧
      backCarry u L 4=1 ∧ backCarry (T u L) L 4=1 ∧
      backCarry (R u L) L 4=1 := by
    rcases hRows3 with hZeroRow | hNineRow | hThirteenRow
    · obtain ⟨hUThree,hTThree,_hRThree,_hGThree,hUB4,hTB4,hRB4⟩ := hZeroRow
      have hMatch := physical_matched_growing_offset A N 3 5 7
        (backCarry A N 2) hA ⟨by decide,hIN3⟩ hAGrow
        hA2 hAL3 rfl ((hActualMap 3 hI3).trans hUThree) ⟨by decide,by decide⟩
      have hIn4 := growing_balance A N 4 hA (by decide) hIN4 hAGrow
      rw [hActualMap 4 hI4,hMatch.1,hMatch.2] at hIn4
      have hLow := (low_window A 4).1
      rw [hMatch.2] at hLow
      have hLower4 := sixteen_incoming_seven_lower (u 4) (A 4)
        (carry A 5) (backCarry A N 3) (backCarry A N 4)
        (backCarry_bounded A N 3 hA.2.2.1) hLow hIn4
      have hUL4 : carry u 4=1 := by
        change (u 3+carry u 3)/10=1
        rw [hUThree,hULow3]
        rfl
      have hTL4 : carry (T u L) 4=0 := by
        change (T u L 3+carry (T u L) 3)/10=0
        rw [hTThree,hTLow3]
        rfl
      have hUW := sixteen_back_rec u L 4 hu hI4
      have hTW := sixteen_back_rec (T u L) L 4 hT hI4
      have hRW := sixteen_back_rec (R u L) L 4 hR hI4
      rw [hUB4] at hUW
      rw [hTB4] at hTW
      rw [hRB4] at hRW
      have hUE := sixteen_emission u L 4 hu hI4 hcU
      have hTE := sixteen_emission (T u L) L 4 hT hI4 hcT
      change T u L 4=(u 4+carry u 4)%10+(u 4+backCarry u L 5)%10 at hUE
      change R u L 4=(T u L 4+carry (T u L) 4)%10+
        (T u L 4+backCarry (T u L) L 5)%10 at hTE
      rw [hUL4] at hUE
      rw [hTL4,Nat.add_zero] at hTE
      have hSmall := eleven_three_windows_small (u 4) (T u L 4) (R u L 4)
        (backCarry u L 5) (backCarry (T u L) L 5) (backCarry (R u L) L 5)
        hUW.symm hTW.symm hRW.symm hUE hTE
      exact False.elim (sixteen_bounds_conflict (u 4) hLower4 hSmall)
    · exact hNineRow
    · obtain ⟨hUThree,hTThree,hRThree,hGThree,hUB4,hTB4,_hRB4⟩ := hThirteenRow
      have hMatch := physical_matched_growing_offset A N 3 5 8
        (backCarry A N 2) hA ⟨by decide,hIN3⟩ hAGrow
        hA2 hAL3 rfl ((hActualMap 3 hI3).trans hUThree) ⟨by decide,by decide⟩
      have hIn4 := growing_balance A N 4 hA (by decide) hIN4 hAGrow
      rw [hActualMap 4 hI4,hMatch.1,hMatch.2] at hIn4
      have hLow := (low_window A 4).1
      rw [hMatch.2] at hLow
      have hLower4 := sixteen_incoming_eight_lower (u 4) (A 4)
        (carry A 5) (backCarry A N 3) (backCarry A N 4)
        (backCarry_bounded A N 3 hA.2.2.1) hLow hIn4
      have hUL4 : carry u 4=1 := by
        change (u 3+carry u 3)/10=1
        rw [hUThree,hULow3]
        rfl
      have hTL4 : carry (T u L) 4=0 := by
        change (T u L 3+carry (T u L) 3)/10=0
        rw [hTThree,hTLow3]
        rfl
      have hRL4 : carry (R u L) 4=1 := by
        change (R u L 3+carry (R u L) 3)/10=1
        rw [hRThree,hRLow3]
        rfl
      have hUW := sixteen_back_rec u L 4 hu hI4
      have hTW := sixteen_back_rec (T u L) L 4 hT hI4
      rw [hUB4] at hUW
      rw [hTB4] at hTW
      have hUE := sixteen_emission u L 4 hu hI4 hcU
      have hTE := sixteen_emission (T u L) L 4 hT hI4 hcT
      have hRE := sixteen_emission (R u L) L 4 hR hI4 hcR
      change T u L 4=(u 4+carry u 4)%10+(u 4+backCarry u L 5)%10 at hUE
      change R u L 4=(T u L 4+carry (T u L) 4)%10+
        (T u L 4+backCarry (T u L) L 5)%10 at hTE
      change Q u L 4=(R u L 4+carry (R u L) 4)%10+
        (R u L 4+backCarry (R u L) L 5)%10 at hRE
      rw [hUL4] at hUE
      rw [hTL4,Nat.add_zero] at hTE
      rw [hRL4,hQMap 4 hI4] at hRE
      obtain ⟨_hUFour,hTFour,_hUB5⟩ := sixteen_thirteen_u
        (u 4) (T u L 4) (backCarry u L 5) hLower4
        (backCarry_bounded u L 5 hu.2.2.1) hUW
        (sixteen_zero_window _ _ hTW) hUE
      rw [hTFour] at hTW hTE
      obtain ⟨hRFour,_hTB5⟩ := sixteen_thirteen_r (R u L 4)
        (backCarry (T u L) L 5) (hR.2.2.1 4 hI4)
        (backCarry_bounded (T u L) L 5 hT.2.2.1) hTW hTE
      rw [hRFour] at hRE
      have hGFour := sixteen_thirteen_g (G 4) (backCarry (R u L) L 5)
        (backCarry_bounded (R u L) L 5 hR.2.2.1) hRE
      have hGB4Rec := sixteen_back_rec G L 4 hG hI4
      have hGB4 : backCarry G L 4=1 := hGB4Rec.trans
        (sixteen_high_back (G 4) (backCarry G L 5)
          ⟨Nat.le_trans (by decide : 10≤17) hGFour.1,hGFour.2⟩
          (backCarry_bounded G L 5 hG.2.2.1))
      have hGB3 : backCarry G L 3=1 := by
        simpa only [hGThree,hGB4] using hG3Back
      have hEThree := sixteen_e_nine (G 3) (E 3) (backCarry G L 3) hG3Cases hGThree
      rw [hGB3] at hEThree
      have hGd3 := hGuard3
      rw [hEThree] at hGd3
      have hEB4 : backCarry E ell 4=0 := sixteen_guard_seven _ _ hGd3
      have hGL4 : carry G 4=1 := by
        simpa only [hGThree] using hG3Low
      have hGL5 : carry G 5=1 := by
        change (G 4+carry G 4)/10=1
        rw [hGL4]
        exact sixteen_high_back (G 4) 1
          ⟨Nat.le_trans (by decide : 10≤17) hGFour.1,hGFour.2⟩ (by decide)
      have hGrow4 := growing_balance G L 4 hG (by decide) hI4 hgrow
      rw [hEG 4 hEI4,hGL5,hGB3,hGThree,hGL4,hGB4] at hGrow4
      have hE4Lower : 8≤E 4 := sixteen_high_e (E 4) (G 4) hGFour.1
        hGrow4
      have hEL4 : carry E 4=0 := by
        change (E 3+carry E 3)/10=0
        rw [hEThree,hEL3]
        rfl
      have hE4Window := sixteen_back_rec E ell 4 hE hEI4
      rw [hEB4] at hE4Window
      have hGuard4 := hGuardAt 4 hEI4
      rw [hEL4] at hGuard4
      simp only [Nat.zero_add] at hGuard4
      have hE4Eight : E 4≠8 := (hProfile.three (by rfl) 4 hEI4).2.2.2.1
      have hE4Upper := sixteen_guard_zero_upper _ _ _ hE4Window hE4Eight hGuard4
      exact False.elim (sixteen_e_conflict (E 4) hE4Lower hE4Upper)
  obtain ⟨hU3,hT3,hR3,hG3,hUB4,hTB4,hRB4⟩ := hKept3

  have hUL4 : carry u 4=1 := by
    change (u 3+carry u 3)/10=1
    rw [hU3,hULow3]
    rfl
  have hTL4 : carry (T u L) 4=0 := by
    change (T u L 3+carry (T u L) 3)/10=0
    rw [hT3,hTLow3]
    rfl
  have hRL4 : carry (R u L) 4=0 := by
    change (R u L 3+carry (R u L) 3)/10=0
    rw [hR3,hRLow3]
    rfl
  have hMatchSix := physical_matched_growing_offset A N 3 5 6
    (backCarry A N 2) hA ⟨by decide,hIN3⟩ hAGrow
    hA2 hAL3 rfl ((hActualMap 3 hI3).trans hU3) ⟨by decide,by decide⟩
  have hIn4 := growing_balance A N 4 hA (by decide) hIN4 hAGrow
  rw [hActualMap 4 hI4,hMatchSix.1,hMatchSix.2] at hIn4
  have hHigh := (low_window A 4).2
  rw [hMatchSix.2] at hHigh
  have hU4Upper := sixteen_incoming_six_upper (u 4) (A 4)
    (carry A 5) (backCarry A N 3) (backCarry A N 4)
    (backCarry_bounded A N 4 hA.2.2.1) hHigh hIn4
  have hU4Window := sixteen_back_rec u L 4 hu hI4
  have hT4Window := sixteen_back_rec (T u L) L 4 hT hI4
  have hR4Window := sixteen_back_rec (R u L) L 4 hR hI4
  rw [hUB4] at hU4Window
  rw [hTB4] at hT4Window
  rw [hRB4] at hR4Window
  have hR4Lower := sixteen_one_window (R u L 4) (backCarry (R u L) L 5)
    (backCarry_bounded (R u L) L 5 hR.2.2.1) hR4Window
  have hUEmit4 := sixteen_emission u L 4 hu hI4 hcU
  have hTEmit4 := sixteen_emission (T u L) L 4 hT hI4 hcT
  change T u L 4=(u 4+carry u 4)%10+(u 4+backCarry u L 5)%10 at hUEmit4
  change R u L 4=(T u L 4+carry (T u L) 4)%10+
    (T u L 4+backCarry (T u L) L 5)%10 at hTEmit4
  rw [hUL4] at hUEmit4
  rw [hTL4,Nat.add_zero] at hTEmit4
  have hNextRows := sixteen_next_rows (u 4) (T u L 4) (R u L 4)
    (backCarry u L 5) (backCarry (T u L) L 5) hU4Upper
    (backCarry_bounded u L 5 hu.2.2.1)
    (backCarry_bounded (T u L) L 5 hT.2.2.1) hR4Lower
    hU4Window hT4Window hUEmit4 hTEmit4
  have hKept4 : u 4=14 ∧ T u L 4=9 ∧ R u L 4=9 ∧
      backCarry u L 5=0 ∧ backCarry (T u L) L 5=1 := by
    rcases hNextRows with hFourteen | hSixteen
    · exact hFourteen
    · obtain ⟨hUFour,_hTFour,_hRFour,hUB5,hTB5⟩ := hSixteen
      have hInSixteen := hIn4
      rw [hUFour] at hInSixteen
      have hALow : carry A 5=(A 4+backCarry A N 3)/10 := by
        change (A 4+carry A 4)/10=(A 4+backCarry A N 3)/10
        rw [hMatchSix.2]
      have hABack := sixteen_back_rec A N 4 hA hIN4
      obtain ⟨hA4,hAL5,_hAB3,hAB4,hAB5⟩ := sixteen_incoming_sixteen
        (A 4) (carry A 5) (backCarry A N 3)
        (backCarry A N 4) (backCarry A N 5)
        (hA.2.2.1 4 hIN4) (backCarry_bounded A N 3 hA.2.2.1)
        (backCarry_bounded A N 4 hA.2.2.1)
        (backCarry_bounded A N 5 hA.2.2.1) hALow hABack hInSixteen
      have hIn5 := growing_balance A N 5 hA (by decide) hIN5 hAGrow
      rw [hActualMap 5 hI5,hA4,hAL5,hAB4,hAB5] at hIn5
      have hHigh5 := (low_window A 5).2
      rw [hAL5,Nat.add_zero] at hHigh5
      have hU5Upper := sixteen_incoming_nine_upper (u 5) (A 5) (carry A 6)
        hHigh5 (by simpa only [Nat.add_zero] using hIn5)
      have hUL5 : carry u 5=1 := by
        change (u 4+carry u 4)/10=1
        rw [hUFour,hUL4]
        rfl
      have hUW := sixteen_back_rec u L 5 hu hI5
      have hTW := sixteen_back_rec (T u L) L 5 hT hI5
      rw [hUB5] at hUW
      rw [hTB5] at hTW
      have hT5Lower := sixteen_one_window (T u L 5) (backCarry (T u L) L 6)
        (backCarry_bounded (T u L) L 6 hT.2.2.1) hTW
      have hUE := sixteen_emission u L 5 hu hI5 hcU
      change T u L 5=(u 5+carry u 5)%10+(u 5+backCarry u L 6)%10 at hUE
      rw [hUL5] at hUE
      exact False.elim (sixteen_next_conflict (u 5) (T u L 5)
        (backCarry u L 6) hU5Upper hT5Lower
        (backCarry_bounded u L 6 hu.2.2.1) hUW hUE)
  obtain ⟨hU4,hT4,hR4,hUB5,hTB5⟩ := hKept4

  have hRB5 : backCarry (R u L) L 5=1 :=
    sixteen_nine_back _ (backCarry_bounded (R u L) L 5 hR.2.2.1)
      (by simpa only [hR4] using hR4Window)
  have hG4 : G 4=9 := by
    have he := sixteen_emission (R u L) L 4 hR hI4 hcR
    change Q u L 4=(R u L 4+carry (R u L) 4)%10+
      (R u L 4+backCarry (R u L) L 5)%10 at he
    rw [hQMap 4 hI4,hR4,hRL4,hRB5] at he
    exact he
  have hUL5 : carry u 5=1 := by
    change (u 4+carry u 4)/10=1
    rw [hU4,hUL4]
    rfl
  have hTL5 : carry (T u L) 5=0 := by
    change (T u L 4+carry (T u L) 4)/10=0
    rw [hT4,hTL4]
    rfl
  have hRL5 : carry (R u L) 5=0 := by
    change (R u L 4+carry (R u L) 4)/10=0
    rw [hR4,hRL4]
    rfl
  have hMatchEight := physical_matched_growing_offset A N 4 6 8
    (backCarry A N 3) hA ⟨by decide,hIN4⟩ hAGrow
    hMatchSix.1 hMatchSix.2 rfl ((hActualMap 4 hI4).trans hU4)
    ⟨by decide,by decide⟩
  have hGL4 : carry G 4=1 := by
    simpa only [hG3] using hG3Low
  have hGL5 : carry G 5=1 := by
    change (G 4+carry G 4)/10=1
    rw [hG4,hGL4]
    rfl
  have hGB34 : backCarry G L 3=backCarry G L 4 :=
    sixteen_nine_equal _ _ (backCarry_bounded G L 4 hG.2.2.1)
      (by simpa only [hG3] using hG3Back)
  have hGB45 : backCarry G L 4=backCarry G L 5 :=
    sixteen_nine_equal _ _ (backCarry_bounded G L 5 hG.2.2.1)
      (by simpa only [hG4] using sixteen_back_rec G L 4 hG hI4)
  have hE3Relation := sixteen_e_nine (G 3) (E 3) (backCarry G L 3) hG3Cases hG3
  have hGrow4 := growing_balance G L 4 hG (by decide) hI4 hgrow
  rw [hEG 4 hEI4,hGL5,hG4,hG3,hGL4,←hGB34] at hGrow4
  have hPhases := sixteen_e_phases (E 3) (E 4) (backCarry G L 3)
    (backCarry_bounded G L 3 hG.2.2.1) hE3Relation hGrow4
  have hEL4 : carry E 4=0 := by
    change (E 3+carry E 3)/10=0
    rw [hEL3,Nat.add_zero]
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le hE3Upper)
  have hE4Small : E 4≤9 := by
    rcases hPhases with h | h
    · rw [h.2.2]
      exact Nat.le_refl 9
    · rw [h.2.2]
      exact Nat.zero_le 9
  have hEL5 : carry E 5=0 := by
    change (E 4+carry E 4)/10=0
    rw [hEL4,Nat.add_zero]
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le hE4Small)
  have hEPhases :
      (E 3=6 ∧ E 4=9 ∧ backCarry G L 3=0 ∧ backCarry G L 4=0 ∧
        backCarry G L 5=0 ∧ backCarry E ell 4=1 ∧ backCarry E ell 5=1) ∨
      (E 3=7 ∧ E 4=0 ∧ backCarry G L 3=1 ∧ backCarry G L 4=1 ∧
        backCarry G L 5=1 ∧ backCarry E ell 4=0 ∧ backCarry E ell 5≤1) := by
    rcases hPhases with hZeroPhase | hOnePhase
    · obtain ⟨hB3,hEThree,hEFour⟩ := hZeroPhase
      have hB4 := hGB34.symm.trans hB3
      have hB5 := hGB45.symm.trans hB4
      have hGd4 := hGuardAt 4 hEI4
      rw [hEFour,hEL4,Nat.zero_add] at hGd4
      have hEB5 := sixteen_guard_nine_one _ _
        (backCarry_bounded E ell 5 hE.2.2.1) hGd4
      have hEB4 : backCarry E ell 4=1 := by
        simpa only [hEFour,hEB5] using sixteen_back_rec E ell 4 hE hEI4
      exact Or.inl ⟨hEThree,hEFour,hB3,hB4,hB5,hEB4,hEB5⟩
    · obtain ⟨hB3,hEThree,hEFour⟩ := hOnePhase
      have hB4 := hGB34.symm.trans hB3
      have hB5 := hGB45.symm.trans hB4
      have hGd3 := hGuard3
      rw [hEThree] at hGd3
      have hEB4 := sixteen_guard_seven _ _ hGd3
      exact Or.inr ⟨hEThree,hEFour,hB3,hB4,hB5,hEB4,
        backCarry_bounded E ell 5 hE.2.2.1⟩
  exact ⟨a,N,ha,hWidthA,hAGrow,hActualMap,hA2,hAL3,hMatchSix.1,hMatchSix.2,
    hMatchEight.1,hMatchEight.2,hUEleven,hT2,hR2,hU3,hT3,hR3,hG3,hU4,hT4,hR4,hG4,
    hULow3,hTLow3,hRLow3,hUB3,hTB3,hRB3,hUL4,hTL4,hRL4,hUB4,hTB4,hRB4,
    hUL5,hTL5,hRL5,hUB5,hTB5,hRB5,hE2,hEL2,hEL3,hEL4,hEL5,hEB3,hGL3,hGL4,hGL5,hEPhases⟩

#print axioms global_not_nine_three_nongrowing_zero_sixteen_continuation
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenContinuation
