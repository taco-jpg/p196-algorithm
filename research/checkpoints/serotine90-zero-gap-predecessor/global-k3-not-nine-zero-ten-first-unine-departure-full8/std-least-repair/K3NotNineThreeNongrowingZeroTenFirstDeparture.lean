import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourthProfile
import P196.Direct196Nongrowth.IncomingOneSevenTenFourteenFifthUpper

/-! SOURCE_ONLY_UNCOMPILED.
The original8 zero/ten branch retains its whole fourth-profile parent.
The first U departure after index3 is finite by the SAME symmetric U1=7.
Both incoming A ports and the coupled U/T/R/G ports are propagated through
the literal nine interval. Existing E guards are attached at the departure.
No departure row is asserted to be contradictory. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourthProfile
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Direct196Nongrowth.IncomingOneSevenTenFourteenFifthUpper

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Necessary coupled departure rows. The final reflected R bit stays
explicit; the later E exclusions are separate conclusions. -/
def ZeroTenDepartureRows (x y z w h k n : Nat) : Prop :=
  (x=4 ∧ y=9 ∧ z=9 ∧ w=9 ∧ h=0 ∧ k=1 ∧ n=1) ∨
  (x=6 ∧ y=14 ∧ z=9 ∧ w=9 ∧ h=1 ∧ k=1 ∧ n=1) ∨
  (x=7 ∧ y=15 ∧ z=10 ∧ w=n ∧ h=0 ∧ k=0) ∨
  (x=7 ∧ y=15 ∧ z=11 ∧ w=n+2 ∧ h=0 ∧ k=1) ∨
  (x=7 ∧ y=16 ∧ z=12 ∧ w=n+4 ∧ h=1 ∧ k=0) ∨
  (x=7 ∧ y=16 ∧ z=13 ∧ w=n+6 ∧ h=1 ∧ k=1) ∨
  (x=8 ∧ y=17 ∧ z=14 ∧ w=n+8 ∧ h=0 ∧ k=0) ∨
  (x=8 ∧ y=17 ∧ z=15 ∧ w=n+10 ∧ h=0 ∧ k=1) ∨
  (x=8 ∧ y=18 ∧ z=16 ∧ w=n+12 ∧ h=1 ∧ k=0) ∨
  (x=8 ∧ y=18 ∧ z=17 ∧ w=n+14 ∧ h=1 ∧ k=1)

/-- Exact growing G-to-E departure alternatives; both coefficient-nine
reflected phases are retained. -/
def ZeroTenGrowingExit (g e c b : Nat) : Prop :=
  (g≤8 ∧ e=g+10 ∧ c=0 ∧ b=0) ∨
  (g=9 ∧ c=1 ∧ ((b=0 ∧ e=9) ∨ (b=1 ∧ e=0))) ∨
  (10≤g ∧ e+9=g ∧ c=1 ∧ b=1)

private theorem exit_small_one_low (x c : Nat)
    (hx : x≤8) (he : c=(x+1)/10) : c=0 := by omega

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

private theorem fourth_index_three (N : Nat) (hN : 4≤N) : 3<N := by
  omega

private theorem fourth_incoming_width (t N : Nat)
    (ht : 110≤t) (hWidth : t-7+11≤4*N) : 4≤N := by
  omega

private theorem fourth_predecessor_clock (t : Nat)
    (ht : 110≤t) : t-7+1=t-6 := by
  omega

private theorem scalar_head_zero (x z y : Nat)
    (hs : HeadCases 11 0 x z y) : x=2 ∧ z=2 := by
  unfold HeadCases at hs
  omega

private theorem exit_window (digit c value : Nat)
    (hd : digit≤9) (he : digit+10*c=value) :
    10*c≤value ∧ value≤9+10*c := by omega

private theorem exit_low_window (q : Nat→Nat) (i : Nat) :
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤9+10*carry q (i+1) := by
  exact exit_window (output q i) (carry q (i+1)) (q i+carry q i)
    (output_bounded q i) (column_equation q i)

private theorem exit_back_window (q : Nat→Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤9+10*backCarry q L i := by
  exact exit_window (backOutput q L i) (backCarry q L i)
    (q i+backCarry q L (i+1)) (output_bounded q (L-1-i))
    (back_column_equation q L i ha.2.2.2.1 hi)

private theorem exit_back_index (L i : Nat) : L-1-i=L-(i+1) := by omega

private theorem exit_growing_balance (q : Nat→Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1)) =
    q i+q (i-1)+carry q i+backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have hind : L-i+1=L-(i-1) := by omega
  rw [hind] at he
  exact he

private theorem exit_nine_forward (l c : Nat)
    (hl : l≤1) (he : c=(9+l)/10) : c=l := by omega

private theorem exit_nine_backward (b n : Nat)
    (hn : n≤1) (hLow : 10*b≤9+n) (hHigh : 9+n≤9+10*b) :
    b=n := by omega

private theorem exit_nine_emission (y l b : Nat)
    (hl : l≤1) (hb : b≤1)
    (he : y=(9+l)%10+(9+b)%10) :
    y+9*l+9*b=18 := by omega

private theorem exit_incoming_nine (a c : Nat)
    (ha : a≤18) (he : 9+10*(c+1)=a+9+0+1) :
    a=9 ∧ c=0 := by omega

private theorem exit_e_nine_bound (e b : Nat)
    (he : e+10*(1+b)=9+9+1+b) : e≤9 := by omega

private theorem exit_small_low (x c : Nat)
    (hx : x≤9) (he : c=(x+0)/10) : c=0 := by omega

private theorem exit_u_small (x n : Nat)
    (hn : n≤1) (hBack : (x+n)/10=0) (hNot : x≠9) : x≤8 := by omega

private theorem exit_incoming_departure (u a c n : Nat)
    (hu : u≤8) (ha : a≤18) (hn : n≤1)
    (hBack : 10≤a+n)
    (he : u+10*(c+1)=a+9+0+1) :
    a=u+10 ∧ c=1 := by omega

private theorem exit_first_linear (x y h : Nat)
    (hx : x≤8) (hh : h≤1)
    (he : y=(x+1)%10+(x+h)%10) : y=2*x+1+h := by omega

private theorem exit_reflected_lower (x h : Nat)
    (hh : h≤1) (he : (x+h)/10=1) : 9≤x := by omega

private theorem exit_middle_split (y z k : Nat)
    (hy : y≤18) (hk : k≤1) (hz : 9≤z)
    (hBack : (y+k)/10=1)
    (he : z=y%10+(y+k)%10) :
    (y=9 ∧ z=9 ∧ k=1) ∨
      (14≤y ∧ z+20=2*y+k) := by omega

private theorem exit_first_split (x y h : Nat)
    (hx : x≤8) (hh : h≤1)
    (he : y=2*x+1+h) (hy : y=9 ∨ 14≤y) :
    (x=4 ∧ y=9 ∧ h=0) ∨ (x=6 ∧ y=14 ∧ h=1) ∨
    (x=7 ∧ y=15+h) ∨ (x=8 ∧ y=17+h) := by omega

private theorem exit_fourteen_middle (z k : Nat)
    (hk : k≤1) (hz : 9≤z) (he : z+20=28+k) : z=9 ∧ k=1 := by omega

private theorem exit_last_nine (w n : Nat)
    (hn : n≤1) (hBack : (9+n)/10=1)
    (he : w=9%10+(9+n)%10) : w=9 ∧ n=1 := by omega

private theorem exit_last_linear (z w n : Nat)
    (hz : 10≤z) (hzUpper : z≤18) (hn : n≤1)
    (hBack : (z+n)/10=1)
    (he : w=z%10+(z+n)%10) : w+20=2*z+n := by omega

private theorem exit_fifteen_row (z w k n : Nat)
    (hk : k≤1) (he : z+20=30+k) (hw : w+20=2*z+n) :
    (z=10 ∧ w=n ∧ k=0) ∨ (z=11 ∧ w=n+2 ∧ k=1) := by omega

private theorem exit_sixteen_row (z w k n : Nat)
    (hk : k≤1) (he : z+20=32+k) (hw : w+20=2*z+n) :
    (z=12 ∧ w=n+4 ∧ k=0) ∨ (z=13 ∧ w=n+6 ∧ k=1) := by omega

private theorem exit_seventeen_row (z w k n : Nat)
    (hk : k≤1) (he : z+20=34+k) (hw : w+20=2*z+n) :
    (z=14 ∧ w=n+8 ∧ k=0) ∨ (z=15 ∧ w=n+10 ∧ k=1) := by omega

private theorem exit_eighteen_row (z w k n : Nat)
    (hk : k≤1) (he : z+20=36+k) (hw : w+20=2*z+n) :
    (z=16 ∧ w=n+12 ∧ k=0) ∨ (z=17 ∧ w=n+14 ∧ k=1) := by omega

private theorem exit_bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega

private theorem exit_middle_large (y z k : Nat)
    (hy : 15≤y) (he : z+20=2*y+k) : 10≤z := by omega

private theorem exit_growing_departure (g e c b n : Nat)
    (hg : g≤18) (hn : n≤1)
    (hc : c=(g+1)/10) (hb : b=(g+n)/10)
    (he : e+10*(c+b)=g+9+1+b) :
    (g≤8 ∧ e=g+10 ∧ c=0 ∧ b=0) ∨
    (g=9 ∧ c=1 ∧ ((b=0 ∧ e=9) ∨ (b=1 ∧ e=0))) ∨
    (10≤g ∧ e+9=g ∧ c=1 ∧ b=1) := by omega

private theorem exit_guarded_g_exclusions (g e : Nat)
    (hs : (g≤8 ∧ e=g+10) ∨ (g=9) ∨ (10≤g ∧ e+9=g))
    (h3 : e≠3) (h13 : e≠13) (h18 : e≠18) :
    g≠3 ∧ g≠8 ∧ g≠12 := by omega

private theorem exit_fixed_nine (z k : Nat)
    (hk : k≤1) (hBack : (9+k)/10=1)
    (he : z=9%10+(9+k)%10) : z=9 ∧ k=1 := by omega

private theorem exit_fixed_fourteen (z k : Nat)
    (hk : k≤1) (hz : 9≤z)
    (he : z=14%10+(14+k)%10) : z=9 ∧ k=1 := by omega

private theorem exit_large_middle (y z k : Nat)
    (hy : 15≤y) (hyUpper : y≤18) (hk : k≤1)
    (hBack : (y+k)/10=1) (he : z=y%10+(y+k)%10) :
    z+20=2*y+k ∧ 10≤z := by omega

private theorem exit_growth_from_one (a : Nat→Nat) (N : Nat)
    (ha : Admissible N a) (h0 : nextColumns a N 0=1) :
    carry a N=1 := by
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
  exact hGrow

private theorem exit_incoming_five (t N : Nat)
    (ht : 110≤t) (hLower : t-7+11≤4*N) : 5≤N := by omega

private theorem exit_e_second_bound (e : Nat)
    (he : e=1 ∨ e=2 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7) : e≤9 := by omega

private theorem exit_ten_back (n : Nat) (hn : n≤1) : (10+n)/10=1 := by omega

private theorem exit_e_base (e b : Nat)
    (hb : b≤1) (he : e+10*(1+1)=9+10+1+b) : e≤9 := by omega

private theorem exit_rooms (N L ell j : Nat)
    (hN : N+1=L) (hE : L+1=ell) (hj4 : 4≤j) (hjL : j≤L-2) :
    0<j ∧ j<N ∧ j<L ∧ j<ell := by omega

private theorem exit_three_room (L : Nat) (hL : 29≤L) : 3<L := by omega

private theorem exit_six_room (L : Nat) (hL : 29≤L) : 6≤L := by omega

private theorem exit_coupled_rows (x y z w h k n : Nat)
    (hx : x≤8) (hy : y≤18) (hz : z≤18)
    (hh : h≤1) (hk : k≤1) (hn : n≤1)
    (hTBack : (y+k)/10=1) (hRBack : (z+n)/10=1)
    (hU : y=(x+1)%10+(x+h)%10)
    (hT : z=y%10+(y+k)%10)
    (hR : w=z%10+(z+n)%10) :
    (x=4 ∨ x=6 ∨ x=7 ∨ x=8) ∧ ZeroTenDepartureRows x y z w h k n := by
  have hZLower := exit_reflected_lower z n hn hRBack
  have hLinear := exit_first_linear x y h hx hh hU
  have hMiddle := exit_middle_split y z k hy hk hZLower hTBack hT
  have hYCases : y=9 ∨ 14≤y := by
    rcases hMiddle with hNine | hLarge
    · exact Or.inl hNine.1
    · exact Or.inr hLarge.1
  have hFirst := exit_first_split x y h hx hh hLinear hYCases
  have hXCases : x=4 ∨ x=6 ∨ x=7 ∨ x=8 := by
    rcases hFirst with h4 | h6 | h7 | h8
    · exact Or.inl h4.1
    · exact Or.inr (Or.inl h6.1)
    · exact Or.inr (Or.inr (Or.inl h7.1))
    · exact Or.inr (Or.inr (Or.inr h8.1))
  refine ⟨hXCases,?_⟩
  unfold ZeroTenDepartureRows
  rcases hFirst with ⟨hx4,hy9,hh0⟩ | ⟨hx6,hy14,hh1⟩ |
    ⟨hx7,hy7⟩ | ⟨hx8,hy8⟩
  · obtain ⟨hz9,hk1⟩ := exit_fixed_nine z k hk
      (by simpa only [hy9] using hTBack)
      (by simpa only [hy9] using hT)
    obtain ⟨hw9,hn1⟩ := exit_last_nine w n hn
      (by simpa only [hz9] using hRBack)
      (by simpa only [hz9] using hR)
    exact Or.inl ⟨hx4,hy9,hz9,hw9,hh0,hk1,hn1⟩
  · obtain ⟨hz9,hk1⟩ := exit_fixed_fourteen z k hk hZLower
      (by simpa only [hy14] using hT)
    obtain ⟨hw9,hn1⟩ := exit_last_nine w n hn
      (by simpa only [hz9] using hRBack)
      (by simpa only [hz9] using hR)
    exact Or.inr (Or.inl ⟨hx6,hy14,hz9,hw9,hh1,hk1,hn1⟩)
  · rcases exit_bit_cases h hh with h0 | h1
    · have hY : y=15 := by simpa only [h0] using hy7
      have hZEquation := exit_large_middle y z k
        (by simpa only [hY] using (by decide : 15≤15)) hy hk hTBack hT
      have hWEquation := exit_last_linear z w n hZEquation.2 hz hn hRBack hR
      rcases exit_fifteen_row z w k n hk
        (by simpa only [hY] using hZEquation.1) hWEquation with hLeft | hRight
      · exact Or.inr (Or.inr (Or.inl ⟨hx7,hY,hLeft.1,hLeft.2.1,h0,hLeft.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx7,hY,hRight.1,hRight.2.1,h0,hRight.2.2⟩)))
    · have hY : y=16 := by simpa only [h1] using hy7
      have hZEquation := exit_large_middle y z k
        (by simpa only [hY] using (by decide : 15≤16)) hy hk hTBack hT
      have hWEquation := exit_last_linear z w n hZEquation.2 hz hn hRBack hR
      rcases exit_sixteen_row z w k n hk
        (by simpa only [hY] using hZEquation.1) hWEquation with hLeft | hRight
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx7,hY,hLeft.1,hLeft.2.1,h1,hLeft.2.2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx7,hY,hRight.1,hRight.2.1,h1,hRight.2.2⟩)))))
  · rcases exit_bit_cases h hh with h0 | h1
    · have hY : y=17 := by simpa only [h0] using hy8
      have hZEquation := exit_large_middle y z k
        (by simpa only [hY] using (by decide : 15≤17)) hy hk hTBack hT
      have hWEquation := exit_last_linear z w n hZEquation.2 hz hn hRBack hR
      rcases exit_seventeen_row z w k n hk
        (by simpa only [hY] using hZEquation.1) hWEquation with hLeft | hRight
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx8,hY,hLeft.1,hLeft.2.1,h0,hLeft.2.2⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx8,hY,hRight.1,hRight.2.1,h0,hRight.2.2⟩)))))))
    · have hY : y=18 := by simpa only [h1] using hy8
      have hZEquation := exit_large_middle y z k
        (by simpa only [hY] using (by decide : 15≤18)) hy hk hTBack hT
      have hWEquation := exit_last_linear z w n hZEquation.2 hz hn hRBack hR
      rcases exit_eighteen_row z w k n hk
        (by simpa only [hY] using hZEquation.1) hWEquation with hLeft | hRight
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx8,hY,hLeft.1,hLeft.2.1,h1,hLeft.2.2⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hx8,hY,hRight.1,hRight.2.1,h1,hRight.2.2⟩)))))))))

private def JointInlet (a u g e : Nat→Nat) (N L i : Nat) : Prop :=
  a (i-1)=9 ∧ carry a i=0 ∧
  backCarry a N (i-1)=1 ∧ backCarry a N i=1 ∧
  carry u i=1 ∧ backCarry u L i=0 ∧
  carry (T u L) i=0 ∧ backCarry (T u L) L i=1 ∧
  carry (R u L) i=0 ∧ backCarry (R u L) L i=1 ∧
  g (i-1)=9 ∧ carry g i=1 ∧ carry e i=0

private theorem advance_joint_inlet
    (a u g e : Nat→Nat) (N L ell i : Nat)
    (ha : Admissible N a) (hu : Admissible L u)
    (hT : Admissible L (T u L)) (hR : Admissible L (R u L))
    (hG : Admissible L g)
    (hGrowA : carry a N=1) (hGrowG : carry g L=1)
    (hcU : carry u L=0) (hcT : carry (T u L) L=0)
    (hcR : carry (R u L) L=0)
    (hMapA : ∀ k, k<L → nextColumns a N k=u k)
    (hMapG : ∀ k, k<L → Q u L k=g k)
    (hMapE : ∀ k, k<ell → nextColumns g L k=e k)
    (hi0 : 0<i) (hiA : i<N) (hi : i<L) (hiE : i<ell)
    (hIn : JointInlet a u g e N L i) (hNine : u i=9) :
    JointInlet a u g e N L (i+1) ∧
      T u L i=9 ∧ R u L i=9 ∧ g i=9 ∧ a i=9 ∧ e i≤9 := by
  rcases hIn with ⟨hAPrev,hALow,hABPrev,hAB,hUL,hUB,hTL,hTB,
    hRL,hRB,hGPrev,hGL,hEL⟩
  have hUNext : carry u (i+1)=1 := by
    change (u i+carry u i)/10=1
    rw [hNine,hUL]
    rfl
  have hUW := exit_back_window u L i hu hi
  rw [hNine,hUB] at hUW
  have hUBNext : backCarry u L (i+1)=0 :=
    (exit_nine_backward 0 (backCarry u L (i+1))
      (backCarry_bounded u L (i+1) hu.2.2.1) hUW.1 hUW.2).symm
  have hTNine : T u L i=9 := by
    have he := folded_emission_no_overflow u L i hi hu.2.2.2.1 hcU
    rw [exit_back_index L i] at he
    change T u L i=(u i+carry u i)%10+
      (u i+backCarry u L (i+1))%10 at he
    rw [hNine,hUL,hUBNext] at he
    exact he
  have hTNext : carry (T u L) (i+1)=0 := by
    change ((T u L) i+carry (T u L) i)/10=0
    rw [hTNine,hTL]
    rfl
  have hTW := exit_back_window (T u L) L i hT hi
  rw [hTNine,hTB] at hTW
  have hTBNext : backCarry (T u L) L (i+1)=1 :=
    (exit_nine_backward 1 (backCarry (T u L) L (i+1))
      (backCarry_bounded (T u L) L (i+1) hT.2.2.1) hTW.1 hTW.2).symm
  have hRNine : R u L i=9 := by
    have he := folded_emission_no_overflow (T u L) L i hi hT.2.2.2.1 hcT
    rw [exit_back_index L i] at he
    change R u L i=((T u L) i+carry (T u L) i)%10+
      ((T u L) i+backCarry (T u L) L (i+1))%10 at he
    rw [hTNine,hTL,hTBNext] at he
    exact he
  have hRNext : carry (R u L) (i+1)=0 := by
    change ((R u L) i+carry (R u L) i)/10=0
    rw [hRNine,hRL]
    rfl
  have hRW := exit_back_window (R u L) L i hR hi
  rw [hRNine,hRB] at hRW
  have hRBNext : backCarry (R u L) L (i+1)=1 :=
    (exit_nine_backward 1 (backCarry (R u L) L (i+1))
      (backCarry_bounded (R u L) L (i+1) hR.2.2.1) hRW.1 hRW.2).symm
  have hGNine : g i=9 := by
    have he := folded_emission_no_overflow (R u L) L i hi hR.2.2.2.1 hcR
    rw [exit_back_index L i] at he
    change Q u L i=((R u L) i+carry (R u L) i)%10+
      ((R u L) i+backCarry (R u L) L (i+1))%10 at he
    rw [hMapG i hi,hRNine,hRL,hRBNext] at he
    exact he
  have hGNext : carry g (i+1)=1 := by
    change (g i+carry g i)/10=1
    rw [hGNine,hGL]
    rfl
  have hAEquation := exit_growing_balance a N i ha hi0 hiA hGrowA
  rw [hMapA i hi,hNine,hAPrev,hALow,hABPrev,hAB] at hAEquation
  obtain ⟨hANine,hANext⟩ := exit_incoming_nine (a i) (carry a (i+1))
    (ha.2.2.1 i hiA) hAEquation
  have hAW := exit_back_window a N i ha hiA
  rw [hANine,hAB] at hAW
  have hABNext : backCarry a N (i+1)=1 :=
    (exit_nine_backward 1 (backCarry a N (i+1))
      (backCarry_bounded a N (i+1) ha.2.2.1) hAW.1 hAW.2).symm
  have hPrevRoom : i-1<L := Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi
  have hPrevSuccessor : i-1+1=i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)
  have hGW := exit_back_window g L (i-1) hG hPrevRoom
  rw [hGPrev,hPrevSuccessor] at hGW
  have hGBackEqual : backCarry g L (i-1)=backCarry g L i :=
    exit_nine_backward (backCarry g L (i-1)) (backCarry g L i)
      (backCarry_bounded g L i hG.2.2.1) hGW.1 hGW.2
  have hEEquation := exit_growing_balance g L i hG hi0 hi hGrowG
  rw [hMapE i hiE,hGNine,hGPrev,hGL,hGNext,hGBackEqual] at hEEquation
  have hESmall : e i≤9 :=
    exit_e_nine_bound (e i) (backCarry g L i) hEEquation
  have hENext : carry e (i+1)=0 := by
    apply exit_small_low (e i) (carry e (i+1)) hESmall
    change (e i+carry e i)/10=(e i+0)/10
    rw [hEL]
  refine ⟨?_,hTNine,hRNine,hGNine,hANine,hESmall⟩
  refine ⟨?_,hANext,?_,hABNext,hUNext,hUBNext,hTNext,hTBNext,
    hRNext,hRBNext,?_,hGNext,hENext⟩
  · simpa only [Nat.add_sub_cancel] using hANine
  · simpa only [Nat.add_sub_cancel] using hAB
  · simpa only [Nat.add_sub_cancel] using hGNine

private theorem first_nine_departure (u : Nat→Nat) (L : Nat)
    (hu : Admissible L u) (hL : 6≤L) (hOne : u 1=7) :
    ∃ j, 4≤j ∧ j≤L-2 ∧ u j≠9 ∧
      ∀ k, 4≤k → k<j → u k=9 := by
  classical
  have hEnd : u (L-2)=7 := by
    have hs := hu.2.2.2.1 1 (by omega)
    have hi : L-1-1=L-2 := by omega
    rw [hi,hOne] at hs
    exact hs.symm
  have hExists : ∃ j, 4≤j ∧ j≤L-2 ∧ u j≠9 :=
    ⟨L-2,by omega,Nat.le_refl _,by omega⟩
  have hLeast : ∀ b, (4 ≤ b ∧ b ≤ L - 2 ∧ u b ≠ 9) →
      ∃ j, (4 ≤ j ∧ j ≤ L - 2 ∧ u j ≠ 9) ∧
        ∀ k, k < j → ¬ (4 ≤ k ∧ k ≤ L - 2 ∧ u k ≠ 9) := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb
      by_cases hEarlier : ∃ k, k < b ∧ (4 ≤ k ∧ k ≤ L - 2 ∧ u k ≠ 9)
      · obtain ⟨k, hkb, hk⟩ := hEarlier
        exact ih k hkb hk
      · refine ⟨b, hb, ?_⟩
        intro k hkb hk
        exact hEarlier ⟨k, hkb, hk⟩
  obtain ⟨b, hb⟩ := hExists
  obtain ⟨j, hj, hMinimal⟩ := hLeast b hb
  have hPrefix : ∀ k, 4 ≤ k → k < j → u k = 9 := by
    intro k hk hkj
    apply Classical.byContradiction
    intro hNot
    exact hMinimal k hkj ⟨hk, by omega, hNot⟩
  exact ⟨j,hj.1,hj.2.1,hj.2.2,hPrefix⟩

private theorem first_joint_departure
    (a u g e : Nat→Nat) (N L ell : Nat)
    (ha : Admissible N a) (hu : Admissible L u)
    (hT : Admissible L (T u L)) (hR : Admissible L (R u L))
    (hG : Admissible L g)
    (hNL : N+1=L) (hEll : L+1=ell) (hL : 6≤L)
    (hGrowA : carry a N=1) (hGrowG : carry g L=1)
    (hcU : carry u L=0) (hcT : carry (T u L) L=0)
    (hcR : carry (R u L) L=0)
    (hMapA : ∀ k, k<L → nextColumns a N k=u k)
    (hMapG : ∀ k, k<L → Q u L k=g k)
    (hMapE : ∀ k, k<ell → nextColumns g L k=e k)
    (hOne : u 1=7) (hInitial : JointInlet a u g e N L 4) :
    ∃ j, 4≤j ∧ j≤L-2 ∧ u j≠9 ∧
      (∀ k, 4≤k → k<j →
        u k=9 ∧ T u L k=9 ∧ R u L k=9 ∧ g k=9 ∧ a k=9) ∧
      JointInlet a u g e N L j := by
  obtain ⟨j,hj4,hjL,hNot,hPrefix⟩ := first_nine_departure u L hu hL hOne
  have hInlets : ∀ k, 4≤k → k≤j → JointInlet a u g e N L k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkj
      by_cases hFour : k=4
      · subst k
        exact hInitial
      · have hPrev := ih (k-1) (by omega) (by omega) (by omega)
        have hNine := hPrefix (k-1) (by omega) (by omega)
        have hAdvance := advance_joint_inlet a u g e N L ell (k-1)
          ha hu hT hR hG hGrowA hGrowG hcU hcT hcR hMapA hMapG hMapE
          (by omega) (by omega) (by omega) (by omega) hPrev hNine
        have hi : k-1+1=k := by omega
        simpa only [hi] using hAdvance.1
  refine ⟨j,hj4,hjL,hNot,?_,hInlets j hj4 (Nat.le_refl j)⟩
  intro k hk hkj
  have hNine := hPrefix k hk hkj
  have hAdvance := advance_joint_inlet a u g e N L ell k
    ha hu hT hR hG hGrowA hGrowG hcU hcT hcR hMapA hMapG hMapE
    (by omega) (by omega) (by omega) (by omega)
    (hInlets k hk (by omega)) hNine
  exact ⟨hNine,hAdvance.2.1,hAdvance.2.2.1,hAdvance.2.2.2.1,
    hAdvance.2.2.2.2.1⟩

private theorem departure_at
    (a u g e : Nat→Nat) (N L ell i : Nat)
    (ha : Admissible N a) (hu : Admissible L u)
    (hT : Admissible L (T u L)) (hR : Admissible L (R u L))
    (hG : Admissible L g)
    (hGrowA : carry a N=1) (hGrowG : carry g L=1)
    (hcU : carry u L=0) (hcT : carry (T u L) L=0)
    (hcR : carry (R u L) L=0)
    (hMapA : ∀ k, k<L → nextColumns a N k=u k)
    (hMapG : ∀ k, k<L → Q u L k=g k)
    (hMapE : ∀ k, k<ell → nextColumns g L k=e k)
    (hi0 : 0<i) (hiA : i<N) (hi : i<L) (hiE : i<ell)
    (hIn : JointInlet a u g e N L i) (hNot : u i≠9) :
    a i=u i+10 ∧ carry a (i+1)=1 ∧
    (u i=4 ∨ u i=6 ∨ u i=7 ∨ u i=8) ∧
    ZeroTenDepartureRows (u i) (T u L i) (R u L i) (g i)
      (backCarry u L (i+1)) (backCarry (T u L) L (i+1))
      (backCarry (R u L) L (i+1)) ∧
    backCarry (R u L) L (i+1)≤1 ∧
    carry u (i+1)=0 ∧
    carry (T u L) (i+1)=T u L i/10 ∧
    carry (R u L) (i+1)=R u L i/10 ∧
    ZeroTenGrowingExit (g i) (e i) (carry g (i+1)) (backCarry g L i) := by
  rcases hIn with ⟨hAPrev,hALow,hABPrev,hAB,hUL,hUB,hTL,hTB,
    hRL,hRB,hGPrev,hGL,_hEL⟩
  have hUBound := backCarry_bounded u L (i+1) hu.2.2.1
  have hUW := (folded_carry_transition u L i hi hu.2.2.2.1).2
  rw [exit_back_index L i] at hUW
  change backCarry u L i=(u i+backCarry u L (i+1))/10 at hUW
  rw [hUB] at hUW
  have hUEmit := folded_emission_no_overflow u L i hi hu.2.2.2.1 hcU
  rw [exit_back_index L i] at hUEmit
  change T u L i=(u i+carry u i)%10+
    (u i+backCarry u L (i+1))%10 at hUEmit
  rw [hUL] at hUEmit
  have hTBound := backCarry_bounded (T u L) L (i+1) hT.2.2.1
  have hTW := (folded_carry_transition (T u L) L i hi hT.2.2.2.1).2
  rw [exit_back_index L i] at hTW
  change backCarry (T u L) L i=((T u L) i+backCarry (T u L) L (i+1))/10 at hTW
  rw [hTB] at hTW
  have hTEmit := folded_emission_no_overflow (T u L) L i hi hT.2.2.2.1 hcT
  rw [exit_back_index L i] at hTEmit
  change R u L i=((T u L) i+carry (T u L) i)%10+
    ((T u L) i+backCarry (T u L) L (i+1))%10 at hTEmit
  rw [hTL] at hTEmit
  have hRBound := backCarry_bounded (R u L) L (i+1) hR.2.2.1
  have hRW := (folded_carry_transition (R u L) L i hi hR.2.2.2.1).2
  rw [exit_back_index L i] at hRW
  change backCarry (R u L) L i=((R u L) i+backCarry (R u L) L (i+1))/10 at hRW
  rw [hRB] at hRW
  have hREmit := folded_emission_no_overflow (R u L) L i hi hR.2.2.2.1 hcR
  rw [exit_back_index L i] at hREmit
  change Q u L i=((R u L) i+carry (R u L) i)%10+
    ((R u L) i+backCarry (R u L) L (i+1))%10 at hREmit
  rw [hMapG i hi,hRL] at hREmit
  have hUSmall := exit_u_small (u i) (backCarry u L (i+1))
    hUBound hUW.symm hNot
  have hRows := exit_coupled_rows (u i) (T u L i) (R u L i) (g i)
    (backCarry u L (i+1)) (backCarry (T u L) L (i+1))
    (backCarry (R u L) L (i+1))
    hUSmall (hT.2.2.1 i hi) (hR.2.2.1 i hi)
    hUBound hTBound hRBound hTW.symm hRW.symm hUEmit hTEmit hREmit
  have hAEq := exit_growing_balance a N i ha hi0 hiA hGrowA
  rw [hMapA i hi,hAPrev,hALow,hABPrev,hAB] at hAEq
  have hAW := (exit_back_window a N i ha hiA).1
  rw [hAB] at hAW
  obtain ⟨hA,hALowNext⟩ := exit_incoming_departure
    (u i) (a i) (carry a (i+1)) (backCarry a N (i+1))
    hUSmall (ha.2.2.1 i hiA)
    (backCarry_bounded a N (i+1) ha.2.2.1) hAW hAEq
  have hUNext : carry u (i+1)=0 := by
    apply exit_small_one_low (u i) (carry u (i+1)) hUSmall
    change (u i+carry u i)/10=(u i+1)/10
    rw [hUL]
  have hTNext : carry (T u L) (i+1)=T u L i/10 := by
    change (T u L i+carry (T u L) i)/10=T u L i/10
    rw [hTL,Nat.add_zero]
  have hRNext : carry (R u L) (i+1)=R u L i/10 := by
    change (R u L i+carry (R u L) i)/10=R u L i/10
    rw [hRL,Nat.add_zero]
  have hGLowNext : carry g (i+1)=(g i+1)/10 := by
    change (g i+carry g i)/10=(g i+1)/10
    rw [hGL]
  have hGBack := (folded_carry_transition g L i hi hG.2.2.2.1).2
  rw [exit_back_index L i] at hGBack
  change backCarry g L i=(g i+backCarry g L (i+1))/10 at hGBack
  have hPrevRoom : i-1<L := Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi
  have hPrevSuccessor : i-1+1=i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)
  have hGW := exit_back_window g L (i-1) hG hPrevRoom
  rw [hGPrev,hPrevSuccessor] at hGW
  have hGBackEqual : backCarry g L (i-1)=backCarry g L i :=
    exit_nine_backward (backCarry g L (i-1)) (backCarry g L i)
      (backCarry_bounded g L i hG.2.2.1) hGW.1 hGW.2
  have hEEquation := exit_growing_balance g L i hG hi0 hi hGrowG
  rw [hMapE i hiE,hGPrev,hGL,hGBackEqual] at hEEquation
  have hSplit := exit_growing_departure (g i) (e i)
    (carry g (i+1)) (backCarry g L i) (backCarry g L (i+1))
    (hG.2.2.1 i hi) (backCarry_bounded g L (i+1) hG.2.2.1)
    hGLowNext hGBack hEEquation
  exact ⟨hA,hALowNext,hRows.1,hRows.2,hRBound,hUNext,hTNext,hRNext,hSplit⟩

/-- A uniform finite departure on the SAME original zero/ten history,
with exact incoming ports, coupled rows, and inherited actual E guards. -/
theorem global_not_nine_three_nongrowing_zero_ten_first_departure
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ((((ExistingHeadRefinement t ell W d e g ∧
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
        columnSum e ell 2=6 ∨ columnSum e ell 2=7)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      columnSum p L 2=10 ∧
      T (columnSum p L) L 2=1 ∧ R (columnSum p L) L 2=4 ∧
      columnSum g W 2=10 ∧
      carry (columnSum p L) (L-3)=1 ∧
      carry (T (columnSum p L) L) (L-3)=1 ∧
      carry (R (columnSum p L) L) (L-3)=1 ∧
      carry (columnSum p L) 3=1 ∧
      carry (T (columnSum p L) L) 3=0 ∧
      carry (R (columnSum p L) L) 3=0 ∧
      columnSum p L 3=14 ∧
      T (columnSum p L) L 3=9 ∧ R (columnSum p L) L 3=9 ∧
      columnSum g W 3=9 ∧
      carry (columnSum p L) (L-4)=0 ∧
      carry (T (columnSum p L) L) (L-4)=1 ∧
      carry (R (columnSum p L) L) (L-4)=1 ∧
      carry (columnSum p L) 4=1 ∧
      carry (T (columnSum p L) L) 4=0 ∧
      carry (R (columnSum p L) L) 4=0) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 := by
  have hOld := global_not_nine_three_nongrowing_zero_ten_fourth_profile
    t ell W d e g hCommon hK3
  refine ⟨hOld,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  have hSets := hOld.1.2 p L hHistory hEleven hcU hcT hcR hZero
  have hEarlier := hOld.1.1.1
  have hFourth := hOld.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  rcases hFourth with ⟨hUTen,_hT2,_hR2,_hGTen,
    _hUB3,_hTB3,_hRB3,_hUL3,_hTL3,_hRL3,
    hU3,_hT3,_hR3,hG3,hUB4,hTB4,hRB4,hUL4,hTL4,hRL4⟩
  let u := columnSum p L
  change u 2=10 at hUTen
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
  have hU1 : u 1=7 := (scalar_support_zero
    (u 1) (T u L 1) (R u L 1)
    (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport).1
  have hU0 : u 0=1 := (outer_chain u L hu hL3 hcU hcT hcR hQEleven).1
  subst W
  obtain ⟨a,N,ha,hLower,_hUpperWidth⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-7)
  have ht : 110≤t := hCommon.1
  have hN5 : 5≤N := exit_incoming_five t N ht hLower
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
  have hIncoming := incoming_one_seven_ten_fourteen_fifth_upper A N hA hN5
    ((hActualMap 0 hu.1).trans hU0)
    ((hActualMap 1 (index_one_lt L hL3)).trans hU1)
    ((hActualMap 2 (index_two_lt L hL3)).trans hUTen)
    ((hActualMap 3 hI3).trans hU3)
  obtain ⟨hATwo,hAThree,hALowThree,hALowFour,hABTwo,hABThree,hABFour,_hOutputFour⟩ :=
    hIncoming
  have hGrowA : carry A N=1 := exit_growth_from_one A N hA
    ((hActualMap 0 hu.1).trans hU0)
  have hWidthA : N+1=L := by
    simpa only [nextWidth,hGrowA,Nat.one_ne_zero,if_false] using hNL
  have hHeads := hEarlier.1.1
  rw [hEleven,hZero] at hHeads
  obtain ⟨hE0,hE1⟩ := scalar_head_zero
    (columnSum e ell 0) (columnSum e ell 1) (columnSum d ell 0) hHeads
  rcases hK3 with ⟨_hFinal,_hLow,hg,hgrow,_hLater,hfull,_hNotNine⟩
  let G := columnSum g L
  let E := columnSum e ell
  change G 0=11 at hEleven
  change G 1=0 at hZero
  change G 2=10 at hGTen
  change G 3=9 at hG3
  change E 0=2 at hE0
  change E 1=2 at hE1
  change carry G L=1 at hgrow
  change ∀ i, i<L → Q u L i=G i at hQMap
  have hG : Admissible L G :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-3)) g L hg
  have hProfile := hfull.previous.original.entry.full.profiled
  have hEll : L+1=ell := hfull.previous.original.entry.incoming_width
  have hMapE : ∀ k, k<ell → nextColumns G L k=E k :=
    hfull.previous.original.entry.incoming_columns
  have hI3E : 3<ell := by
    rw [←hEll]
    exact Nat.lt_trans hI3 (Nat.lt_succ_self L)
  have hESecond : E 2≤9 := exit_e_second_bound (E 2) hSets.2.2
  have hEL1 : carry E 1=0 := by
    change (E 0+carry E 0)/10=0
    rw [hE0]
    rfl
  have hEL2 : carry E 2=0 := by
    change (E 1+carry E 1)/10=0
    rw [hE1,hEL1]
    rfl
  have hEL3 : carry E 3=0 := by
    apply exit_small_low (E 2) (carry E 3) hESecond
    change (E 2+carry E 2)/10=(E 2+0)/10
    rw [hEL2]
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
    rw [hGTen,hGL2]
    rfl
  have hGL4 : carry G 4=1 := by
    change (G 3+carry G 3)/10=1
    rw [hG3,hGL3]
    rfl
  have hGBack2 := (folded_carry_transition G L 2 (index_two_lt L hL3) hG.2.2.2.1).2
  rw [exit_back_index L 2] at hGBack2
  change backCarry G L 2=(G 2+backCarry G L 3)/10 at hGBack2
  rw [hGTen] at hGBack2
  have hGB2 : backCarry G L 2=1 := hGBack2.trans
    (exit_ten_back (backCarry G L 3) (backCarry_bounded G L 3 hG.2.2.1))
  have hEThree := exit_growing_balance G L 3 hG (by decide) hI3 hgrow
  rw [hMapE 3 hI3E,hG3,hGTen,hGL3,hGL4,hGB2] at hEThree
  have hEThreeBound : E 3≤9 := exit_e_base (E 3) (backCarry G L 3)
    (backCarry_bounded G L 3 hG.2.2.1) hEThree
  have hEL4 : carry E 4=0 := by
    apply exit_small_low (E 3) (carry E 4) hEThreeBound
    change (E 3+carry E 3)/10=(E 3+0)/10
    rw [hEL3]
  have hInitial : JointInlet A u G E N L 4 :=
    ⟨hAThree,hALowFour,hABThree,hABFour,hUL4,hUB4,hTL4,hTB4,
      hRL4,hRB4,hG3,hGL4,hEL4⟩
  obtain ⟨j,hj4,hjL,hNot,hPrefix,hIn⟩ := first_joint_departure
    A u G E N L ell hA hu hT hR hG hWidthA hEll (exit_six_room L hL)
    hGrowA hgrow hcU hcT hcR hActualMap hQMap hMapE hU1 hInitial
  have hRoom := exit_rooms N L ell j hWidthA hEll hj4 hjL
  have hDeparture := departure_at A u G E N L ell j hA hu hT hR hG
    hGrowA hgrow hcU hcT hcR hActualMap hQMap hMapE
    hRoom.1 hRoom.2.1 hRoom.2.2.1 hRoom.2.2.2 hIn hNot
  rcases hDeparture with ⟨hAValue,hANextLow,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE⟩
  rcases hIn with ⟨hAPrev,hALow,hABPrev,hAB,hUL,hUB,hTL,hTB,
    hRL,hRB,hGPrev,hGL,hEL⟩
  have hProfileJ := hProfile.three (by rfl) j hRoom.2.2.2
  have hENot3 : E j≠3 := hProfileJ.2.2.1
  have hENot8 : E j≠8 := hProfileJ.2.2.2.1
  have hENot13 : E j≠13 := hProfileJ.2.2.2.2.1
  have hENot18 : E j≠18 := hProfileJ.2.2.2.2.2
  have hGuard := hProfileJ.1
  rw [exit_back_index ell j] at hGuard
  change DoubleLowGuard (E j)
    (carry E j+backCarry E ell (j+1))
    (carry (nextColumns E ell) j+backCarry (nextColumns E ell) ell (j+1)) at hGuard
  rw [hEL,Nat.zero_add] at hGuard
  have hCoarse : (G j≤8 ∧ E j=G j+10) ∨
      G j=9 ∨ (10≤G j ∧ E j+9=G j) := by
    rcases hGE with hSmall | hNine | hLarge
    · exact Or.inl ⟨hSmall.1,hSmall.2.1⟩
    · exact Or.inr (Or.inl hNine.1)
    · exact Or.inr (Or.inr ⟨hLarge.1,hLarge.2.1⟩)
  have hExclude := exit_guarded_g_exclusions (G j) (E j)
    hCoarse hENot3 hENot13 hENot18
  exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hExclude.1,hExclude.2.1,hExclude.2.2,hGuard,
    hENot3,hENot8,hENot13,hENot18⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_first_departure
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture
