import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineSuccessor
import P196.Direct196Nongrowth.GrowingLeadingColumns
import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement

/-!
SOURCE_ONLY_UNCOMPILED.
The literal V9-H full59 frame is retained with its entire18-row conclusion.
The SAME three-growing leading supplier derives F0=18,A0=9,E0=10.
The T and H boundaries are excluded from the exact reflected rows; no new
room premise is added. SAME F/A/E equations then refine the upstream H digits.
The rows are necessary conditional correlations, not realized global histories.
No guard at H+1, native result, or accepted-parent reproof is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineUpstream

private def ScalarColumn (x l u r s : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ u ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧
  10 * u ≤ x + l ∧ x + l ≤ 10 * u + 9 ∧
  10 * r ≤ x + s ∧ x + s ≤ 10 * r + 9

private theorem scalar_column_of_equations (x l u r s o p : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hu : u ≤ 1)
    (hr : r ≤ 1) (hs : s ≤ 1) (ho : o ≤ 9) (hp : p ≤ 9)
    (hLow : o + 10 * u = x + l) (hBack : p + 10 * r = x + s) :
    ScalarColumn x l u r s := by
  refine ⟨hx, hl, hu, hr, hs, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem scalar_growing_index (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) :
    L - i + 1 = L - (i - 1) := by
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind := scalar_growing_index L i hi0 hi
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by

  exact scalar_column_of_equations
    (q i) (carry q i) (carry q (i+1))
    (backCarry q L i) (backCarry q L (i+1))
    (output q i) (backOutput q L i)
    (ha.2.2.1 i hi)
    (carry_bounded q L ha.2.2.1 i (Nat.le_of_lt hi))
    (carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi))
    (back_bit q L i ha) (back_bit q L (i+1) ha)
    (output_bounded q i) (output_bounded q (L-1-i))
    (column_equation q i) (back_column_equation q L i ha.2.2.2.1 hi)

private theorem small_nine_twelve_thirteen_false (x : Nat)
    (_hNine : x=9) (_hCases : x=12 ∨ x=13) : False := by
  omega

private theorem scalar_t_room (L i : Nat)
    (h : i+3≤L) (hne : i+3≠L) : i+3<L := by
  omega

private theorem scalar_h_room (L i : Nat)
    (h : i+3<L) (hne : i+4≠L) : i+4<L := by
  omega

private theorem scalar_boundary_reflection (L i : Nat)
    (h : i+4=L) : L-1-(i+3)=0 := by
  omega

private theorem admissible_last (a : Nat → Nat) (L : Nat)
    (ha : Admissible (L+1) a) : a L=a 0 := by
  have h := ha.2.2.2.1 L (Nat.lt_succ_self L)
  simpa only [Nat.add_sub_cancel,Nat.sub_self] using h

private theorem small_large_back_one (x b n : Nat)
    (hX : 10≤x) (hBit : b≤1) (hUpper : x+n≤10*b+9) : b=1 := by
  omega

private theorem scalar_upstream_indices (L i : Nat) (h : i+2<L) :
    i+3≤L ∧ 0<i+3 ∧ 0<i+4 ∧
    i+3<L+1 ∧ i+3<L+2 ∧ i+4<L+2 ∧
    (i+3)-1=i+2 ∧ (i+4)-1=i+3 := by
  omega

private theorem small_twelve_thirteen_lower (x : Nat)
    (h : x=12 ∨ x=13) : 10≤x := by
  omega

private theorem small_eighteen_twelve_thirteen_false (x : Nat)
    (h : x=12 ∨ x=13) (hEighteen : x=18) : False := by
  omega

private theorem small_f_nine_phase (x y c b n : Nat)
    (hY : y=12 ∨ y=13) (hMap : y=x+9)
    (hCol : ScalarColumn x 0 c b n) :
    x+9=y ∧ c=0 ∧ b=0 := by
  rcases hCol with ⟨hx,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_eighteen_phase (x y c b n : Nat)
    (hY : y=12 ∨ y=13) (hCol : ScalarColumn x 1 c b n)
    (hMap : y+10*(c+1)=x+18+1+b) :
    (x+9=y ∧ c=0 ∧ b=0) ∨ (x=y ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨hx,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  have hC : c=0 ∨ c=1 := by omega
  rcases hC with hZero | hOne <;> omega

private theorem small_f_low_normalize (a c f t b : Nat)
    (h : a+10*c=f+t+b) : a+10*c+9=f+(t+9)+b := by
  omega

private theorem small_f_high_normalize (a c f t b : Nat)
    (h : a+10*(c+1)=f+t+1+b) : a+10*c+9=f+t+b := by
  omega

private theorem small_a_output_bound (a e t c b n : Nat)
    (hCol : ScalarColumn a 1 c b n)
    (hT : t=12 ∨ t=13)
    (hMap : e+10*(c+1)=a+t+1+b) : e≤13 := by
  rcases hCol with ⟨ha,_hl,hc,hb,hn,hLow,hUpper,hBackLow,hBackUpper⟩
  have hC : c=0 ∨ c=1 := by omega
  rcases hC with hZero | hOne <;> omega

private theorem small_e_out_zero (e d t c b : Nat)
    (hE : e≤13) (hT : t≤3) (hB : b≤1) (hD : 9≤d)
    (hMap : d+10*c=e+t+b) : c=0 := by
  omega

private theorem small_f_output_bound (f a t c b : Nat)
    (hF : f≤10*c+9) (hB : b≤1)
    (hMap : a+10*c+9=f+t+b) : a≤t+1 := by
  omega

private theorem small_drop_inlet (x l c : Nat)
    (h : x+l≤10*c+9) : x≤10*c+9 := by
  omega

private theorem small_e_twelve (e : Nat) (h : e+10=12) : e=2 := by
  omega

private theorem small_e_thirteen (e : Nat) (h : e+10=13) : e=3 := by
  omega

private theorem small_e_twelve_inverse (e d b n : Nat)
    (hCol : ScalarColumn e 0 0 b n)
    (hLower : 9≤d) (hUpper : d≤11) (hMap : d=e+2+b) :
    e+2=d ∧ b=0 ∧ 7≤e ∧ e≤9 := by
  rcases hCol with ⟨he,_hl,_hc,hb,hn,hLow,hEUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_e_thirteen_inverse (e d b n : Nat)
    (hCol : ScalarColumn e 0 0 b n)
    (hLower : 11≤d) (hUpper : d≤13) (hMap : d=e+3+b) :
    (d=11 ∧ e=8 ∧ b=0) ∨
    (d=12 ∧ e=9 ∧ b=0) ∨
    (d=13 ∧ e=9 ∧ b=1) := by
  rcases hCol with ⟨he,_hl,_hc,hb,hn,hLow,hEUpper,hBackLow,hBackUpper⟩
  have hB : b=0 ∨ b=1 := by omega
  rcases hB with hZero | hOne <;> omega

private theorem small_a_twelve_inverse (a e c b n : Nat)
    (hCol : ScalarColumn a 1 c b n)
    (hLower : 7≤e) (hUpper : e≤9)
    (hMap : e+10*(c+1)=a+12+1+b) :
    (a+3=e ∧ c=0 ∧ b=0) ∨ (a=e+6 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨ha,_hl,hc,hb,hn,hLow,hAUpper,hBackLow,hBackUpper⟩
  have hC : c=0 ∨ c=1 := by omega
  rcases hC with hZero | hOne <;> omega

private theorem small_a_thirteen_inverse (a e c b n : Nat)
    (hCol : ScalarColumn a 1 c b n)
    (hLower : 8≤e) (hUpper : e≤9)
    (hMap : e+10*(c+1)=a+13+1+b) :
    (a+4=e ∧ c=0 ∧ b=0) ∨ (a=e+5 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨ha,_hl,hc,hb,hn,hLow,hAUpper,hBackLow,hBackUpper⟩
  have hC : c=0 ∨ c=1 := by omega
  rcases hC with hZero | hOne <;> omega

private theorem small_a_rows (a e d : Nat)
    (hE : e+2=d) (hDLower : 9≤d) (hDUpper : d≤11)
    (hAUpper : a≤13) (hA : a+3=e ∨ a=e+6) :
    (d=9 ∧ e=7 ∧ a=4) ∨ (d=9 ∧ e=7 ∧ a=13) ∨
    (d=10 ∧ e=8 ∧ a=5) ∨ (d=11 ∧ e=9 ∧ a=6) := by
  rcases hA with hSmall | hLarge <;> omega

private theorem small_b_rows (a e d : Nat)
    (hE : (d=11 ∧ e=8) ∨ (d=12 ∧ e=9) ∨ (d=13 ∧ e=9))
    (hA : a+4=e ∨ a=e+5) :
    (d=11 ∧ e=8 ∧ a=4) ∨ (d=11 ∧ e=8 ∧ a=13) ∨
    ((d=12 ∨ d=13) ∧ e=9 ∧ a=5) ∨
    ((d=12 ∨ d=13) ∧ e=9 ∧ a=14) := by
  rcases hE with h11 | h12 | h13 <;>
    rcases hA with hSmall | hLarge <;> omega

private theorem small_f_three_small (f a l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hLower : 4≤a) (hUpper : a≤6)
    (hMap : a+10*c+9=f+12+b) :
    (f+3=a ∧ c=0 ∧ b=0) ∨ (f=a+6 ∧ c=1 ∧ b=1) := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hFUpper,hBackLow,hBackUpper⟩
  have hC : c=0 ∨ c=1 := by omega
  rcases hC with hZero | hOne <;> omega

private theorem small_f_three_thirteen (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 13+10*c+9=f+12+b) :
    f=9 ∧ l=0 ∧ c=0 ∧ b=1 ∧ n=1 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hFUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_four_four (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 4+10*c+9=f+13+b) : f=0 ∨ f=9 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hFUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_four_five (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 5+10*c+9=f+13+b) : f=1 ∨ f=10 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hFUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_four_thirteen (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 13+10*c+9=f+13+b) : f=9 ∨ f=18 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hFUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_four_fourteen (f l c b n : Nat)
    (hCol : ScalarColumn f l c b n)
    (hMap : 14+10*c+9=f+13+b) :
    f=9 ∧ l=0 ∧ c=0 ∧ b=1 ∧ n=1 := by
  rcases hCol with ⟨hf,hl,hc,hb,hn,hLow,hFUpper,hBackLow,hBackUpper⟩
  omega

private theorem small_f_from_four (f : Nat)
    (h : f+3=4 ∨ f=4+6) : f=1 ∨ f=10 := by
  omega

private theorem small_f_from_five (f : Nat)
    (h : f+3=5 ∨ f=5+6) : f=2 ∨ f=11 := by
  omega

private theorem small_f_from_six (f : Nat)
    (h : f+3=6 ∨ f=6+6) : f=3 ∨ f=12 := by
  omega

theorem three_growing_zero_following_a9_v_nine_upstream
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1)
    (hZero : f (i+1)=0)
    (u r q s : Nat → Nat)
    (hd : Admissible (L+3) d) (hu : Admissible (L+3) u)
    (hr : Admissible (L+3) r) (hq : Admissible (L+3) q)
    (hDNG : carry d (L+3)=0) (hUNG : carry u (L+3)=0)
    (hRNG : carry r (L+3)=0) (hQG : carry q (L+3)=1)
    (hDU : ∀ j, j<L+3 → nextColumns d (L+3) j=u j)
    (hUR : ∀ j, j<L+3 → nextColumns u (L+3) j=r j)
    (hRQ : ∀ j, j<L+3 → nextColumns r (L+3) j=q j)
    (hQS : ∀ j, j<L+3 → nextColumns q (L+3) j=s j)
    (hQPrev : q i=17)
    (hFutureLow : carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
      carry r (i+1)=1 ∧ carry q (i+1)=1)
    (hFutureBack : backCarry u (L+3) (i+1)=0 ∧
      backCarry r (L+3) (i+1)=0)
    (hResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3)
    (v : Nat → Nat)
    (hs : Admissible (L+4) s) (hv : Admissible (L+4) v)
    (hSNG : carry s (L+4)=0)
    (hSV : ∀ j, j<L+4 → nextColumns s (L+4) j=v j)
    (hSPrev : s i=16)
    (hExtraLow : carry s (i+1)=1 ∧ carry s i=1 ∧ carry v i=1)
    (hGuardPrev : 2*(carry s i+backCarry s (L+4) (i+1))+
      (carry v i+backCarry v (L+4) (i+1))≤5)
    (hNextResidue : s (i+2)%5≠2 ∧ s (i+2)%5≠3)
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5))) :
    (i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
    backCarry e (L+2) (i+3)=0 ∧
    9≤d (i+4) ∧ d (i+4)≤13 ∧ u (i+4)≤9 ∧ s (i+4)≤9 ∧
    carry d (i+5)=1 ∧ carry u (i+5)=0 ∧
    v (i+4)+10*carry s (i+5)=2*s (i+4)+1+backCarry s (L+4) (i+5) ∧
    ((d (i+3)=12 ∧ carry r (i+5)=0 ∧
      ((d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=2 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=3 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=10 ∧ u (i+4)=2 ∧ r (i+4)=5 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=14 ∧ s (i+4)=6) ∨
      (d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=8 ∧ q (i+4)=17 ∧ s (i+4)=9))) ∨
     (d (i+3)=13 ∧ carry r (i+5)=1 ∧
      ((d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=9 ∧ q (i+4)=0 ∧ s (i+4)=1) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=12 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=13 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=0) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=1) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=15 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=14 ∧ s (i+4)=6))))) ∧
    (f 0=18 ∧ a 0=9 ∧ e 0=10) ∧ i+4<L ∧
    (a (i+3)=d (i+3) ∧ e (i+3)+10=d (i+3) ∧
      carry a (i+4)=1 ∧ backCarry a (L+1) (i+3)=1) ∧
    ((f (i+3)+9=d (i+3) ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=d (i+3) ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) ∧
    e (i+4)≤9 ∧ carry e (i+5)=0 ∧
    d (i+4)=e (i+4)+e (i+3)+backCarry e (L+2) (i+4) ∧
    e (i+4)+10*(carry a (i+5)+1)=
      a (i+4)+d (i+3)+1+backCarry a (L+1) (i+4) ∧
    a (i+4)+10*carry f (i+5)+9=
      f (i+4)+d (i+3)+backCarry f L (i+4) ∧
    ((d (i+3)=12 ∧
      ((d (i+4)=9 ∧ e (i+4)=7 ∧
        ((a (i+4)=4 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
         (a (i+4)=13 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
          carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1))) ∨
       (d (i+4)=10 ∧ e (i+4)=8 ∧ a (i+4)=5 ∧
        (f (i+4)=2 ∨ f (i+4)=11)) ∨
       (d (i+4)=11 ∧ e (i+4)=9 ∧ a (i+4)=6 ∧
        (f (i+4)=3 ∨ f (i+4)=12)))) ∨
     (d (i+3)=13 ∧
      ((d (i+4)=11 ∧ e (i+4)=8 ∧
        ((a (i+4)=4 ∧ (f (i+4)=0 ∨ f (i+4)=9)) ∨
         (a (i+4)=13 ∧ (f (i+4)=9 ∨ f (i+4)=18)))) ∨
       ((d (i+4)=12 ∨ d (i+4)=13) ∧ e (i+4)=9 ∧
        ((a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
         (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
          carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1)))))) := by
  have hParent :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineSuccessor.three_growing_zero_following_a9_v_nine_successor
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard
  have hRetained := hParent
  rcases hParent with
    ⟨hEHRoom,hETSmall,hLEH,hBET,hDLower,hDUpper,_hUUpper,_hSUpper,
      _hLDNext,_hLUNext,_hSVMap,hDownRows⟩
  have hDTCases : d (i+3)=12 ∨ d (i+3)=13 := by
    rcases hDownRows with hTwelve | hThirteen
    · exact Or.inl hTwelve.1
    · exact Or.inr hThirteen.1
  have hInverse :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse.three_growing_zero_following_successor_inverse_ports
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue
  have hAD : a (i+3)=d (i+3) := hInverse.1
  have hATCases : a (i+3)=12 ∨ a (i+3)=13 := by
    rcases hDTCases with hTwelve | hThirteen
    · exact Or.inl (hAD.trans hTwelve)
    · exact Or.inr (hAD.trans hThirteen)
  have hGrowT : e (i+3)+10=d (i+3) ∧ carry a (i+4)=1 := by
    rcases hInverse.2.2 with hNine | hLarge
    · exact False.elim
        (small_nine_twelve_thirteen_false (d (i+3)) hNine.2.2.1 hDTCases)
    · exact ⟨hLarge.2.2.2.1.symm,hLarge.2.2.2.2.1⟩
  rcases hGrowT with ⟨hETMap,hLAH⟩
  have hLeading :=
    P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns
      f a e L hf ha he hFG hAG hEG hFA hAE
  rcases hLeading with ⟨hFZero,hAZero,hEZero,_hCFOne,_hCAOne,_hCEOne⟩
  have hRoomK : i+2<L :=
    (P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom.three_growing_nine_small_following_low_carries_and_room
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall).2.2
  rcases scalar_upstream_indices L i hRoomK with
    ⟨hTLe,hTPositive,hHPositive,hATRoom,_hETRoom,_hEHRoom,hTPred,hHPred⟩
  have hALast := admissible_last a L ha
  have hTNe : i+3≠L := by
    intro hEqual
    have hATNine : a (i+3)=9 := by
      rw [hEqual,hALast,hAZero]
    exact small_nine_twelve_thirteen_false (a (i+3)) hATNine hATCases
  have hTRoom : i+3<L := scalar_t_room L i hTLe hTNe
  have hAcT := column_constraints a (L+1) (i+3) ha hATRoom
  have hBAT : backCarry a (L+1) (i+3)=1 :=
    small_large_back_one (a (i+3)) (backCarry a (L+1) (i+3))
      (backCarry a (L+1) (i+4))
      (small_twelve_thirteen_lower (a (i+3)) hATCases)
      hAcT.2.2.2.1 hAcT.2.2.2.2.2.2.2.2
  have hFBridge :=
    P196.Direct196Nongrowth.ThreeGrowingZeroFollowingFSuccessor.three_growing_zero_following_nine_successor_f_bridge
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue
  have hFcT := column_constraints f L (i+3) hf hTRoom
  have hFMapT := growing_balance f L (i+3) hf hTPositive hTRoom hFG
  rw [hFA (i+3) hTRoom] at hFMapT
  have hFPhases :
      (f (i+3)+9=d (i+3) ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
      (f (i+3)=d (i+3) ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1) := by
    rcases hFBridge with hNine | hEighteen
    · rcases hNine with ⟨_hFK,_hBFK,hLFT,_hStrict,hMap⟩
      exact Or.inl (small_f_nine_phase (f (i+3)) (d (i+3))
        (carry f (i+4)) (backCarry f L (i+3)) (backCarry f L (i+4))
        hDTCases (hAD.symm.trans hMap)
        (by simpa only [hLFT] using hFcT))
    · rcases hEighteen with ⟨hFK,hBFK,hLFT⟩
      exact small_f_eighteen_phase (f (i+3)) (d (i+3))
        (carry f (i+4)) (backCarry f L (i+3)) (backCarry f L (i+4))
        hDTCases (by simpa only [hLFT] using hFcT)
        (by simpa only [hTPred,hAD,hFK,hBFK,hLFT] using hFMapT)
  have hHRoom : i+4<L := by
    rcases hFBridge with hNine | _hEighteen
    · exact
        (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement.three_growing_zero_following_f9_extra_room
          f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hNine.1).2
    · have hHNe : i+4≠L := by
        intro hEqual
        rcases hFPhases with hLow | hHigh
        · have hEndZero : carry f L=0 := by
            simpa only [hEqual] using hLow.2.1
          exact Nat.one_ne_zero (hFG.symm.trans hEndZero)
        · have hReflect := hf.2.2.2.1 (i+3) hTRoom
          rw [scalar_boundary_reflection L i hEqual] at hReflect
          have hDTEighteen : d (i+3)=18 :=
            hHigh.1.symm.trans (hReflect.trans hFZero)
          exact small_eighteen_twelve_thirteen_false (d (i+3)) hDTCases hDTEighteen
      exact scalar_h_room L i hTRoom hHNe
  have hAHRoom : i+4<L+1 := Nat.lt_trans hHRoom (Nat.lt_succ_self L)
  have hFcH := column_constraints f L (i+4) hf hHRoom
  have hAcH := column_constraints a (L+1) (i+4) ha hAHRoom
  have hEcH := column_constraints e (L+2) (i+4) he hEHRoom
  have hAMap : e (i+4)+10*(carry a (i+5)+1)=
      a (i+4)+d (i+3)+1+backCarry a (L+1) (i+4) := by
    have h := growing_balance a (L+1) (i+4) ha hHPositive hAHRoom hAG
    rw [hAE (i+4) hAHRoom] at h
    simpa only [hHPred,hAD,hLAH,hBAT] using h
  have hEMap : d (i+4)+10*carry e (i+5)=
      e (i+4)+e (i+3)+backCarry e (L+2) (i+4) := by
    have h := growing_balance e (L+2) (i+4) he hHPositive hEHRoom hEG
    rw [hED (i+4) hEHRoom] at h
    simpa only [hHPred,hLEH,hBET,Nat.add_zero] using h
  have hFMap : a (i+4)+10*carry f (i+5)+9=
      f (i+4)+d (i+3)+backCarry f L (i+4) := by
    have h := growing_balance f L (i+4) hf hHPositive hHRoom hFG
    rw [hFA (i+4) hHRoom] at h
    rcases hFPhases with hLow | hHigh
    · have hNorm := small_f_low_normalize (a (i+4)) (carry f (i+5))
        (f (i+4)) (f (i+3)) (backCarry f L (i+4))
        (by simpa only [hHPred,hLow.2.1,hLow.2.2,Nat.add_zero] using h)
      simpa only [hLow.1] using hNorm
    · exact small_f_high_normalize (a (i+4)) (carry f (i+5))
        (f (i+4)) (d (i+3)) (backCarry f L (i+4))
        (by simpa only [hHPred,hHigh.1,hHigh.2.1,hHigh.2.2] using h)
  have hEThirteen : e (i+4)≤13 :=
    small_a_output_bound (a (i+4)) (e (i+4)) (d (i+3))
      (carry a (i+5)) (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
      (by simpa only [hLAH] using hAcH) hDTCases hAMap
  have hLENext : carry e (i+5)=0 :=
    small_e_out_zero (e (i+4)) (d (i+4)) (e (i+3))
      (carry e (i+5)) (backCarry e (L+2) (i+4))
      hEThirteen hETSmall hEcH.2.2.2.1 hDLower hEMap
  have hENine : e (i+4)≤9 := by
    simpa only [hLEH,hLENext,Nat.add_zero,Nat.zero_add,Nat.mul_zero]
      using hEcH.2.2.2.2.2.2.1
  have hEReduced : d (i+4)=
      e (i+4)+e (i+3)+backCarry e (L+2) (i+4) := by
    simpa only [hLENext,Nat.mul_zero,Nat.add_zero] using hEMap
  have hABound : a (i+4)≤d (i+3)+1 :=
    small_f_output_bound (f (i+4)) (a (i+4)) (d (i+3))
      (carry f (i+5)) (backCarry f L (i+4))
      (small_drop_inlet (f (i+4)) (carry f (i+4)) (carry f (i+5))
        hFcH.2.2.2.2.2.2.1)
      hFcH.2.2.2.1 hFMap
  refine ⟨hRetained,⟨hFZero,hAZero,hEZero⟩,hHRoom,
    ⟨hAD,hETMap,hLAH,hBAT⟩,hFPhases,hENine,hLENext,hEReduced,hAMap,hFMap,?_⟩
  rcases hDownRows with ⟨hDT,_hRN,hRows⟩ | ⟨hDT,_hRN,hRows⟩
  · have hDLe : d (i+4)≤11 := by
      rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · simpa only [h1.1] using (by decide : (9 : Nat)≤11)
      · simpa only [h2.1] using (by decide : (9 : Nat)≤11)
      · simpa only [h3.1] using (by decide : (10 : Nat)≤11)
      · simpa only [h4.1] using (by decide : (10 : Nat)≤11)
      · simpa only [h5.1] using (by decide : (10 : Nat)≤11)
      · simpa only [h6.1] using (Nat.le_refl 11)
      · simpa only [h7.1] using (Nat.le_refl 11)
      · simpa only [h8.1] using (Nat.le_refl 11)
    have hET : e (i+3)=2 :=
      small_e_twelve (e (i+3)) (by simpa only [hDT] using hETMap)
    have hESpec := small_e_twelve_inverse (e (i+4)) (d (i+4))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
      (by simpa only [hLEH,hLENext] using hEcH) hDLower hDLe
      (by simpa only [hET] using hEReduced)
    have hAInv := small_a_twelve_inverse (a (i+4)) (e (i+4))
      (carry a (i+5)) (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
      (by simpa only [hLAH] using hAcH) hESpec.2.2.1 hESpec.2.2.2
      (by simpa only [hDT] using hAMap)
    have hARel : a (i+4)+3=e (i+4) ∨ a (i+4)=e (i+4)+6 := by
      rcases hAInv with hLow | hHigh
      · exact Or.inl hLow.1
      · exact Or.inr hHigh.1
    have hAEChoices := small_a_rows (a (i+4)) (e (i+4)) (d (i+4))
      hESpec.1 hDLower hDLe (by simpa only [hDT] using hABound) hARel
    refine Or.inl ⟨hDT,?_⟩
    rcases hAEChoices with ⟨hDH,hEH,hAH⟩ | ⟨hDH,hEH,hAH⟩ |
      ⟨hDH,hEH,hAH⟩ | ⟨hDH,hEH,hAH⟩
    · have hFChoices := small_f_three_small (f (i+4)) 4 (carry f (i+4))
        (carry f (i+5)) (backCarry f L (i+4)) (backCarry f L (i+5))
        hFcH (Nat.le_refl 4) (by decide)
        (by simpa only [hAH,hDT] using hFMap)
      have hFValues : f (i+4)=1 ∨ f (i+4)=10 := by
        apply small_f_from_four (f (i+4))
        rcases hFChoices with hLow | hHigh
        · exact Or.inl hLow.1
        · exact Or.inr hHigh.1
      exact Or.inl ⟨hDH,hEH,Or.inl ⟨hAH,hFValues⟩⟩
    · have hSpecial := small_f_three_thirteen (f (i+4)) (carry f (i+4))
        (carry f (i+5)) (backCarry f L (i+4)) (backCarry f L (i+5))
        hFcH (by simpa only [hAH,hDT] using hFMap)
      exact Or.inl ⟨hDH,hEH,Or.inr ⟨hAH,hSpecial⟩⟩
    · have hFChoices := small_f_three_small (f (i+4)) 5 (carry f (i+4))
        (carry f (i+5)) (backCarry f L (i+4)) (backCarry f L (i+5))
        hFcH (by decide) (by decide)
        (by simpa only [hAH,hDT] using hFMap)
      have hFValues : f (i+4)=2 ∨ f (i+4)=11 := by
        apply small_f_from_five (f (i+4))
        rcases hFChoices with hLow | hHigh
        · exact Or.inl hLow.1
        · exact Or.inr hHigh.1
      exact Or.inr (Or.inl ⟨hDH,hEH,hAH,hFValues⟩)
    · have hFChoices := small_f_three_small (f (i+4)) 6 (carry f (i+4))
        (carry f (i+5)) (backCarry f L (i+4)) (backCarry f L (i+5))
        hFcH (by decide) (Nat.le_refl 6)
        (by simpa only [hAH,hDT] using hFMap)
      have hFValues : f (i+4)=3 ∨ f (i+4)=12 := by
        apply small_f_from_six (f (i+4))
        rcases hFChoices with hLow | hHigh
        · exact Or.inl hLow.1
        · exact Or.inr hHigh.1
      exact Or.inr (Or.inr ⟨hDH,hEH,hAH,hFValues⟩)
  · have hDGe : 11≤d (i+4) := by
      rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
      · simpa only [h1.1] using (Nat.le_refl 11)
      · simpa only [h2.1] using (by decide : (11 : Nat)≤12)
      · simpa only [h3.1] using (by decide : (11 : Nat)≤12)
      · simpa only [h4.1] using (by decide : (11 : Nat)≤12)
      · simpa only [h5.1] using (by decide : (11 : Nat)≤12)
      · simpa only [h6.1] using (by decide : (11 : Nat)≤13)
      · simpa only [h7.1] using (by decide : (11 : Nat)≤13)
      · simpa only [h8.1] using (by decide : (11 : Nat)≤13)
      · simpa only [h9.1] using (by decide : (11 : Nat)≤13)
      · simpa only [h10.1] using (by decide : (11 : Nat)≤13)
    have hET : e (i+3)=3 :=
      small_e_thirteen (e (i+3)) (by simpa only [hDT] using hETMap)
    have hESpec := small_e_thirteen_inverse (e (i+4)) (d (i+4))
      (backCarry e (L+2) (i+4)) (backCarry e (L+2) (i+5))
      (by simpa only [hLEH,hLENext] using hEcH) hDGe hDUpper
      (by simpa only [hET] using hEReduced)
    have hERows : (d (i+4)=11 ∧ e (i+4)=8) ∨
        (d (i+4)=12 ∧ e (i+4)=9) ∨ (d (i+4)=13 ∧ e (i+4)=9) := by
      rcases hESpec with ⟨hD,hE,_hB⟩ | ⟨hD,hE,_hB⟩ | ⟨hD,hE,_hB⟩
      · exact Or.inl ⟨hD,hE⟩
      · exact Or.inr (Or.inl ⟨hD,hE⟩)
      · exact Or.inr (Or.inr ⟨hD,hE⟩)
    have hELower : 8≤e (i+4) := by
      rcases hESpec with ⟨_hD,hE,_hB⟩ | ⟨_hD,hE,_hB⟩ | ⟨_hD,hE,_hB⟩
      · simpa only [hE] using (Nat.le_refl 8)
      · simpa only [hE] using (by decide : (8 : Nat)≤9)
      · simpa only [hE] using (by decide : (8 : Nat)≤9)
    have hAInv := small_a_thirteen_inverse (a (i+4)) (e (i+4))
      (carry a (i+5)) (backCarry a (L+1) (i+4)) (backCarry a (L+1) (i+5))
      (by simpa only [hLAH] using hAcH) hELower hENine
      (by simpa only [hDT] using hAMap)
    have hARel : a (i+4)+4=e (i+4) ∨ a (i+4)=e (i+4)+5 := by
      rcases hAInv with hLow | hHigh
      · exact Or.inl hLow.1
      · exact Or.inr hHigh.1
    have hAEChoices := small_b_rows (a (i+4)) (e (i+4)) (d (i+4)) hERows hARel
    refine Or.inr ⟨hDT,?_⟩
    rcases hAEChoices with ⟨hDH,hEH,hAH⟩ | ⟨hDH,hEH,hAH⟩ |
      ⟨hDH,hEH,hAH⟩ | ⟨hDH,hEH,hAH⟩
    · exact Or.inl ⟨hDH,hEH,Or.inl ⟨hAH,
        small_f_four_four (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5))
          hFcH (by simpa only [hAH,hDT] using hFMap)⟩⟩
    · exact Or.inl ⟨hDH,hEH,Or.inr ⟨hAH,
        small_f_four_thirteen (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5))
          hFcH (by simpa only [hAH,hDT] using hFMap)⟩⟩
    · exact Or.inr ⟨hDH,hEH,Or.inl ⟨hAH,
        small_f_four_five (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5))
          hFcH (by simpa only [hAH,hDT] using hFMap)⟩⟩
    · exact Or.inr ⟨hDH,hEH,Or.inr ⟨hAH,
        small_f_four_fourteen (f (i+4)) (carry f (i+4)) (carry f (i+5))
          (backCarry f L (i+4)) (backCarry f L (i+5))
          hFcH (by simpa only [hAH,hDT] using hFMap)⟩⟩

#print axioms three_growing_zero_following_a9_v_nine_upstream

end P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineUpstream
