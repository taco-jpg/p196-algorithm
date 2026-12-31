import P196.Actual196TwoFourteenPZeroAOneGrowing

/-!
Continuation of the SAME p=0,a=1 source. The original PZeroActualSource and
both prior predecessor maps are retained. A further NG/G pair lowers width.
The first private utility is an exact compiled OneGrowing copy. The second
specializes its known high-second mode proof to 11/15; it is not a new general
head-seven obstruction. No surviving family or global 196 claim is excluded.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
  (actual_width_five_three actual_three_large_impossible nongrowth_front_equations
   growing_actual_interior_balance growing_actual_equal_balance)
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Exact private utility from compiled OneGrowing source 649185b0.
private theorem actual_fifteen_nongrowing_relation
    (t L v w x : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,v,w,x]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,v,w,x] (wordPrefix (columnSum e K) 4) 0 0 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 15 at he0
  have ho := forward_head_gt_ten_nongrowing q K hq (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  exact ⟨e,K,he,hKL,hw,hcols,ho,nongrowing_prefix q K 4 [15,v,w,x] hq hK ho hip⟩

-- Known high-second mode proof from OneGrowing 649185b0, header instance 11/15.
private theorem actual_seven_eleven_fifteen_growing_predecessor
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hzero : columnSum d L 0 = 7) (hsecond : columnSum d L 1 = v)
    (hv : v = 11 ∨ v = 15) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 4 ≤ K := by omega
  have h0 : nextColumns q K 0 = 7 := (hcols 0 (by omega)).trans hzero
  have h1 : nextColumns q K 1 = v := (hcols 1 (by omega)).trans hsecond
  have hone : DecimalDigits.carry q K = 1 := by
    by_cases ho : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
      obtain ⟨he0,he1,hp1⟩ := nongrowth_front_equations q K hq (by omega) ho
      have hb0 := DecimalDigits.carry_bounded q K hq.2.2.1 (K-1) (by omega)
      have hb1 := DecimalDigits.carry_bounded q K hq.2.2.1 (K-2) (by omega)
      have hq1 := hq.2.2.1 1 (by omega)
      have hs0 : q 0 = 3 := by omega
      have hs1 : 13 ≤ q 1 := by rcases hv with hv | hv <;> omega
      exact False.elim (actual_three_large_impossible (t-1) K e
        (by omega) (by omega) he hs0 hs1)
    · have hb := DecimalDigits.carry_bounded q K hq.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,hone] using hwidth
  exact ⟨e,K,he,hwidth,hcols,hone,hKL⟩


def AOneNGThird (p z b j : Nat) : Nat := (z+4*b+9*j+20*p-1)/2

theorem fifteen_aone_nongrowing_shape
    (p z b j u : Nat) (hp : p < 2) (hz : z < 2)
    (hb : b < 2) (hj : j < 2) (horder : z = 0 → b = 0 → j ≤ p)
    (s : List Nat) (h : NoOverflow [15,2+9*p,z+4*b+9*j,u] s 0 0) :
    ∃ w, s = [7,11+4*p,AOneNGThird p z b j,w] ∧
      (p = 0 → 0 < z+4*b) := by
  obtain ⟨A,B,C,D,x,y,v,n,hs,hA,hB,hC,_hD,hx,hy,hv,_hn,
    hy0,hv0,hy1,hv1,hy2,hv2,_hy3,_hv3⟩ :=
    nongrowing_four_view 15 (2+9*p) (z+4*b+9*j) u s h
  obtain ⟨hAe,hxe,_hAlow⟩ := nongrowing_inverse_unique 15 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hA7 : A = 7 := by simpa using hAe
  have hx1 : x = 1 := by simpa using hxe
  rcases hA7 with rfl
  rcases hx1 with rfl
  change 2+9*p = lowDigit B 0 + lowDigit B y at hv1
  have hfront : B = 11+4*p ∧ y = p := by
    have hpb : p = 0 ∨ p = 1 := by omega
    rcases hpb with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1 <;> omega
  obtain ⟨hBform,hyp⟩ := hfront
  have hBlow : SevenColumn.carry B 0 = 1 := by
    rw [hBform]
    simp only [SevenColumn.carry]
    omega
  change z+4*b+9*j = lowDigit C (SevenColumn.carry B 0) + lowDigit C v at hv2
  rw [hBlow] at hv2
  rw [hyp] at hy2
  have hzero : z+4*b+9*j = 0 → C = 9 ∧ p = 1 := by
    intro he
    rw [he] at hv2
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  have hCform : C = AOneNGThird p z b j := by
    by_cases he0 : z+4*b+9*j = 0
    · obtain ⟨hC9,hp1⟩ := hzero he0
      unfold AOneNGThird
      rw [he0,hp1,hC9]
    · by_cases he9 : z+4*b+9*j = 9
      · have hz0 : z = 0 := by omega
        have hb0 : b = 0 := by omega
        have hj1 : j = 1 := by omega
        have hp1 : p = 1 := by have hh := horder hz0 hb0; omega
        have hC14 : C = 14 := by
          rw [he9] at hv2
          rw [hp1] at hy2
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
          omega
        unfold AOneNGThird
        rw [he9,hp1,hC14]
      · obtain ⟨heq,_hport,_hlow⟩ :=
          nongrowing_inverse_unique (z+4*b+9*j) C 1 p v
            (by omega) (by omega) he9 hC (by decide) hv hy2 hv2
        unfold AOneNGThird
        omega
  have hpositive : p = 0 → 0 < z+4*b := by
    intro hp0
    by_cases hbase : z+4*b = 0
    · have hz0 : z = 0 := by omega
      have hb0 : b = 0 := by omega
      have hj0 : j = 0 := by have hh := horder hz0 hb0; omega
      have hbad := (hzero (by omega)).2
      omega
    · omega
  refine ⟨D,?_,hpositive⟩
  simpa only [hBform,hCform] using hs

theorem aone_ng_third_interval
    (p z b j : Nat) (hp : p < 2) (hz : z < 2)
    (hb : b < 2) (hj : j < 2) (hpj : p = 0 → j = 1) :
    4+4*p ≤ AOneNGThird p z b j ∧
      AOneNGThird p z b j ≤ 12+4*p := by
  by_cases hp0 : p = 0
  · have hj1 := hpj hp0
    simp only [AOneNGThird,hp0,hj1]
    omega
  · have hp1 : p = 1 := by omega
    simp only [AOneNGThird,hp1]
    omega

def SixteenAOneNextPorts
    (q : Nat → Nat) (K p z b j a l m n x w : Nat) : Prop :=
  a < 2 ∧ l < 2 ∧ m < 2 ∧ n < 2 ∧ w < 19 ∧
    DecimalDigits.carry q K = 1 ∧
    DecimalDigits.carry q 1 = 1 ∧
    DecimalDigits.carry q 2 = a ∧
    DecimalDigits.carry q 3 = l ∧
    DecimalDigits.carry q (K-1) = a ∧
    DecimalDigits.carry q (K-2) = l ∧
    DecimalDigits.carry q (K-3) = m ∧
    DecimalDigits.carry q (K-4) = n ∧
    wordPrefix q 4 =
      [16,4+4*p+9*a,AOneNGThird p z b j-(4+4*p)+9*l,w] ∧
    SevenColumn.carry (AOneNGThird p z b j-(4+4*p)+9*l) m = l ∧
    SevenColumn.carry w n = m ∧
    x = lowDigit w l +
      lowDigit (AOneNGThird p z b j-(4+4*p)+9*l) m ∧
    (AOneNGThird p z b j = 4+4*p → l ≤ a)

theorem aone_seven_growing_ports
    (K p z b j x : Nat) (q : Nat → Nat) (hK : 4 ≤ K)
    (hp : p < 2) (hz : z < 2) (hb : b < 2) (hj : j < 2)
    (ha : Admissible K q) (ho : DecimalDigits.carry q K = 1)
    (hprefix : wordPrefix (nextColumns q K) 4 =
      [7,11+4*p,AOneNGThird p z b j,x]) :
    ∃ a l m n w, SixteenAOneNextPorts q K p z b j a l m n x w ∧
      (p = 0 → j = 1) := by
  let a := DecimalDigits.carry q (K-1)
  let l := DecimalDigits.carry q (K-2)
  let m := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  let w := q 3
  have ha2 : a < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    dsimp [a]; omega
  have hl2 : l < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp [l]; omega
  have hm2 : m < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [m]; omega
  have hn2 : n < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]; omega
  have hw19 : w < 19 := by have h := ha.2.2.1 3 (by omega); dsimp [w]; omega
  obtain ⟨hhead,_htail⟩ := growing_four_frame 7 (11+4*p)
    (AOneNGThird p z b j) x (by decide) (by decide) q K ha hK ho hprefix
  have hq0 : q 0 = 16 := by simpa using hhead
  have hc1 : DecimalDigits.carry q 1 = 1 := by change (q 0+0)/10 = 1; rw [hq0]
  have hout1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have hout2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  have hout3 := congrArg (fun s : List Nat => s.getD 3 0) hprefix
  change nextColumns q K 1 = 11+4*p at hout1
  change nextColumns q K 2 = AOneNGThird p z b j at hout2
  change nextColumns q K 3 = x at hout3
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [show K-1+1 = K by omega]; exact ho
  have hemit1 : nextColumns q K 1 = 7+(4+4*p) := by omega
  obtain ⟨hq1,hc2⟩ := growing_actual_interior_balance q K 1 7 (4+4*p) 1
    ha (by decide) (by omega) ho (by omega) (by omega) (by decide) hq0 hc1 hu1 hemit1
  change q 1 = 4+4*p+9*a at hq1
  change DecimalDigits.carry q 2 = a at hc2
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [show K-2+1 = K-1 by omega]
  obtain ⟨hlower,_hupper⟩ := actual_growing_output_bound q K 2 (4+4*p) a
    (AOneNGThird p z b j) ha (by decide) (by omega) ho ha2 hq1 hc2 hu2 hout2
  have hpj : p = 0 → j = 1 := by
    intro hp0
    by_cases hj1 : j = 1
    · exact hj1
    · have hj0 : j = 0 := by omega
      simp only [AOneNGThird,hp0,hj0] at hlower
      omega
  obtain ⟨hmin,hmax⟩ := aone_ng_third_interval p z b j hp hz hb hj hpj
  have hstep : q 2 = AOneNGThird p z b j-(4+4*p)+9*l ∧
      DecimalDigits.carry q 3 = l ∧
      (AOneNGThird p z b j = 4+4*p → l ≤ a) := by
    by_cases heq : AOneNGThird p z b j = 4+4*p
    · have hemit : nextColumns q K 2 = 4+4*p := by omega
      obtain ⟨hs,hc,hle⟩ := growing_actual_equal_balance q K 2 (4+4*p) a
        ha (by decide) (by omega) ho ha2 hq1 hc2 hu2 hemit
      refine ⟨?_,hc,fun _ => hle⟩
      simpa only [heq,Nat.sub_self,Nat.zero_add] using hs
    · have hB : 1 ≤ AOneNGThird p z b j-(4+4*p) := by omega
      have hB8 : AOneNGThird p z b j-(4+4*p) ≤ 8 := by omega
      have hemit : nextColumns q K 2 =
          (4+4*p)+(AOneNGThird p z b j-(4+4*p)) := by omega
      obtain ⟨hs,hc⟩ := growing_actual_interior_balance q K 2 (4+4*p)
        (AOneNGThird p z b j-(4+4*p)) a ha (by decide) (by omega)
        ho hB hB8 ha2 hq1 hc2 hu2 hemit
      exact ⟨hs,hc,fun h => False.elim (heq h)⟩
  obtain ⟨hq2,hc3,horder⟩ := hstep
  have hrev2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [show K-1-2 = K-3 by omega,hq2] at hrev2
  have hy2 : SevenColumn.carry (AOneNGThird p z b j-(4+4*p)+9*l) m = l := hrev2.symm
  have hrev3 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [show K-1-3 = K-4 by omega] at hrev3
  have hy3 : SevenColumn.carry w n = m := hrev3.symm
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [show 2+1 = 3 by decide,show K-1-2 = K-3 by omega,hq2] at hdelay
  have hemit := folded_emission_overflow q K 3 (by omega) ho
  rw [hout3,hc3,hdelay] at hemit
  have hemit3 : x = lowDigit w l +
      lowDigit (AOneNGThird p z b j-(4+4*p)+9*l) m := hemit
  refine ⟨a,l,m,n,w,?_,hpj⟩
  refine ⟨ha2,hl2,hm2,hn2,hw19,ho,hc1,hc2,hc3,rfl,rfl,rfl,rfl,?_,hy2,hy3,hemit3,horder⟩
  rw [prefix_four,hq0,hq1,hq2]

def FifteenAOneNextHistory
    (t L p z b j u : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K x, SameNongrowingFourStep t L d e K
      [15,2+9*p,z+4*b+9*j,u] [7,11+4*p,AOneNGThird p z b j,x] ∧
    ∃ f H a l m n w, Canonical (orbit 196 ((t-1)-1)) f H ∧
      H+1 = K ∧ 4 ≤ H ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      SixteenAOneNextPorts (columnSum f H) H p z b j a l m n x w ∧
      (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b)

theorem actual_fifteen_aone_next_history
    (t L p z b j u : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hp : p < 2) (hz : z < 2) (hb : b < 2) (hj : j < 2)
    (horder : z = 0 → b = 0 → j ≤ p)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 4 = [15,2+9*p,z+4*b+9*j,u]) :
    FifteenAOneNextHistory t L p z b j u d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_fifteen_nongrowing_relation t L (2+9*p) (z+4*b+9*j) u d hL hd hprefix
  obtain ⟨x,hsource,hpositive⟩ :=
    fifteen_aone_nongrowing_shape p z b j u hp hz hb hj horder _ hno
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change columnSum e K 0 = 7 at he0
  change columnSum e K 1 = 11+4*p at he1
  obtain ⟨f,H,hf,hw2,hcols2,ho2,hHK⟩ :=
    actual_seven_eleven_fifteen_growing_predecessor (t-1) K (11+4*p) e
      (by omega) he he0 he1 (by omega)
  have hH : 4 ≤ H := by omega
  have hip := (image_four (columnSum f H) H K e (by omega) hcols2).trans hsource
  obtain ⟨a,l,m,n,w,hports,hpj⟩ := aone_seven_growing_ports H p z b j x
    (columnSum f H) hH hp hz hb hj (canonical_admissible _ _ _ hf) ho2 hip
  exact ⟨e,K,x,⟨he,hKL,hw,hcols,ho,hprefix,hsource,hno⟩,
    f,H,a,l,m,n,w,hf,hHK,hH,hw2,hcols2,hports,hpj,hpositive⟩

theorem fifteen_aone_next_width
    (L H z r b c p j k n0 a l m n x w : Nat)
    (q s : Nat → Nat) (hL : 5 ≤ L) (hH : 4 ≤ H) (hHL : H+1 = L)
    (hz : z < 2) (hr : r < 2) (hb : b < 2) (_hc : c < 2)
    (hq : Admissible L q) (hs : Admissible H s)
    (hfirst : AOneGrowingPorts q L z r b c p j k n0)
    (hsecond : SixteenAOneNextPorts s H p z b j a l m n x w)
    (hpj : p = 0 → j = 1) : 5 ≤ H := by
  by_cases hwide : 5 ≤ H
  · exact hwide
  · have hH4 : H = 4 := Nat.le_antisymm (by omega) hH
    have hL5 : L = 5 := by omega
    obtain ⟨hp,hj,hk,_hn0,_ho,_hc1,_hc2,_hc3,_hc4,_hr1,_hr2,_hr3,_hr4,
      hqprefix,hbc,_horder⟩ := hfirst
    obtain ⟨ha,hl,_hm,_hn,_hw,_hso,_hsc1,_hsc2,_hsc3,_hsr1,_hsr2,_hsr3,_hsr4,
      hsprefix,_hy2,_hy3,_hv3,_hso2⟩ := hsecond
    have hs1 := congrArg (fun t : List Nat => t.getD 1 0) hsprefix
    have hs2 := congrArg (fun t : List Nat => t.getD 2 0) hsprefix
    change s 1 = 4+4*p+9*a at hs1
    change s 2 = AOneNGThird p z b j-(4+4*p)+9*l at hs2
    have hsym := hs.2.2.2.1 1 (by omega)
    rw [show H-1-1 = 2 by omega,hs1,hs2] at hsym
    obtain ⟨hmin,hmax⟩ := aone_ng_third_interval p z b j hp hz hb hj hpj
    by_cases hp0 : p = 0
    · have hj1 := hpj hp0
      have hthird : AOneNGThird p z b j = 4+2*b := by
        simp only [AOneNGThird,hp0,hj1]
        omega
      rw [hthird,hp0] at hsym
      omega
    · have hp1 : p = 1 := by omega
      have hthird : AOneNGThird p z b j = 16 := by omega
      have hb1 : b = 1 := by
        simp only [AOneNGThird,hp1] at hthird
        omega
      have hc0 := hbc hb1
      have hq1 := congrArg (fun t : List Nat => t.getD 1 0) hqprefix
      have hq3 := congrArg (fun t : List Nat => t.getD 3 0) hqprefix
      change q 1 = 2+9*p at hq1
      change q 3 = (10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k at hq3
      have hsymq := hq.2.2.2.1 1 (by omega)
      rw [show L-1-1 = 3 by omega,hq1,hq3,hp1,hb1,hc0] at hsymq
      omega

def PZeroAOneFurtherHistory
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) : Prop :=
  PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
    ∃ e K f Q p j k n0,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
      Canonical (orbit 196 (t-9)) f Q ∧ Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧
      nextWidth (columnSum f Q) Q = K ∧
      (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
      AOneGrowingPorts (columnSum f Q) Q z r b c p j k n0 ∧
      ∃ g H x, SameNongrowingFourStep (t-9) Q f g H
        [15,2+9*p,z+4*b+9*j,(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k]
        [7,11+4*p,AOneNGThird p z b j,x] ∧
      ∃ h W a l m n w, Canonical (orbit 196 (t-11)) h W ∧
        W+1 = H ∧ W+5 = L ∧ 5 ≤ W ∧ t-11 < t ∧ W < L ∧
        nextWidth (columnSum h W) W = H ∧
        (∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i) ∧
        SixteenAOneNextPorts (columnSum h W) W p z b j a l m n x w ∧
        (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b)

theorem pzero_aone_further_history
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroActualSource t L J7 z r 1 b c n7 e7) :
    PZeroAOneFurtherHistory t L J7 z r b c n7 e7 := by
  obtain ⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,_ht,_hQLt,hw,hcols,hports⟩ :=
    pzero_aone_smaller_width_endpoint t L J7 z r b c n7 e7 history
  have hportskeep := hports
  obtain ⟨hp,hj,_hk,_hn0,_ho,_hc1,_hc2,_hc3,_hc4,_hr1,_hr2,_hr3,_hr4,
    hprefix,_hbc,horder⟩ := hports
  have hz : z < 2 := keep.2.2.2.1
  have hr : r < 2 := keep.2.2.2.2.1
  have hb : b < 2 := keep.2.2.2.2.2.1.2.1
  have hc : c < 2 := keep.2.2.2.2.2.1.2.2.1
  obtain ⟨g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,hW,hw2,hcols2,hnext,hpj,hpositive⟩ :=
    actual_fifteen_aone_next_history (t-9) Q p z b j
      ((10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k) f hQ hp hz hb hj horder hf hprefix
  have hHQ : H = Q := hng2.2.1
  have hWQ : W+1 = Q := by omega
  have hW5 := fifteen_aone_next_width Q W z r b c p j k n0 a l m n x w
    (columnSum f Q) (columnSum h W) hQ hW hWQ hz hr hb hc
    (canonical_admissible _ _ _ hf) (canonical_admissible _ _ _ hh)
    hportskeep hnext hpj
  have ht3 := actual_width_five_three (t-9) Q f hQ hf
  have htime : ((t-9)-1)-1 = t-11 := by omega
  rw [htime] at hh
  exact ⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,hw,hcols,hportskeep,
    g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,by omega,hW5,by omega,by omega,
    hw2,hcols2,hnext,hpj,hpositive⟩

#print axioms fifteen_aone_nongrowing_shape
#print axioms aone_ng_third_interval
#print axioms aone_seven_growing_ports
#print axioms actual_fifteen_aone_next_history
#print axioms fifteen_aone_next_width
#print axioms pzero_aone_further_history

end Actual196TwoFourteenPZeroAOne
