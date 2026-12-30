import P196.Actual196C2NineFourteenNineRestriction
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-!
The retained C2 row [2,8,14,13,5..8] cannot have a nongrowing
predecessor when its SAME nongrowing successor has fifth column at least 12.
The complete successor map is kept by the actual-history consumer.
No additional original entrance, time, or width hypothesis is introduced.
Three private frame utilities are exact zero-credit copies from source
3aa91d73aa8832718f17f5a3f65bdd2c9c97b1f7. All generic balances and
the actual head-one growing-predecessor theorem are reused.
-/
namespace Actual196C2TwoEightFourteenGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2NineFourteenNineRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_four_frame
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4 = [a,b,c,d]) :
    q 2 = c ∧ q 3 = d ∧
    DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) ∧
    DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  have hc3 : DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10 = _
    rw [h0,h1,h2]
    rfl
  have hc4 : DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = _
    rw [h3,hc3]
  exact ⟨h2,h3,hc3,hc4⟩

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi0 : 0<i) (hi : i<K)
    (ho : DecimalDigits.carry q K=1) :
    nextColumns q K i =
      lowDigit (q i) (DecimalDigits.carry q i) +
      lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi ho
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega, show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem two_eight_fourteen_thirteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,8,14,13] s 0 0) :
    s=[1,4,7,6] := by
  obtain ⟨a,b,c,d,p,q,r,z,hs,ha,hb,hc,hd,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 8 14 13 s h
  have h0 : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    constructor <;> omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : b=4 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    constructor <;> omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : c=7 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    constructor <;> omega
  rcases h2 with ⟨rfl,rfl⟩
  have h3 : d=6 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    constructor <;> omega
  rcases h3 with ⟨rfl,rfl⟩
  exact hs

private theorem one_four_seven_six_growing_source
    (s : List Nat) (h : OverflowTail [4,7,6] s 10 1 1) :
    ∃ a b c, a<2 ∧ b<2 ∧ c<2 ∧
      s=[3+9*a,4+9*b,2+9*c] := by
  obtain ⟨A,a,s1,hs1,hA,ha,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r,hr,hrev1⟩ := tail1.outer_carry
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 3 1 A a r
    (by decide) (by decide) (by decide) hA ha hr hy1 hv1 hrev1
  rw [hAlow,hAeq] at tail1
  obtain ⟨B,b,s2,hs2,hB,hb,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨z,hz,hrev2⟩ := tail2.outer_carry
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 3 4 a B b z
    (by decide) (by decide) ha hB hb hz hy2 hv2 hrev2
  rw [hBlow,hBeq] at tail2
  obtain ⟨C,c,s3,hs3,hC,hc,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨n,hn,hrev3⟩ := tail3.outer_carry
  obtain ⟨hCeq,_hClow⟩ := growing_source_balance 4 2 b C c n
    (by decide) (by decide) hb hC hc hn hy3 hv3 hrev3
  have hs3nil : s3=[] := List.length_eq_zero_iff.mp tail3.length_eq
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  rw [hs1,hs2,hs3,hs3nil,hAeq,hBeq,hCeq]

private theorem source_lower_four (a b c : Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) :
    SevenColumn.carry (2+9*c)
      (SevenColumn.carry (4+9*b)
        (SevenColumn.carry (3+9*a) (SevenColumn.carry 10 0)))=c := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  <;> rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rfl

private theorem maximum_two_fifth (c r a v : Nat)
    (hc : c<2) (hr : r<2) (ha : a<19) (hv : 12≤v)
    (he : v=lowDigit a c+lowDigit (2+9*c) r) :
    v=12 ∧ c=0 ∧ r=1 ∧ a=9 := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.lowDigit] at he
  <;> omega

private theorem source_nine_upper_one (r : Nat) (hr : r<2)
    (h : SevenColumn.carry 9 r=1) : r=1 := by
  simp only [SevenColumn.carry] at h
  omega

private theorem six_to_thirteen (r : Nat) (hr : r<2)
    (h : 13=lowDigit 6 0+lowDigit 6 r) : r=1 := by
  simp only [SevenColumn.lowDigit] at h
  omega

private theorem lower_zero_small_output (a r v : Nat)
    (ha : a<19) (hr : r<2) (hvlo : 5≤v) (hvhi : v≤8)
    (hupper : SevenColumn.carry a r=1)
    (he : v=lowDigit a 0+lowDigit a r) : 12≤a := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hupper he
  omega

private theorem twelve_small_output (r v : Nat)
    (hr : r<2) (hvlo : 5≤v)
    (he : v=lowDigit 12 0+lowDigit 12 r) : r=1 ∧ v=5 := by
  simp only [SevenColumn.lowDigit] at he
  omega

private theorem five_large_output (r v : Nat)
    (hr : r<2) (hvlo : 12≤v)
    (he : v=lowDigit 5 1+lowDigit 5 r) : r=1 := by
  simp only [SevenColumn.lowDigit] at he
  omega

private theorem small_upper_one (a r : Nat) (ha : a≤9) (hr : r<2)
    (h : SevenColumn.carry a r=1) : a=9 ∧ r=1 := by
  simp only [SevenColumn.carry] at h
  omega

theorem actual_one_four_seven_six_large_fifth
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,7,6])
    (hlarge : 12≤columnSum d L 4) :
    columnSum d L 4=12 ∧ columnSum d L 5≤9 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun s : List Nat => s.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,ho] using hwidth
  have hK : 6≤K := by omega
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have himage := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨hq0,htail⟩ := growing_four_frame 1 4 7 6
    (by decide) (by decide) q K ha (by omega) ho himage
  obtain ⟨a,b,c,hab,hbb,hcb,hs⟩ := one_four_seven_six_growing_source _ htail
  have hq1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have hq2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have hq3 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change q 1=3+9*a at hq1
  change q 2=4+9*b at hq2
  change q 3=2+9*c at hq3
  have hprefix : wordPrefix q 4=[10,3+9*a,4+9*b,2+9*c] := by
    rw [prefix_four,hq0,hq1,hq2,hq3]
  have hframe := prefix_four_frame q 10 (3+9*a) (4+9*b) (2+9*c) hprefix
  have hlower4 : DecimalDigits.carry q 4=c :=
    hframe.2.2.2.trans (source_lower_four a b c hab hbb hcb)
  have hr4bit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hq4bound : q 4<19 := by
    have h := ha.2.2.1 4 (by omega)
    omega
  have he4 := growing_emission q K 4 ha (by decide) (by omega) ho
  change nextColumns q K 4=
    lowDigit (q 4) (DecimalDigits.carry q 4)+
      lowDigit (q 3) (DecimalDigits.carry q (K-4)) at he4
  rw [hcols 4 (by omega),hlower4,hq3] at he4
  obtain ⟨hd4,hc0,hr4,hq4⟩ := maximum_two_fifth c
    (DecimalDigits.carry q (K-4)) (q 4) (columnSum d L 4)
    hcb (by omega) hq4bound hlarge he4
  have hlower4zero : DecimalDigits.carry q 4=0 := hlower4.trans hc0
  have hr5bit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (by omega)
  have hreverse := reverse_frame q K 4 ha (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (K-5))=
    DecimalDigits.carry q (K-4) at hreverse
  rw [hq4,hr4] at hreverse
  have hr5 := source_nine_upper_one (DecimalDigits.carry q (K-5))
    (by omega) hreverse
  have hlower5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hq4,hlower4zero]
    rfl
  have he5 := growing_emission q K 5 ha (by decide) (by omega) ho
  change nextColumns q K 5=
    lowDigit (q 5) (DecimalDigits.carry q 5)+
      lowDigit (q 4) (DecimalDigits.carry q (K-5)) at he5
  rw [hcols 5 (by omega),hlower5,hq4,hr5] at he5
  have hsmall : lowDigit (q 5) 0<10 := Nat.mod_lt _ (by decide)
  have hd5 : columnSum d L 5≤9 := by
    change columnSum d L 5=lowDigit (q 5) 0 at he5
    omega
  exact ⟨hd4,hd5⟩

private theorem zero_upper_one_impossible (r : Nat) (hr : r<2)
    (h : SevenColumn.carry 0 r=1) : False := by
  simp only [SevenColumn.carry] at h
  omega

theorem actual_two_eight_fourteen_thirteen_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,8,14,13])
    (hvlo : 5≤columnSum d L 4) (hvhi : columnSum d L 4≤8)
    (hn : DecimalDigits.carry (columnSum d L) L=0)
    (hout : 12≤nextColumns (columnSum d L) L 4) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have ha : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  refine ⟨e,K,he,hw,hcols,?_⟩
  by_cases hzero : DecimalDigits.carry (columnSum e K) K=0
  · have hKL : K=L := by simpa [nextWidth,hzero] using hw
    subst K
    let q := columnSum e L
    let r := columnSum d L
    have hqa : Admissible L q := ha
    have hra : Admissible L r := canonical_admissible _ _ _ hd
    have hqcols : ∀ i, i<L → nextColumns q L i=r i := hcols
    have himage := (image_four q L L d (by omega) hcols).trans hp
    have hno := nongrowing_prefix q L 4 [2,8,14,13]
      hqa (by omega) hzero himage
    have hqprefix := two_eight_fourteen_thirteen_nongrowing_source _ hno
    have hqframe := prefix_four_frame q 1 4 7 6 hqprefix
    have hq3 : q 3=6 := hqframe.2.1
    have hql3 : DecimalDigits.carry q 3=0 := hqframe.2.2.1
    have hql4 : DecimalDigits.carry q 4=0 := hqframe.2.2.2
    have hrframe := prefix_four_frame r 2 8 14 13 hp
    have hr3 : r 3=13 := hrframe.2.1
    have hrl4 : DecimalDigits.carry r 4=1 := hrframe.2.2.2
    have hqr4bit := DecimalDigits.carry_bounded q L hqa.2.2.1 (L-4) (by omega)
    have hqe3 := nongrowing_emission q L 3 hqa (by omega) hzero
    change nextColumns q L 3=
      lowDigit (q 3) (DecimalDigits.carry q 3)+
        lowDigit (q 3) (DecimalDigits.carry q (L-4)) at hqe3
    rw [hqcols 3 (by omega),hr3,hq3,hql3] at hqe3
    have hqr4 := six_to_thirteen (DecimalDigits.carry q (L-4))
      (by omega) hqe3
    have hqr5bit := DecimalDigits.carry_bounded q L hqa.2.2.1 (L-5) (by omega)
    have hqreverse4 := reverse_frame q L 4 hqa (by omega)
    change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
      DecimalDigits.carry q (L-4) at hqreverse4
    rw [hqr4] at hqreverse4
    have hq4bound : q 4<19 := by
      have h := hqa.2.2.1 4 (by omega)
      omega
    have hqe4 := nongrowing_emission q L 4 hqa (by omega) hzero
    change nextColumns q L 4=
      lowDigit (q 4) (DecimalDigits.carry q 4)+
        lowDigit (q 4) (DecimalDigits.carry q (L-5)) at hqe4
    rw [hqcols 4 (by omega),hql4] at hqe4
    have hq4large := lower_zero_small_output (q 4)
      (DecimalDigits.carry q (L-5)) (r 4) hq4bound (by omega)
      hvlo hvhi hqreverse4 hqe4
    obtain ⟨hq4,hq5small⟩ := actual_one_four_seven_six_large_fifth
      (t-1) L e hL he hqprefix hq4large
    change q 4=12 at hq4
    change q 5≤9 at hq5small
    rw [hq4] at hqe4
    obtain ⟨hqr5,hr4⟩ := twelve_small_output
      (DecimalDigits.carry q (L-5)) (r 4) (by omega) hvlo hqe4
    have hql5 : DecimalDigits.carry q 5=1 := by
      change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=1
      rw [hq4,hql4]
      rfl
    have hqr6bit := DecimalDigits.carry_bounded q L hqa.2.2.1 (L-6) (by omega)
    have hqreverse5 := reverse_frame q L 5 hqa (by omega)
    change SevenColumn.carry (q 5) (DecimalDigits.carry q (L-6))=
      DecimalDigits.carry q (L-5) at hqreverse5
    rw [hqr5] at hqreverse5
    obtain ⟨hq5,hqr6⟩ := small_upper_one (q 5)
      (DecimalDigits.carry q (L-6)) hq5small (by omega) hqreverse5
    have hqe5 := nongrowing_emission q L 5 hqa (by omega) hzero
    change nextColumns q L 5=
      lowDigit (q 5) (DecimalDigits.carry q 5)+
        lowDigit (q 5) (DecimalDigits.carry q (L-6)) at hqe5
    rw [hqcols 5 (by omega),hq5,hql5,hqr6] at hqe5
    have hr5 : r 5=0 := hqe5
    have hrr5bit := DecimalDigits.carry_bounded r L hra.2.2.1 (L-5) (by omega)
    have hre4 := nongrowing_emission r L 4 hra (by omega) hn
    change nextColumns r L 4=
      lowDigit (r 4) (DecimalDigits.carry r 4)+
        lowDigit (r 4) (DecimalDigits.carry r (L-5)) at hre4
    rw [hr4,hrl4] at hre4
    have hrr5 := five_large_output (DecimalDigits.carry r (L-5))
      (nextColumns r L 4) (by omega) hout hre4
    have hrr6bit := DecimalDigits.carry_bounded r L hra.2.2.1 (L-6) (by omega)
    have hrreverse5 := reverse_frame r L 5 hra (by omega)
    change SevenColumn.carry (r 5) (DecimalDigits.carry r (L-6))=
      DecimalDigits.carry r (L-5) at hrreverse5
    rw [hr5,hrr5] at hrreverse5
    exact False.elim (zero_upper_one_impossible
      (DecimalDigits.carry r (L-6)) (by omega) hrreverse5)
  · have hbit := DecimalDigits.carry_bounded (columnSum e K) K ha.2.2.1 K
      (Nat.le_refl K)
    omega

def NineFourteenNineGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ a b, Canonical (orbit 196 (t-1)) a L ∧
    Canonical (orbit 196 (t-2)) b L ∧
    nextWidth (columnSum a L) L=L ∧
    (∀ i, i<L → nextColumns (columnSum a L) L i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum a L) L=0 ∧
    wordPrefix (columnSum a L) 4=[4,17,9,7] ∧
    DecimalDigits.carry (columnSum a L) (L-4)=1 ∧
    12≤columnSum a L 4 ∧ columnSum a L 4≤17 ∧
    nextWidth (columnSum b L) L=L ∧
    (∀ i, i<L → nextColumns (columnSum b L) L i=columnSum a L i) ∧
    DecimalDigits.carry (columnSum b L) L=0 ∧
    wordPrefix (columnSum b L) 4=[2,8,14,13] ∧
    DecimalDigits.carry (columnSum b L) (L-4)=0 ∧
    5≤columnSum b L 4 ∧ columnSum b L 4≤8 ∧
    ∃ e K, Canonical (orbit 196 (t-3)) e K ∧
      6≤K ∧ K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum b L i) ∧
      DecimalDigits.carry (columnSum e K) K=1

theorem refine_nine_fourteen_nine_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (h : NineFourteenNineEarlierHistory t L d) :
    NineFourteenNineGrowingHistory t L d := by
  obtain ⟨a,b,ha,hb,hwA,hcolsA,hnA,hpA,hrA,hloA,hhiA,
    hwB,hcolsB,hnB,hpB,hrB,hloB,hhiB⟩ := h
  have hout : 12≤nextColumns (columnSum b L) L 4 := by
    rw [hcolsB 4 (by omega)]
    exact hloA
  obtain ⟨e,K,he,hwE,hcolsE,hoE⟩ :=
    actual_two_eight_fourteen_thirteen_growing_predecessor
      (t-2) L b hL hb hpB hloB hhiB hnB hout
  have hKL : K+1=L := by simpa [nextWidth,hoE] using hwE
  have heTime : Canonical (orbit 196 (t-3)) e K := by
    simpa only [show (t-2)-1=t-3 by omega] using he
  exact ⟨a,b,ha,hb,hwA,hcolsA,hnA,hpA,hrA,hloA,hhiA,
    hwB,hcolsB,hnB,hpB,hrB,hloB,hhiB,
    e,K,heTime,by omega,hKL,hwE,hcolsE,hoE⟩

theorem nine_fourteen_nine_growing_preserves_history
    (t L : Nat) (d : Nat → Nat)
    (h : NineFourteenNineGrowingHistory t L d) :
    NineFourteenNineEarlierHistory t L d := by
  obtain ⟨a,b,ha,hb,hwA,hcolsA,hnA,hpA,hrA,hloA,hhiA,
    hwB,hcolsB,hnB,hpB,hrB,hloB,hhiB,_earlier⟩ := h
  exact ⟨a,b,ha,hb,hwA,hcolsA,hnA,hpA,hrA,hloA,hhiA,
    hwB,hcolsB,hnB,hpB,hrB,hloB,hhiB⟩

#print axioms actual_one_four_seven_six_large_fifth
#print axioms actual_two_eight_fourteen_thirteen_growing_predecessor
#print axioms refine_nine_fourteen_nine_growing_history
#print axioms nine_fourteen_nine_growing_preserves_history

end Actual196C2TwoEightFourteenGrowing
