import P196.Direct196Overflow.BThreeFourNineReturn
import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-! SOURCE_ONLY_UNCOMPILED. Arbitrary-fourth actual1018/59 continuation.
The supplied current row is unchanged. Both original59 incoming modes and
all coefficient-nine alternatives are retained before the accepted actual2149
exclusion. No structured fourth, width-seven or age premise is introduced.
Fourteen literal private utilities have zero new mathematical credit.
No native invocation, transition query, accepted-proof replay or restoration.
-/
namespace Direct196Overflow.BTenEighteenZeroNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_three growing_four_frame
   growing_actual_interior_balance actual_width_five_three)
open Actual196FourteenSourceEighteenZeroReturn
  (mode_ten_eighteen_four actual_two_fourteen_nine_impossible)
open Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private def NgCell (x lo hi y a b : Nat) : Prop :=
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b

private theorem ng_cell
    (p : Nat → Nat) (L i lo hi y : Nat)
    (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0)
    (hl : carry p i = lo) (hh : carry p (L-i) = hi)
    (hy : nextColumns p L i = y) :
    NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1))) := by
  have hind : L-1-i = L-(i+1) := by omega
  have ht := folded_carry_transition p L i hfit ha.2.2.2.1
  have he := next_column_no_overflow p L i hfit ha.2.2.2.1 hng
  refine ⟨ha.2.2.1 i hfit,
    carry_bounded p L ha.2.2.1 (i+1) (by omega),
    carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1)), ?_, ?_, ?_⟩
  · simpa only [hl] using ht.1
  · simpa only [hind, hh] using ht.2
  · simpa only [hind, hl, hh, hy] using he

private theorem growing_emission
    (p : Nat → Nat) (L i : Nat) (ha : Admissible L p)
    (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :
    nextColumns p L i =
      (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by
  have hprev : i-1 < L := by omega
  have hdelay := folded_delay_update p L (i-1) hprev ha.2.2.2.1
  have hi1 : i-1+1 = i := by omega
  have hi2 : L-1-(i-1) = L-i := by omega
  rw [hi1, hi2] at hdelay
  have he := folded_emission_overflow p L i hfit hg
  rw [hdelay] at he
  exact he

private theorem actual_width_at_least_three
    (t n : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d n) : 3≤n := by
  obtain ⟨e,K,he,lower,_upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have width : n=K :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hcan he).1
  omega

private theorem prefix_three_four
    (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3 = [a,b,c]) :
    wordPrefix q 4 = [a,b,c,q 3] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  rw [prefix_four,h0,h1,h2]

private theorem ng_zero_zero_zero (x a b : Nat)
    (h : NgCell x 0 0 0 a b) : x=0 ∧ a=0 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_zero_eighteen (x a b : Nat)
    (h : NgCell x 0 0 18 a b) : x=9 ∧ a=0 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem ng_zero_one_zero (x a b : Nat)
    (h : NgCell x 0 1 0 a b) : x=10 ∧ a=1 ∧ b=0 := by
  obtain ⟨_x,_a,_b,_lo,_hi,_y⟩ := h
  omega

private theorem actual_room_five_of_three
    (t n a b c : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[a,b,c])
    (outer : a≠c) (middle : b≠c) : 5≤n := by
  have room3 := actual_width_at_least_three t n d can
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have h0 : columnSum d n 0=a := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=b := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=c := congrArg (fun xs : List Nat => xs.getD 2 0) head
  by_cases wide : 5≤n
  · exact wide
  · have widthCases : n=3 ∨ n=4 := by omega
    rcases widthCases with three | four
    · have reflected := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=2 by omega,h0,h2] at reflected
      exact False.elim (outer reflected)
    · have reflected := ad.2.2.2.1 1 (by omega)
      rw [show n-1-1=2 by omega,h1,h2] at reflected
      exact False.elim (middle reflected)

private theorem nongrowing_next_cut
    (q : Nat → Nat) (K i lo hi : Nat)
    (zero : carry q K=0) (low : carry q (i+1)=lo)
    (high : carry q (K-(i+1))=hi) :
    actualState K q (i+1)=⟨0,lo,hi,-1,true⟩ := by
  have started : decide (0<i+1)=true := by simp
  simp only [actualState,zero,if_pos rfl,low,high,started] <;> rfl

private theorem growing_next_cut
    (q : Nat → Nat) (n i lo hi delay : Nat) (ha : Admissible n q) (room : i<n)
    (one : carry q n=1) (low : carry q (i+1)=lo) (high : carry q (n-(i+1))=hi)
    (digit : (q i+hi)%10=delay) :
    actualState n q (i+1)=⟨1,lo,hi,Int.ofNat delay,true⟩ := by
  have update := folded_delay_update q n i room ha.2.2.2.1
  rw [show n-1-i=n-(i+1) by omega,high,digit] at update
  have started : decide (0<i+1)=true := by simp
  simp only [actualState,one,show ¬(1:Nat)=0 by decide,if_false,low,high,update,started] <;> rfl

private theorem ng_old_inverse
    (x lo hi y a b : Nat) (h : NgCell x lo hi y a b)
    (positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) :
    x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi := by
  obtain ⟨hx,_ha,hb,low,high,balance⟩ := h
  have reverse : SevenColumn.carry x b=hi := high.symm
  have emission : y=SevenColumn.lowDigit x lo+SevenColumn.lowDigit x b := by
    simp only [SevenColumn.lowDigit]
    omega
  obtain ⟨source,far,next⟩ := nongrowing_inverse_unique
    y x lo hi b positive bound notNine (by omega) lobit (by omega) reverse emission
  have nextLow : a=hi := by
    change (x+lo)/10=hi at next
    exact low.trans next
  exact ⟨source,far,nextLow⟩

private theorem ng_zero_zero_nine_bit
    (x a b z : Nat) (zbit : z<2) (h : NgCell x 0 0 (9*z) a b) :
    x=4*z ∧ a=0 ∧ b=z := by
  rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  · obtain ⟨source,low,far⟩ := ng_zero_zero_zero x a b (by simpa using h)
    exact ⟨by simpa using source,low,far⟩
  · obtain ⟨_hx,_ha,_hb,_low,_high,_balance⟩ := h
    omega

private theorem ng_0_1_9 (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    (x=9 ∧ a=0 ∧ b=1) ∨ (x=14 ∧ a=1 ∧ b=1) := by
  obtain ⟨_xb,_ab,_bb,_low,_high,_emitted⟩ := h
  omega

private theorem ng_zero_one_nine (x a b : Nat)
    (h : NgCell x 0 1 9 a b) :
    b=1 ∧ ((x=9 ∧ a=0) ∨ (x=14 ∧ a=1)) := by
  rcases ng_0_1_9 x a b h with ⟨hx,ha,hb⟩ | ⟨hx,ha,hb⟩
  · exact ⟨hb,Or.inl ⟨hx,ha⟩⟩
  · exact ⟨hb,Or.inr ⟨hx,ha⟩⟩

private theorem ng_one_one_zero (x a b : Nat)
    (h : NgCell x 1 1 0 a b) : x=9 ∧ a=1 ∧ b=1 := by
  obtain ⟨_hx,_ha,_hb,_low,_high,_balance⟩ := h
  omega

/-- The second growing cell uses the accepted interior-balance supplier.
Only its remaining zero-balance third cell is new here. -/
private theorem growing_five_nine_last
    (B a b f z : Nat)
    (hB : B≤18) (ha : a<2) (hb : b<2) (hf : f<2) (hz : z<2)
    (emit : 4*z=(B+a)%10+(4+9*a+b)%10)
    (back : b=(B+f)/10) :
    z=1 ∧ B=9*b ∧ b≤a ∧ b≤f ∧ (B+a)/10=b := by
  have bounds : 10*b≤B+f ∧ B+f<10*(b+1) := by
    have remainder := Nat.mod_lt (B+f) (by decide : 0<10)
    have decomposition := Nat.mod_add_div (B+f) 10
    rw [←back] at decomposition
    omega
  clear back
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  · simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.reduceMod] at emit bounds
    have small : B<10 := by omega
    rw [Nat.mod_eq_of_lt small] at emit
    have B0 : B=0 := by omega
    subst B
    exact ⟨by omega,rfl,by omega,by omega,rfl⟩
  · simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,
      Nat.reduceAdd,Nat.reduceMod] at emit bounds
    omega
  · simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,
      Nat.reduceAdd,Nat.reduceMod] at emit bounds
    have z1 : z=1 := by omega
    have remainder : (B+1)%10=1 := by omega
    have decomposition := Nat.mod_add_div (B+1) 10
    have quotientBound : (B+1)/10≤1 := by omega
    have B0 : B=0 := by omega
    subst B
    exact ⟨z1,rfl,by omega,by omega,rfl⟩
  · simp only [Nat.mul_one,Nat.reduceAdd,Nat.reduceMod] at emit bounds
    have z1 : z=1 := by omega
    have remainder : (B+1)%10=0 := by omega
    have lower : 9≤B := by omega
    have quotient : (B+1)/10=1 := by omega
    have decomposition := Nat.mod_add_div (B+1) 10
    have B9 : B=9 := by omega
    subst B
    exact ⟨z1,rfl,by omega,by omega,rfl⟩

private theorem nongrowing_ten_eighteen_ports
    (q : Nat → Nat) (K z : Nat) (ha : Admissible K q) (room : 3≤K)
    (zbit : z<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[10,18,9*z]) :
    wordPrefix q 3=[5,9,4*z] ∧
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=0 ∧
    carry q 3=0 ∧ carry q (K-3)=z := by
  have y0 : nextColumns q K 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=18 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=9*z := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have c0 := ng_cell q K 0 0 0 10 ha (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨h0,hf1,low1⟩ := ng_old_inverse (q 0) 0 0 10
    (carry q 1) (carry q (K-1)) c0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=5 := by simpa using h0
  have far1 : carry q (K-1)=0 := by simpa using hf1
  have c1 := ng_cell q K 1 0 0 18 ha (by omega) zero low1 far1 y1
  obtain ⟨q1,low2,far2⟩ := ng_zero_zero_eighteen
    (q 1) (carry q 2) (carry q (K-2)) c1
  have c2 := ng_cell q K 2 0 0 (9*z) ha (by omega) zero low2 far2 y2
  obtain ⟨q2,low3,far3⟩ := ng_zero_zero_nine_bit
    (q 2) (carry q 3) (carry q (K-3)) z zbit c2
  have source : wordPrefix q 3=[5,9,4*z] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_five_nine_ports
    (q : Nat → Nat) (K z : Nat) (ha : Admissible K q) (room : 3≤K)
    (zbit : z<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[5,9,4*z]) :
    carry q 1=0 ∧ carry q (K-1)=1 ∧
    ((wordPrefix q 3=[2,9,10+2*z] ∧
      carry q 2=0 ∧ carry q (K-2)=1 ∧
      carry q 3=1 ∧ carry q (K-3)=0) ∨
     (wordPrefix q 3=[2,14,9+2*z] ∧
      carry q 2=1 ∧ carry q (K-2)=1 ∧
      carry q 3=1 ∧ carry q (K-3)=1)) := by
  have y0 : nextColumns q K 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=4*z := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have c0 := ng_cell q K 0 0 0 5 ha (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨h0,hf1,low1⟩ := ng_old_inverse (q 0) 0 0 5
    (carry q 1) (carry q (K-1)) c0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=2 := by simpa using h0
  have far1 : carry q (K-1)=1 := by simpa using hf1
  have c1 := ng_cell q K 1 0 1 9 ha (by omega) zero low1 far1 y1
  obtain ⟨far2,branches⟩ := ng_zero_one_nine (q 1)
    (carry q 2) (carry q (K-2)) c1
  refine ⟨low1,far1,?_⟩
  rcases branches with ⟨q1,low2⟩ | ⟨q1,low2⟩
  · left
    have c2 := ng_cell q K 2 0 1 (4*z) ha (by omega) zero low2 far2 y2
    have last : q 2=10+2*z ∧ carry q 3=1 ∧ carry q (K-3)=0 := by
      rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
      · obtain ⟨h,lo,hi⟩ := ng_zero_one_zero (q 2)
          (carry q 3) (carry q (K-3)) c2
        exact ⟨by simpa using h,lo,hi⟩
      · obtain ⟨h,hi,lo⟩ := ng_old_inverse (q 2) 0 1 4
          (carry q 3) (carry q (K-3)) c2
          (by decide) (by decide) (by decide) (by decide)
        exact ⟨by simpa using h,lo,by simpa using hi⟩
    obtain ⟨q2,low3,far3⟩ := last
    exact ⟨by rw [prefix_three,q0,q1,q2],low2,far2,low3,far3⟩
  · right
    have c2 := ng_cell q K 2 1 1 (4*z) ha (by omega) zero low2 far2 y2
    have last : q 2=9+2*z ∧ carry q 3=1 ∧ carry q (K-3)=1 := by
      rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
      · obtain ⟨h,lo,hi⟩ := ng_one_one_zero (q 2)
          (carry q 3) (carry q (K-3)) c2
        exact ⟨by simpa using h,lo,hi⟩
      · obtain ⟨h,hi,lo⟩ := ng_old_inverse (q 2) 1 1 4
          (carry q 3) (carry q (K-3)) c2
          (by decide) (by decide) (by decide) (by decide)
        exact ⟨by simpa using h,lo,by simpa using hi⟩
    obtain ⟨q2,low3,far3⟩ := last
    exact ⟨by rw [prefix_three,q0,q1,q2],low2,far2,low3,far3⟩

private theorem growing_five_nine_ports
    (q : Nat → Nat) (K z : Nat) (ha : Admissible K q) (room : 4≤K)
    (zbit : z<2) (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 3=[5,9,4*z]) :
    z=1 ∧ ∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2 ∧ b≤a ∧ b≤f ∧
    wordPrefix q 3=[14,4+9*a,9*b] ∧
    carry q 1=1 ∧ carry q (K-1)=a ∧
    carry q 2=a ∧ carry q (K-2)=b ∧
    carry q 3=b ∧ carry q (K-3)=f ∧
    SevenColumn.carry (9*b) f=b := by
  have y0 : nextColumns q K 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=4*z := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 := prefix_three_four (nextColumns q K) 5 9 (4*z) head
  obtain ⟨q0,_tail⟩ := growing_four_frame 5 9 (4*z) (nextColumns q K 3)
    (by decide) (by decide) q K ha room one head4
  change q 0=14 at q0
  have low1 : carry q 1=1 := by change (q 0+0)/10=1; rw [q0]
  let a := carry q (K-1)
  let b := carry q (K-2)
  let f := carry q (K-3)
  have abit : a<2 := by have h:=carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1); omega
  have bbit : b<2 := by have h:=carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2); omega
  have fbit : f<2 := by have h:=carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3); omega
  have upper1 : carry q (K-1+1)=1 := by rw [show K-1+1=K by omega]; exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 5 4 1 ha
    (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 y1
  change q 1=4+9*a at q1
  change carry q 2=a at low2
  have emit : 4*z=(q 2+a)%10+(4+9*a+b)%10 := by
    have h:=growing_emission q K 2 ha (by decide) (by omega) one
    rw [y2,low2,q1] at h
    exact h
  have reverse : b=(q 2+f)/10 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega] at h
    exact h
  obtain ⟨z1,q2,ba,bf,quotient⟩ := growing_five_nine_last
    (q 2) a b f z (ha.2.2.1 2 (by omega)) abit bbit fbit zbit emit reverse
  have low3 : carry q 3=b := by
    change (q 2+carry q 2)/10=b
    rw [low2]
    exact quotient
  have source : wordPrefix q 3=[14,4+9*a,9*b] := by rw [prefix_three,q0,q1,q2]
  have back : SevenColumn.carry (9*b) f=b := by
    change (9*b+f)/10=b
    rw [q2] at reverse
    exact reverse.symm
  exact ⟨z1,a,b,f,abit,bbit,fbit,ba,bf,source,low1,rfl,low2,rfl,low3,rfl,back⟩

private theorem growing_five_nine_fourth_bound
    (X b f : Nat) (bbit : b<2) (fbit : f<2) (bf : b≤f) :
    (X+b)%10+(9*b+f)%10≤10 := by
  have remainder := Nat.mod_lt (X+b) (by decide : 0<10)
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  · simp only [Nat.add_zero,Nat.mul_zero,Nat.zero_add] at *
    rw [Nat.mod_eq_of_lt (show f<10 by omega)]
    omega
  · have f1 : f=1 := by omega
    subst f
    simp only [Nat.mul_one,Nat.reduceAdd,Nat.reduceMod]
    omega

-- PUBLIC CONTRACTS FOLLOW
def FiveNineEarlierAt (t n z : Nat) (d : Nat → Nat) : Prop :=
  5≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R=n ∧ carry (columnSum r R) R=0 ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
      actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
      ((wordPrefix (columnSum r R) 3=[2,9,10+2*z] ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
        carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
        actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
        (R=5 ∨ 7≤R)) ∨
       (z=1 ∧ 6≤R ∧ wordPrefix (columnSum r R) 3=[2,14,11] ∧
        carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
        carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1 ∧
        actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,1,1,-1,true⟩))) ∨
     (R+1=n ∧ carry (columnSum r R) R=1 ∧ z=1 ∧
      ∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2 ∧ b≤a ∧ b≤f ∧
      wordPrefix (columnSum r R) 3=[14,4+9*a,9*b] ∧
      carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
      carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
      carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=f ∧
      SevenColumn.carry (9*b) f=b ∧
      actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (4+a),true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((4+9*a+b)%10),true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,b,f,Int.ofNat ((9*b+f)%10),true⟩ ∧
      (R=5 → b=0 ∧ f=a) ∧ (R=6 → f=b) ∧
      columnSum d n 3=(columnSum r R 3+b)%10+(9*b+f)%10 ∧
      columnSum d n 3≤10))

def TenEighteenEarlierAt (t n z : Nat) (d : Nat → Nat) : Prop :=
  5≤n ∧ 5≤t ∧ (z=1 → 6≤n) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 5≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[5,9,4*z] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=z ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,z,-1,true⟩ ∧
    SevenColumn.NoOverflow [10,18,9*z,columnSum d n 3]
      (wordPrefix (columnSum r R) 4) 0 0 ∧
    FiveNineEarlierAt (t-1) R z r ∧
    ∃ c : Nat,c<2 ∧ carry (columnSum r R) (R-4)=c ∧
      SevenColumn.carry (columnSum r R 3) c=z ∧
      columnSum d n 3=columnSum r R 3%10+(columnSum r R 3+c)%10 ∧
      actualState R (columnSum r R) 4=⟨0,columnSum r R 3/10,c,-1,true⟩

/-- Complete arbitrary-fourth actual59 classification. The neutral-nine
fourteen-source is removed only at z=0, by the existing actual2149 theorem. -/
theorem previous_five_nine_zero_or_four
    (t n z : Nat) (d : Nat → Nat) (zbit : z<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[5,9,4*z]) :
    FiveNineEarlierAt t n z d := by
  have room := actual_room_five_of_three t n 5 9 (4*z) d can head
    (by omega) (by omega)
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have room4 : 4≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  have modes : carry q R=0 ∨ carry q R=1 := by
    have h:=carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
    omega
  rcases modes with zero | one
  · have width : R=n := by simpa [nextWidth,zero] using next
    have roomR : 5≤R := by omega
    have priorClock := actual_width_five_three (t-1) R r roomR canR
    have clock4 : 4≤t := by omega
    obtain ⟨low1,far1,branches⟩ :=
      nongrowing_five_nine_ports q R z adR (by omega) zbit zero image
    have cut1 := nongrowing_next_cut q R 0 0 1 zero low1 far1
    refine ⟨room,clock4,r,R,canR,adR,roomR,next,mapR,
      Or.inl ⟨width,zero,low1,far1,cut1,?_⟩⟩
    rcases branches with
      ⟨source,low2,far2,low3,far3⟩ | ⟨source,low2,far2,low3,far3⟩
    · have cut2 := nongrowing_next_cut q R 1 0 1 zero low2 far2
      have cut3 := nongrowing_next_cut q R 2 1 0 zero low3 far3
      have sizes : R=5 ∨ 7≤R := by
        by_cases small : R=5
        · exact Or.inl small
        · right
          by_cases wide : 7≤R
          · exact wide
          · have six : R=6 := by omega
            rw [show R-3=3 by omega,low3] at far3
            omega
      exact Or.inl ⟨source,low2,far2,low3,far3,cut2,cut3,sizes⟩
    · have z1 : z=1 := by
        by_cases z0 : z=0
        · have bad : wordPrefix q 3=[2,14,9] := by
            simpa only [z0,Nat.mul_zero,Nat.add_zero] using source
          have bad4 := prefix_three_four q 2 14 9 bad
          exact False.elim (actual_two_fourteen_nine_impossible
            (t-1) R (q 3) r roomR canR bad4)
        · omega
      have fixed : wordPrefix q 3=[2,14,11] := by
        simpa only [z1,Nat.mul_one,Nat.reduceAdd] using source
      have q2 : q 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) fixed
      have room6 : 6≤R := by
        by_cases wide : 6≤R
        · exact wide
        · have five : R=5 := by omega
          have center := adR.2.2.2.2 2 (by omega) (by omega)
          rw [q2] at center
          omega
      have cut2 := nongrowing_next_cut q R 1 1 1 zero low2 far2
      have cut3 := nongrowing_next_cut q R 2 1 1 zero low3 far3
      exact Or.inr ⟨z1,room6,fixed,low2,far2,low3,far3,cut2,cut3⟩
  · have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨z1,a,b,f,abit,bbit,fbit,ba,bf,source,low1,far1,low2,far2,low3,far3,back⟩ :=
      growing_five_nine_ports q R z adR room4 zbit one image
    have q0 : q 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=4+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=9*b := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have roomR : 5≤R := by
      by_cases wide : 5≤R
      · exact wide
      · have four : R=4 := by omega
        have reflected := adR.2.2.2.1 1 (by omega)
        rw [show R-1-1=2 by omega,q1,q2] at reflected
        omega
    have priorClock := actual_width_five_three (t-1) R r roomR canR
    have clock4 : 4≤t := by omega
    have cut1 := growing_next_cut q R 0 1 a (4+a) adR (by omega)
      one low1 far1 (by rw [q0]; omega)
    have cut2 := growing_next_cut q R 1 a b ((4+9*a+b)%10) adR (by omega)
      one low2 far2 (by rw [q1])
    have cut3 := growing_next_cut q R 2 b f ((9*b+f)%10) adR (by omega)
      one low3 far3 (by rw [q2])
    have widthFive : R=5 → b=0 ∧ f=a := by
      intro five
      have center := adR.2.2.2.2 2 (by omega) (by omega)
      rw [q2] at center
      have b0 : b=0 := by omega
      have same : R-3=2 := by omega
      rw [same,low2] at far3
      exact ⟨b0,far3.symm⟩
    have widthSix : R=6 → f=b := by
      intro six
      rw [show R-3=3 by omega,low3] at far3
      exact far3.symm
    have fourth : columnSum d n 3=(q 3+b)%10+(9*b+f)%10 := by
      have h:=growing_emission q R 3 adR (by decide) (by omega) one
      rw [low3,q2,far3] at h
      exact (mapR 3 (by omega)).symm.trans h
    have bound : columnSum d n 3≤10 := by
      rw [fourth]
      exact growing_five_nine_fourth_bound (q 3) b f bbit fbit bf
    exact ⟨room,clock4,r,R,canR,adR,roomR,next,mapR,
      Or.inr ⟨width,one,z1,a,b,f,abit,bbit,fbit,ba,bf,source,
        low1,far1,low2,far2,low3,far3,back,cut1,cut2,cut3,widthFive,widthSix,fourth,bound⟩⟩

/-- The old generic mode/relation suppliers select the SAME first predecessor.
Its complete59 return is then attached once; the fourth coefficient stays
the supplied actual value, with its original physical reverse port. -/
theorem previous_ten_eighteen_zero_or_nine
    (t n z : Nat) (d : Nat → Nat) (zbit : z<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[10,18,9*z]) :
    TenEighteenEarlierAt t n z d := by
  have room := actual_room_five_of_three t n 10 18 (9*z) d can head
    (by omega) (by omega)
  have head4 := prefix_three_four (columnSum d n) 10 18 (9*z) head
  obtain ⟨r,R,canR,width,next,mapR,zero,raw⟩ :=
    actual_nongrowing_four_relation t n 10 18 (9*z) (columnSum d n 3) d room can head4
      (fun q K ha hK image => mode_ten_eighteen_four (9*z) (columnSum d n 3) q K ha hK image)
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  have roomR : 5≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
    nongrowing_ten_eighteen_ports q R z adR (by omega) zbit zero image
  have deeper := previous_five_nine_zero_or_four (t-1) R z r zbit canR source
  have clock5 : 5≤t := by have h:=deeper.2.1; omega
  have zOneRoom : z=1 → 6≤n := by
    intro z1
    by_cases wide : 6≤n
    · exact wide
    · have five : n=5 := by omega
      have ad := canonical_admissible _ _ _ can
      have q2 : columnSum d n 2=9*z := congrArg (fun xs : List Nat => xs.getD 2 0) head
      have center := ad.2.2.2.2 2 (by omega) (by omega)
      rw [q2,z1] at center
      omega
  have cut1 := nongrowing_next_cut q R 0 0 0 zero low1 far1
  have cut2 := nongrowing_next_cut q R 1 0 0 zero low2 far2
  have cut3 := nongrowing_next_cut q R 2 0 z zero low3 far3
  let c := carry q (R-4)
  have cbit : c<2 := by
    have h:=carry_bounded q R adR.2.2.1 (R-4) (Nat.sub_le R 4)
    omega
  have back : SevenColumn.carry (q 3) c=z := by
    have h:=(folded_carry_transition q R 3 (by omega) adR.2.2.2.1).2
    rw [show R-1-3=R-4 by omega,far3] at h
    exact h.symm
  have fourth : columnSum d n 3=q 3%10+(q 3+c)%10 := by
    have h:=folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
    rw [show R-1-3=R-4 by omega,low3] at h
    have normalized : nextColumns q R 3=q 3%10+(q 3+c)%10 := by
      simpa only [Nat.add_zero] using h
    exact (mapR 3 (by omega)).symm.trans normalized
  have low4 : carry q 4=q 3/10 := by
    change (q 3+carry q 3)/10=q 3/10
    rw [low3,Nat.add_zero]
  have cut4 := nongrowing_next_cut q R 3 (q 3/10) c zero low4 rfl
  exact ⟨room,clock5,zOneRoom,r,R,canR,adR,width,roomR,next,mapR,zero,source,
    low1,far1,low2,far2,low3,far3,cut1,cut2,cut3,raw,deeper,c,cbit,rfl,back,fourth,cut4⟩

#print axioms Direct196Overflow.BTenEighteenZeroNineReturn.previous_five_nine_zero_or_four
#print axioms Direct196Overflow.BTenEighteenZeroNineReturn.previous_ten_eighteen_zero_or_nine
#print axioms Direct196Overflow.BTenEighteenZeroNineReturn.FiveNineEarlierAt
#print axioms Direct196Overflow.BTenEighteenZeroNineReturn.TenEighteenEarlierAt
end Direct196Overflow.BTenEighteenZeroNineReturn
