import P196.Direct196Overflow.BFifteenThreeZeroReturn
import P196.Actual196TwoFourteenOuterOneZeroAncestry

/-! SOURCE_ONLY_UNCOMPILED. Arbitrary-fourth actual [16,13,5+9*u] ancestry.
The old nongrowing inverse and original arbitrary-fourth growing43 obstruction
are used directly. Structured-fourth ancestry theorems are not assumed.
Both actual21 modes and each final reflected carry are retained. Literal
private utilities are attributed with zero novelty credit. No native,
transition query, accepted-proof replay or historical object restoration.
-/
namespace Direct196Overflow.BSixteenThirteenTripleReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterAncestry
open Actual196FourteenSourceEighteenZeroReturn
  (short_forward_nongrowing forward_head_gt_ten_nongrowing actual_width_four_positive)
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons prefix_three image_three prefix_four
   growing_four_frame nongrowing_prefix actual_width_five_three)
open Actual196TwoFourteenOuterOneZero (four_three_six_plus_growing_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem actual_width_at_least_three
    (t n : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d n) : 3≤n := by
  obtain ⟨e,K,he,lower,_upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have width : n=K :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hcan he).1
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

private theorem first_growing_below
    (v w : Nat) (p s : List Nat) (hsmall : w+1 < v)
    (h : OverflowTail (w :: p) s (v+9) 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds v 1 w a z (by decide) hz hy hv
  omega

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

private theorem growing_actual_minus_one_balance
    (q : Nat → Nat) (K i A p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1)
    (hA : 1 ≤ A) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A-1) :
    p = 1 ∧ DecimalDigits.carry q (K-i) = 0 ∧ q i = 9 ∧
      DecimalDigits.carry q (i+1) = 1 ∧
      DecimalDigits.carry q (K-1-i) = 0 := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A-1 = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p :=
    hprevious.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  obtain ⟨hpone,hzero,hsource,hnext⟩ := growing_minus_one_balance A p (q i)
    (DecimalDigits.carry q (K-i)) hA hp (by omega) (by omega) hy hemit
  have hlowone : DecimalDigits.carry q (i+1) = 1 := by
    change SevenColumn.carry (q i) (DecimalDigits.carry q i) = 1
    rw [hlow]
    exact hnext
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  rw [hsource,hzero] at hreverse
  have hterminal : DecimalDigits.carry q (K-1-i) = 0 := by omega
  exact ⟨hpone,hzero,hsource,hlowone,hterminal⟩

/-- Physical specialization of the accepted interior inverse. -/
private theorem nongrowing_inverse_at
    (q : Nat → Nat) (K i y lo hi : Nat)
    (ha : Admissible K q) (fit : i<K) (zero : carry q K=0)
    (low : carry q i=lo) (high : carry q (K-i)=hi)
    (out : nextColumns q K i=y)
    (positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) :
    q i=10*hi+(y-lo)/2 ∧
    carry q (K-(i+1))=(y-lo)%2 ∧ carry q (i+1)=hi := by
  have index : K-1-i=K-(i+1) := by omega
  have equations := folded_carry_transition q K i fit ha.2.2.2.1
  have incomingBound := carry_bounded q K ha.2.2.1 (K-(i+1)) (Nat.sub_le K (i+1))
  have coefficientBound := ha.2.2.1 i fit
  have reverse : SevenColumn.carry (q i) (carry q (K-(i+1)))=hi := by
    have h := equations.2
    rw [index,high] at h
    exact h.symm
  have emission : y=SevenColumn.lowDigit (q i) lo+
      SevenColumn.lowDigit (q i) (carry q (K-(i+1))) := by
    have h := folded_emission_no_overflow q K i fit ha.2.2.2.1 zero
    rw [index,low,out] at h
    exact h
  obtain ⟨source,far,next⟩ := nongrowing_inverse_unique
    y (q i) lo hi (carry q (K-(i+1)))
    positive bound notNine (by omega) lobit (by omega) reverse emission
  have nextLow : carry q (i+1)=hi := by
    change (q i+carry q i)/10=hi
    rw [low]
    exact next
  exact ⟨source,far,nextLow⟩

private theorem nongrowing_sixteen_thirteen_ports
    (q : Nat → Nat) (K u : Nat) (ha : Admissible K q) (room : 3≤K)
    (ubit : u<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[16,13,5+9*u]) :
    wordPrefix q 3=[8,6,12+5*u] ∧
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=1 ∧
    carry q 3=1 ∧ carry q (K-3)=1-u := by
  have y0 : nextColumns q K 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=13 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=5+9*u := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨h0,hf1,hl1⟩ := nongrowing_inverse_at q K 0 16 0 0 ha (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=8 := by simpa using h0
  have low1 : carry q 1=0 := by simpa using hl1
  have far1 : carry q (K-1)=0 := by simpa using hf1
  obtain ⟨h1,hf2,hl2⟩ := nongrowing_inverse_at q K 1 13 0 0
    ha (by omega) zero low1 far1 y1
    (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=6 := by simpa using h1
  have low2 : carry q 2=0 := by simpa using hl2
  have far2 : carry q (K-2)=1 := by simpa using hf2
  obtain ⟨h2,hf3,hl3⟩ := nongrowing_inverse_at q K 2 (5+9*u) 0 1
    ha (by omega) zero low2 far2 y2
    (by omega) (by omega) (by omega) (by decide)
  have q2 : q 2=12+5*u := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> simpa using h2
  have low3 : carry q 3=1 := by simpa using hl3
  have far3 : carry q (K-3)=1-u := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> simpa using hf3
  have source : wordPrefix q 3=[8,6,12+5*u] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_eight_six_ports
    (q : Nat → Nat) (K u : Nat) (ha : Admissible K q) (room : 3≤K)
    (ubit : u<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[8,6,12+5*u]) :
    wordPrefix q 3=[4,3,6+2*u] ∧
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=0 ∧
    carry q 3=0 ∧ carry q (K-3)=u := by
  have y0 : nextColumns q K 0=8 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=12+5*u := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨h0,hf1,hl1⟩ := nongrowing_inverse_at q K 0 8 0 0 ha (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=4 := by simpa using h0
  have low1 : carry q 1=0 := by simpa using hl1
  have far1 : carry q (K-1)=0 := by simpa using hf1
  obtain ⟨h1,hf2,hl2⟩ := nongrowing_inverse_at q K 1 6 0 0
    ha (by omega) zero low1 far1 y1
    (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=3 := by simpa using h1
  have low2 : carry q 2=0 := by simpa using hl2
  have far2 : carry q (K-2)=0 := by simpa using hf2
  obtain ⟨h2,hf3,hl3⟩ := nongrowing_inverse_at q K 2 (12+5*u) 0 0
    ha (by omega) zero low2 far2 y2
    (by omega) (by omega) (by omega) (by decide)
  have q2 : q 2=6+2*u := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> simpa using h2
  have low3 : carry q 3=0 := by simpa using hl3
  have far3 : carry q (K-3)=u := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> simpa using hf3
  have source : wordPrefix q 3=[4,3,6+2*u] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_four_three_ports
    (q : Nat → Nat) (K u : Nat) (ha : Admissible K q) (room : 3≤K)
    (ubit : u<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[4,3,6+2*u]) :
    wordPrefix q 3=[2,1,13+u] ∧
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=1 ∧
    carry q 3=1 ∧ carry q (K-3)=0 := by
  have y0 : nextColumns q K 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=6+2*u := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨h0,hf1,hl1⟩ := nongrowing_inverse_at q K 0 4 0 0 ha (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=2 := by simpa using h0
  have low1 : carry q 1=0 := by simpa using hl1
  have far1 : carry q (K-1)=0 := by simpa using hf1
  obtain ⟨h1,hf2,hl2⟩ := nongrowing_inverse_at q K 1 3 0 0
    ha (by omega) zero low1 far1 y1
    (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=1 := by simpa using h1
  have low2 : carry q 2=0 := by simpa using hl2
  have far2 : carry q (K-2)=1 := by simpa using hf2
  obtain ⟨h2,hf3,hl3⟩ := nongrowing_inverse_at q K 2 (6+2*u) 0 1
    ha (by omega) zero low2 far2 y2
    (by omega) (by omega) (by omega) (by decide)
  have q2 : q 2=13+u := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> simpa using h2
  have low3 : carry q 3=1 := by simpa using hl3
  have far3 : carry q (K-3)=0 := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> simpa using hf3
  have source : wordPrefix q 3=[2,1,13+u] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_two_one_ports
    (q : Nat → Nat) (K u : Nat) (ha : Admissible K q) (room : 3≤K)
    (ubit : u<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[2,1,13+u]) :
    wordPrefix q 3=[1,0,16+u] ∧
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=1 ∧
    carry q 3=1 ∧ carry q (K-3)=1-u := by
  have y0 : nextColumns q K 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=1 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=13+u := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨h0,hf1,hl1⟩ := nongrowing_inverse_at q K 0 2 0 0 ha (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=1 := by simpa using h0
  have low1 : carry q 1=0 := by simpa using hl1
  have far1 : carry q (K-1)=0 := by simpa using hf1
  obtain ⟨h1,hf2,hl2⟩ := nongrowing_inverse_at q K 1 1 0 0
    ha (by omega) zero low1 far1 y1
    (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=0 := by simpa using h1
  have low2 : carry q 2=0 := by simpa using hl2
  have far2 : carry q (K-2)=1 := by simpa using hf2
  obtain ⟨h2,hf3,hl3⟩ := nongrowing_inverse_at q K 2 (13+u) 0 1
    ha (by omega) zero low2 far2 y2
    (by omega) (by omega) (by omega) (by decide)
  have q2 : q 2=16+u := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> simpa using h2
  have low3 : carry q 3=1 := by simpa using hl3
  have far3 : carry q (K-3)=1-u := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> simpa using hf3
  have source : wordPrefix q 3=[1,0,16+u] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem eight_six_nongrowing_mode
    (q : Nat → Nat) (K u : Nat) (ha : Admissible K q) (room : 3≤K)
    (head : wordPrefix (nextColumns q K) 3=[8,6,12+5*u]) :
    carry q K=0 := by
  exact short_forward_nongrowing 8 [6,12+5*u] (by decide) (by decide)
    (fun s h => first_growing_below 8 6 [12+5*u] s (by decide) h)
    q K ha (by change 3≤K; exact room) head

private theorem four_three_nongrowing_mode
    (q : Nat → Nat) (K u : Nat) (ha : Admissible K q) (room : 4≤K)
    (ubit : u<2)
    (head : wordPrefix (nextColumns q K) 3=[4,3,6+2*u]) :
    carry q K=0 := by
  by_cases zero : carry q K=0
  · exact zero
  · have bit := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have one : carry q K=1 := by omega
    have y0 : nextColumns q K 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) head
    have y1 : nextColumns q K 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) head
    have y2 : nextColumns q K 2=6+2*u := congrArg (fun xs : List Nat => xs.getD 2 0) head
    have head4 : wordPrefix (nextColumns q K) 4=[4,3,6+2*u,nextColumns q K 3] := by
      rw [prefix_four,y0,y1,y2]
    obtain ⟨_q0,tail⟩ := growing_four_frame
      4 3 (6+2*u) (nextColumns q K 3) (by decide) (by decide) q K ha room one head4
    exact False.elim (four_three_six_plus_growing_impossible
      u (nextColumns q K 3) ubit (segment q 1 3) tail)

/-- A bounded remainder consequence after the old minus-one balance. -/
private theorem growing_low_pair_third
    (x c w : Nat) (lower : 10≤w)
    (reverse : SevenColumn.carry x c=0)
    (emission : w=(x+1)%10+9) :
    x=w-10 ∧ SevenColumn.carry x 1=0 := by
  have small : x+c<10 := by
    simp only [SevenColumn.carry] at reverse
    omega
  have notNine : x≠9 := by
    intro equal
    rw [equal] at emission
    change w=9 at emission
    omega
  have nextSmall : x+1<10 := by omega
  rw [Nat.mod_eq_of_lt nextSmall] at emission
  refine ⟨by omega,?_⟩
  exact Nat.div_eq_of_lt nextSmall

private theorem growing_low_pair_ports
    (q : Nat → Nat) (K v w : Nat) (ha : Admissible K q) (room : 4≤K)
    (vpositive : 1≤v) (vbound : v≤9) (wpositive : 10≤w)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 3=[v,v-1,w]) :
    ∃ c : Nat,c<2 ∧ wordPrefix q 3=[v+9,9,w-10] ∧
    carry q 1=1 ∧ carry q (K-1)=0 ∧
    carry q 2=1 ∧ carry q (K-2)=0 ∧
    carry q 3=0 ∧ carry q (K-3)=c ∧
    SevenColumn.carry (w-10) c=0 := by
  have y0 : nextColumns q K 0=v := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=v-1 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=w := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (nextColumns q K) 4=[v,v-1,w,nextColumns q K 3] := by
    rw [prefix_four,y0,y1,y2]
  obtain ⟨q0,_tail⟩ := growing_four_frame
    v (v-1) w (nextColumns q K 3) vpositive vbound q K ha room one head4
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
    omega
  have upper : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨_p,far1,q1,low2,far2raw⟩ := growing_actual_minus_one_balance
    q K 1 v 1 ha (by decide) (by omega) one vpositive (by decide)
    (by simpa using q0) low1 upper y1
  have far2 : carry q (K-2)=0 := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using far2raw
  let c := carry q (K-3)
  have cbit : c<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have reverse : SevenColumn.carry (q 2) c=0 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,far2] at h
    exact h.symm
  have emission : w=(q 2+1)%10+9 := by
    have h := growing_emission q K 2 ha (by decide) (by omega) one
    rw [y2,low2,q1,far2] at h
    exact h
  obtain ⟨q2,nextLow⟩ := growing_low_pair_third (q 2) c w wpositive reverse emission
  have low3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [low2]
    exact nextLow
  have source : wordPrefix q 3=[v+9,9,w-10] := by
    rw [prefix_three,q0,q1,q2]
  have back : SevenColumn.carry (w-10) c=0 := by
    rw [← q2]
    exact reverse
  exact ⟨c,cbit,source,low1,far1,low2,far2,low3,rfl,back⟩

private theorem actual_nongrowing_three
    (t n a b c x y z l1 h1 l2 h2 l3 h3 : Nat) (d : Nat → Nat)
    (room : 5≤n) (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[a,b,c])
    (mode : ∀ (q : Nat → Nat) (K : Nat),Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 3=[a,b,c] → carry q K=0)
    (profile : ∀ (q : Nat → Nat) (K : Nat),Admissible K q → 3≤K →
      carry q K=0 → wordPrefix (nextColumns q K) 3=[a,b,c] →
      wordPrefix q 3=[x,y,z] ∧
      carry q 1=l1 ∧ carry q (K-1)=h1 ∧
      carry q 2=l2 ∧ carry q (K-2)=h2 ∧
      carry q 3=l3 ∧ carry q (K-3)=h3) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
      K=n ∧ 5≤K ∧ nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      carry (columnSum e K) K=0 ∧ wordPrefix (columnSum e K) 3=[x,y,z] ∧
      carry (columnSum e K) 1=l1 ∧ carry (columnSum e K) (K-1)=h1 ∧
      carry (columnSum e K) 2=l2 ∧ carry (columnSum e K) (K-2)=h2 ∧
      carry (columnSum e K) 3=l3 ∧ carry (columnSum e K) (K-3)=h3 ∧
      actualState K (columnSum e K) 1=⟨0,l1,h1,-1,true⟩ ∧
      actualState K (columnSum e K) 2=⟨0,l2,h2,-1,true⟩ ∧
      actualState K (columnSum e K) 3=⟨0,l3,h3,-1,true⟩ := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨e,K,canE,next,mapE⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=n at next
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room4 : 4≤K := by omega
  have image := (image_three q K n d (by omega) mapE).trans head
  have zero : carry q K=0 := mode q K adE room4 image
  have width : K=n := by simpa [nextWidth,zero] using next
  have room5 : 5≤K := by omega
  obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
    profile q K adE (by omega) zero image
  have cut1 := nongrowing_next_cut q K 0 l1 h1 zero low1 far1
  have cut2 := nongrowing_next_cut q K 1 l2 h2 zero low2 far2
  have cut3 := nongrowing_next_cut q K 2 l3 h3 zero low3 far3
  exact ⟨e,K,canE,adE,width,room5,next,mapE,zero,source,
    low1,far1,low2,far2,low3,far3,cut1,cut2,cut3⟩

def OneZeroSixteenEarlierAt (t n u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[1,0,16+u] ∧
  u<2 ∧ 6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ ∃ c : Nat,c<2 ∧
    wordPrefix (columnSum r R) 3=[10,9,6+u] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=c ∧
    SevenColumn.carry (6+u) c=0 ∧
    actualState R (columnSum r R) 1=⟨1,1,0,0,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,0,c,Int.ofNat ((6+u+c)%10),true⟩

def TwoOneThirteenEarlierAt (t n u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[2,1,13+u] ∧
  u<2 ∧ 6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R+1=n ∧ carry (columnSum r R) R=1 ∧ ∃ c : Nat,c<2 ∧
      wordPrefix (columnSum r R) 3=[11,9,3+u] ∧
      carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=c ∧
      SevenColumn.carry (3+u) c=0 ∧
      actualState R (columnSum r R) 1=⟨1,1,0,1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,0,c,Int.ofNat ((3+u+c)%10),true⟩) ∨
     (R=n ∧ carry (columnSum r R) R=0 ∧
      wordPrefix (columnSum r R) 3=[1,0,16+u] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1-u ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,1,1-u,-1,true⟩ ∧
      OneZeroSixteenEarlierAt (t-1) R u r))

def SixteenThirteenEarlierAt (t n u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[16,13,5+9*u] ∧
  u<2 ∧ 6≤n ∧ 7≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 6≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[8,6,12+5*u] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1-u ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,1-u,-1,true⟩ ∧
    ∃ (s : Nat → Nat) (S : Nat),
    Canonical (orbit 196 (t-2)) s S ∧ Admissible S (columnSum s S) ∧
    S=R ∧ 6≤S ∧ nextWidth (columnSum s S) S=R ∧
    (∀ i,i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
    carry (columnSum s S) S=0 ∧ wordPrefix (columnSum s S) 3=[4,3,6+2*u] ∧
    carry (columnSum s S) 1=0 ∧ carry (columnSum s S) (S-1)=0 ∧
    carry (columnSum s S) 2=0 ∧ carry (columnSum s S) (S-2)=0 ∧
    carry (columnSum s S) 3=0 ∧ carry (columnSum s S) (S-3)=u ∧
    actualState S (columnSum s S) 1=⟨0,0,0,-1,true⟩ ∧
    actualState S (columnSum s S) 2=⟨0,0,0,-1,true⟩ ∧
    actualState S (columnSum s S) 3=⟨0,0,u,-1,true⟩ ∧
    ∃ (v : Nat → Nat) (V : Nat),
    Canonical (orbit 196 (t-3)) v V ∧ Admissible V (columnSum v V) ∧
    V=S ∧ 6≤V ∧ nextWidth (columnSum v V) V=S ∧
    (∀ i,i<S → nextColumns (columnSum v V) V i=columnSum s S i) ∧
    carry (columnSum v V) V=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13+u] ∧
    carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
    carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
    carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
    actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
    actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
    actualState V (columnSum v V) 3=⟨0,1,0,-1,true⟩ ∧
    TwoOneThirteenEarlierAt (t-3) V u v

/-- The first-one mode is supplied by the existing genuine-predecessor API.
The width-four growing-source boundary is excluded by its own reflection. -/
theorem previous_one_zero_sixteen_plus
    (t n u : Nat) (d : Nat → Nat) (ubit : u<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[1,0,16+u]) :
    OneZeroSixteenEarlierAt t n u d := by
  have room := actual_room_five_of_three
    t n 1 0 (16+u) d can head (by omega) (by omega)
  have clock3 := actual_width_five_three t n d room can
  have h0 : columnSum d n 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  obtain ⟨r,R,canR,next,mapR,one⟩ :=
    actual_head_one_growing_predecessor t n d (by omega) (by omega) can h0
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  change carry q R=1 at one
  have width : R+1=n := by simpa [nextWidth,one] using next
  have room4 : 4≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨c,cbit,rawSource,low1,far1,low2,far2,low3,far3,rawBack⟩ :=
    growing_low_pair_ports q R 1 (16+u) adR room4
      (by decide) (by decide) (by omega) one image
  have arithmetic : 16+u-10=6+u := by omega
  have source : wordPrefix q 3=[10,9,6+u] := by
    simpa only [arithmetic] using rawSource
  have back : SevenColumn.carry (6+u) c=0 := by
    simpa only [arithmetic] using rawBack
  have q0 : q 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=6+u := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have roomR : 5≤R := by
    by_cases wide : 5≤R
    · exact wide
    · have R4 : R=4 := by omega
      have reflected := adR.2.2.2.1 1 (by omega)
      rw [show R-1-1=2 by omega,q1,q2] at reflected
      omega
  have room6 : 6≤n := by omega
  have priorClock := actual_width_five_three (t-1) R r roomR canR
  have clock4 : 4≤t := by omega
  have cut1 := growing_next_cut q R 0 1 0 0 adR (by omega)
    one low1 far1 (by rw [q0])
  have cut2 := growing_next_cut q R 1 1 0 9 adR (by omega)
    one low2 far2 (by rw [q1])
  have cut3 := growing_next_cut q R 2 0 c ((6+u+c)%10) adR (by omega)
    one low3 far3 (by rw [q2])
  exact ⟨can,head,ubit,room6,clock4,r,R,canR,adR,roomR,width,next,mapR,
    one,c,cbit,source,low1,far1,low2,far2,low3,far3,back,cut1,cut2,cut3⟩

/-- Both genuine incoming modes are retained. The nongrowing case extends
only its same selected r with the established first-one predecessor API. -/
theorem previous_two_one_thirteen_plus
    (t n u : Nat) (d : Nat → Nat) (ubit : u<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[2,1,13+u]) :
    TwoOneThirteenEarlierAt t n u d := by
  have room := actual_room_five_of_three
    t n 2 1 (13+u) d can head (by omega) (by omega)
  have clock3 := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have room4 : 4≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  by_cases zero : carry q R=0
  · have width : R=n := by simpa [nextWidth,zero] using next
    have roomR : 5≤R := by omega
    obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
      nongrowing_two_one_ports q R u adR (by omega) ubit zero image
    have older := previous_one_zero_sixteen_plus (t-1) R u r ubit canR source
    have olderRoom : 6≤R := older.2.2.2.1
    have olderClock : 4≤t-1 := older.2.2.2.2.1
    have room6 : 6≤n := by omega
    have clock4 : 4≤t := by omega
    have cut1 := nongrowing_next_cut q R 0 0 0 zero low1 far1
    have cut2 := nongrowing_next_cut q R 1 0 1 zero low2 far2
    have cut3 := nongrowing_next_cut q R 2 1 (1-u) zero low3 far3
    exact ⟨can,head,ubit,room6,clock4,r,R,canR,adR,roomR,next,mapR,
      Or.inr ⟨width,zero,source,low1,far1,low2,far2,low3,far3,
        cut1,cut2,cut3,older⟩⟩
  · have bit := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
    have one : carry q R=1 := by omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨c,cbit,rawSource,low1,far1,low2,far2,low3,far3,rawBack⟩ :=
      growing_low_pair_ports q R 2 (13+u) adR room4
        (by decide) (by decide) (by omega) one image
    have arithmetic : 13+u-10=3+u := by omega
    have source : wordPrefix q 3=[11,9,3+u] := by
      simpa only [arithmetic] using rawSource
    have back : SevenColumn.carry (3+u) c=0 := by
      simpa only [arithmetic] using rawBack
    have q0 : q 0=11 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=3+u := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have roomR : 5≤R := by
      by_cases wide : 5≤R
      · exact wide
      · have R4 : R=4 := by omega
        have reflected := adR.2.2.2.1 1 (by omega)
        rw [show R-1-1=2 by omega,q1,q2] at reflected
        omega
    have room6 : 6≤n := by omega
    have priorClock := actual_width_five_three (t-1) R r roomR canR
    have clock4 : 4≤t := by omega
    have cut1 := growing_next_cut q R 0 1 0 1 adR (by omega)
      one low1 far1 (by rw [q0])
    have cut2 := growing_next_cut q R 1 1 0 9 adR (by omega)
      one low2 far2 (by rw [q1])
    have cut3 := growing_next_cut q R 2 0 c ((3+u+c)%10) adR (by omega)
      one low3 far3 (by rw [q2])
    exact ⟨can,head,ubit,room6,clock4,r,R,canR,adR,roomR,next,mapR,
      Or.inl ⟨width,one,c,cbit,source,low1,far1,low2,far2,low3,far3,
        back,cut1,cut2,cut3⟩⟩

/-- Arbitrary-fourth actual1613 ancestry. The original three forced
nongrowing rows are followed by the complete two-mode return on SAME v. -/
theorem previous_sixteen_thirteen_five_plus
    (t n u : Nat) (d : Nat → Nat) (ubit : u<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[16,13,5+9*u]) :
    SixteenThirteenEarlierAt t n u d := by
  have room := actual_room_five_of_three
    t n 16 13 (5+9*u) d can head (by omega) (by omega)
  obtain ⟨r,R,canR,adR,widthR,roomR5,nextR,mapR,zeroR,headR,
    rl1,rh1,rl2,rh2,rl3,rh3,rc1,rc2,rc3⟩ :=
    actual_nongrowing_three t n 16 13 (5+9*u) 8 6 (12+5*u)
      0 0 0 1 1 (1-u) d room can head
      (by
        intro q K ha _room image
        have first : nextColumns q K 0=16 :=
          congrArg (fun xs : List Nat => xs.getD 0 0) image
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
      (by
        intro q K ha fit zero image
        exact nongrowing_sixteen_thirteen_ports q K u ha fit ubit zero image)
  obtain ⟨s,S,canSraw,adS,widthS,roomS5,nextS,mapS,zeroS,headS,
    sl1,sh1,sl2,sh2,sl3,sh3,sc1,sc2,sc3⟩ :=
    actual_nongrowing_three (t-1) R 8 6 (12+5*u) 4 3 (6+2*u)
      0 0 0 0 0 u r roomR5 canR headR
      (by
        intro q K ha fit image
        exact eight_six_nongrowing_mode q K u ha (by omega) image)
      (by
        intro q K ha fit zero image
        exact nongrowing_eight_six_ports q K u ha fit ubit zero image)
  have canS : Canonical (orbit 196 (t-2)) s S := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using canSraw
  obtain ⟨v,V,canVraw,adV,widthV,_roomV5,nextV,mapV,zeroV,headV,
    vl1,vh1,vl2,vh2,vl3,vh3,vc1,vc2,vc3⟩ :=
    actual_nongrowing_three (t-2) S 4 3 (6+2*u) 2 1 (13+u)
      0 0 0 1 1 0 s roomS5 canS headS
      (by
        intro q K ha fit image
        exact four_three_nongrowing_mode q K u ha fit ubit image)
      (by
        intro q K ha fit zero image
        exact nongrowing_four_three_ports q K u ha fit ubit zero image)
  have canV : Canonical (orbit 196 (t-3)) v V := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using canVraw
  have older := previous_two_one_thirteen_plus (t-3) V u v ubit canV headV
  have roomV : 6≤V := older.2.2.2.1
  have priorClock : 4≤t-3 := older.2.2.2.2.1
  have room6 : 6≤n := by omega
  have roomR : 6≤R := by omega
  have roomS : 6≤S := by omega
  have clock7 : 7≤t := by omega
  exact ⟨can,head,ubit,room6,clock7,
    r,R,canR,adR,widthR,roomR,nextR,mapR,zeroR,headR,
    rl1,rh1,rl2,rh2,rl3,rh3,rc1,rc2,rc3,
    s,S,canS,adS,widthS,roomS,nextS,mapS,zeroS,headS,
    sl1,sh1,sl2,sh2,sl3,sh3,sc1,sc2,sc3,
    v,V,canV,adV,widthV,roomV,nextV,mapV,zeroV,headV,
    vl1,vh1,vl2,vh2,vl3,vh3,vc1,vc2,vc3,older⟩

#print axioms Direct196Overflow.BSixteenThirteenTripleReturn.previous_one_zero_sixteen_plus
#print axioms Direct196Overflow.BSixteenThirteenTripleReturn.previous_two_one_thirteen_plus
#print axioms Direct196Overflow.BSixteenThirteenTripleReturn.previous_sixteen_thirteen_five_plus
#print axioms Direct196Overflow.BSixteenThirteenTripleReturn.OneZeroSixteenEarlierAt
#print axioms Direct196Overflow.BSixteenThirteenTripleReturn.TwoOneThirteenEarlierAt
#print axioms Direct196Overflow.BSixteenThirteenTripleReturn.SixteenThirteenEarlierAt

end Direct196Overflow.BSixteenThirteenTripleReturn
