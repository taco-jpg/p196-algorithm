import P196.Direct196Overflow.BSixteenThirteenTripleReturn

/-! SOURCE_ONLY_UNCOMPILED. Arbitrary-fourth actual [2,1,9] return.
Both neutral-nine nongrowing alternatives are retained. A nongrowing
predecessor is extended on that SAME row through the already accepted public
head-one growing predecessor interface. No prescribed fourth coefficient,
entrance width, or entrance age is assumed. The growing [11,9,9] alternative
is retained. The exact private donor copies below receive zero new
mathematical credit. No native action, provider replay, or finite actual-row
enumeration is represented by this source packet.
-/
namespace Direct196Overflow.BTwoOneNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterAncestry
open Actual196FourteenSourceNineReturnSlice
  (prefix_three image_three prefix_four growing_four_frame actual_width_five_three)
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

private theorem actual_nine_center_room
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (third : columnSum d n 2=9) : 6≤n := by
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  by_cases wide : 6≤n
  · exact wide
  · have n5 : n=5 := by omega
    have center := ad.2.2.2.2 2 (by omega) (by omega)
    rw [third] at center
    omega

private theorem nongrowing_nine_scalar
    (x c : Nat) (_bound : x<19) (_bit : c<2)
    (reverse : (x+c)/10=1)
    (emission : 9=x%10+(x+c)%10) :
    c=1 ∧ ((x=9 ∧ x/10=0) ∨ (x=14 ∧ x/10=1)) := by
  have cases : c=0 ∨ c=1 := by omega
  rcases cases with rfl | rfl
  · omega
  · have choices : x=9 ∨ x=14 := by omega
    rcases choices with rfl | rfl
    · exact ⟨rfl,Or.inl ⟨rfl,by decide⟩⟩
    · exact ⟨rfl,Or.inr ⟨rfl,by decide⟩⟩

private theorem growing_nine_scalar
    (x c : Nat) (reverse : SevenColumn.carry x c=0)
    (emission : 9=(x+1)%10+9) :
    x=9 ∧ c=0 ∧ SevenColumn.carry x 1=1 := by
  have small : x+c<10 := by
    simp only [SevenColumn.carry] at reverse
    omega
  have value : x=9 := by omega
  have zero : c=0 := by omega
  exact ⟨value,zero,by rw [value]; decide⟩

private theorem growing_low_pair_nine_ports
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (room : 4≤K)
    (vpositive : 1≤v) (vbound : v≤9) (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 3=[v,v-1,9]) :
    wordPrefix q 3=[v+9,9,9] ∧
    carry q 1=1 ∧ carry q (K-1)=0 ∧
    carry q 2=1 ∧ carry q (K-2)=0 ∧
    carry q 3=1 ∧ carry q (K-3)=0 := by
  have y0 : nextColumns q K 0=v := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=v-1 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (nextColumns q K) 4=[v,v-1,9,nextColumns q K 3] := by
    rw [prefix_four,y0,y1,y2]
  obtain ⟨q0,_tail⟩ := growing_four_frame
    v (v-1) 9 (nextColumns q K 3) vpositive vbound q K ha room one head4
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
  have reverse : SevenColumn.carry (q 2) (carry q (K-3))=0 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,far2] at h
    exact h.symm
  have emission : 9=(q 2+1)%10+9 := by
    have h := growing_emission q K 2 ha (by decide) (by omega) one
    rw [y2,low2,q1,far2] at h
    exact h
  obtain ⟨q2,far3,nextLow⟩ := growing_nine_scalar
    (q 2) (carry q (K-3)) reverse emission
  have low3 : carry q 3=1 := by
    change (q 2+carry q 2)/10=1
    rw [low2]
    exact nextLow
  have source : wordPrefix q 3=[v+9,9,9] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem growing_one_zero_nine_or_fourteen_ports
    (q : Nat → Nat) (K u : Nat) (ha : Admissible K q) (room : 4≤K)
    (ubit : u<2) (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 3=[1,0,9+5*u]) :
    ∃ c : Nat,c<2 ∧ wordPrefix q 3=[10,9,9-5*u] ∧
    carry q 1=1 ∧ carry q (K-1)=0 ∧
    carry q 2=1 ∧ carry q (K-2)=0 ∧
    carry q 3=1-u ∧ carry q (K-3)=c ∧
    SevenColumn.carry (9-5*u) c=0 ∧ (u=0 → c=0) := by
  have cases : u=0 ∨ u=1 := by omega
  rcases cases with rfl | rfl
  · obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
      growing_low_pair_nine_ports q K 1 ha room (by decide) (by decide)
        one (by simpa using head)
    exact ⟨0,by decide,by simpa using source,low1,far1,low2,far2,
      by simpa using low3,far3,by decide,by intro _; rfl⟩
  · obtain ⟨c,cbit,source,low1,far1,low2,far2,low3,far3,back⟩ :=
      growing_low_pair_ports q K 1 14 ha room
        (by decide) (by decide) (by decide) one (by simpa using head)
    exact ⟨c,cbit,by simpa using source,low1,far1,low2,far2,
      by simpa using low3,far3,by simpa using back,by intro impossible; omega⟩

private theorem nongrowing_two_one_nine_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[2,1,9]) :
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=1 ∧ carry q (K-3)=1 ∧
    ((wordPrefix q 3=[1,0,9] ∧ carry q 3=0) ∨
     (wordPrefix q 3=[1,0,14] ∧ carry q 3=1)) := by
  have y0 : nextColumns q K 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=1 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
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
  have cbit : carry q (K-3)<2 := by
    have bounded := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    omega
  have reverse : (q 2+carry q (K-3))/10=1 := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,far2] at h
    exact h.symm
  have emission : 9=q 2%10+(q 2+carry q (K-3))%10 := by
    have h := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 zero
    rw [show K-1-2=K-3 by omega,low2,y2] at h
    simpa only [Nat.add_zero] using h
  have coefficientBound : q 2<19 := by
    have bounded := ha.2.2.1 2 (by omega)
    omega
  obtain ⟨far3,choices⟩ := nongrowing_nine_scalar (q 2) (carry q (K-3))
    coefficientBound cbit reverse emission
  rcases choices with ⟨q2,nextLow⟩ | ⟨q2,nextLow⟩
  · have low3 : carry q 3=0 := by
      change (q 2+carry q 2)/10=0
      rw [low2,Nat.add_zero]
      exact nextLow
    have source : wordPrefix q 3=[1,0,9] := by rw [prefix_three,q0,q1,q2]
    exact ⟨low1,far1,low2,far2,far3,Or.inl ⟨source,low3⟩⟩
  · have low3 : carry q 3=1 := by
      change (q 2+carry q 2)/10=1
      rw [low2,Nat.add_zero]
      exact nextLow
    have source : wordPrefix q 3=[1,0,14] := by rw [prefix_three,q0,q1,q2]
    exact ⟨low1,far1,low2,far2,far3,Or.inr ⟨source,low3⟩⟩

def OneZeroNineOrFourteenEarlierAt (t n u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[1,0,9+5*u] ∧
  u<2 ∧ 6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ (u=0 → 6≤R) ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ ∃ c : Nat,c<2 ∧
    wordPrefix (columnSum r R) 3=[10,9,9-5*u] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=1-u ∧ carry (columnSum r R) (R-3)=c ∧
    SevenColumn.carry (9-5*u) c=0 ∧ (u=0 → c=0) ∧
    actualState R (columnSum r R) 1=⟨1,1,0,0,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
    actualState R (columnSum r R) 3=
      ⟨1,1-u,c,Int.ofNat ((9-5*u+c)%10),true⟩

theorem previous_one_zero_nine_or_fourteen
    (t n u : Nat) (d : Nat → Nat) (ubit : u<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[1,0,9+5*u]) :
    OneZeroNineOrFourteenEarlierAt t n u d := by
  have room5 := actual_room_five_of_three
    t n 1 0 (9+5*u) d can head (by omega) (by omega)
  have clock3 := actual_width_five_three t n d room5 can
  have h0 : columnSum d n 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h2 : columnSum d n 2=9+5*u := congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨r,R,canR,next,mapR,one⟩ :=
    actual_head_one_growing_predecessor t n d (by omega) (by omega) can h0
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  change carry q R=1 at one
  have width : R+1=n := by simpa [nextWidth,one] using next
  have room4 : 4≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨c,cbit,source,low1,far1,low2,far2,low3,far3,back,neutral⟩ :=
    growing_one_zero_nine_or_fourteen_ports q R u adR room4 ubit one image
  have q0 : q 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=9-5*u := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have roomR : 5≤R := by
    by_cases u0 : u=0
    · have currentThird : columnSum d n 2=9 := by simpa [u0] using h2
      have currentRoom6 := actual_nine_center_room t n d room5 can currentThird
      omega
    · have u1 : u=1 := by omega
      by_cases wide : 5≤R
      · exact wide
      · have R4 : R=4 := by omega
        have reflected := adR.2.2.2.1 1 (by omega)
        rw [show R-1-1=2 by omega,q1,q2] at reflected
        omega
  have neutralRoom : u=0 → 6≤R := by
    intro u0
    have third : q 2=9 := by simpa [u0] using q2
    exact actual_nine_center_room (t-1) R r roomR canR third
  have room6 : 6≤n := by omega
  have priorClock := actual_width_five_three (t-1) R r roomR canR
  have clock4 : 4≤t := by omega
  have cut1 := growing_next_cut q R 0 1 0 0 adR (by omega)
    one low1 far1 (by rw [q0])
  have cut2 := growing_next_cut q R 1 1 0 9 adR (by omega)
    one low2 far2 (by rw [q1])
  have cut3 := growing_next_cut q R 2 (1-u) c ((9-5*u+c)%10) adR (by omega)
    one low3 far3 (by rw [q2])
  exact ⟨can,head,ubit,room6,clock4,r,R,canR,adR,roomR,neutralRoom,width,
    next,mapR,one,c,cbit,source,low1,far1,low2,far2,low3,far3,back,neutral,
    cut1,cut2,cut3⟩

def TwoOneNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[2,1,9] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    6≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R+1=n ∧ carry (columnSum r R) R=1 ∧
      wordPrefix (columnSum r R) 3=[11,9,9] ∧
      carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
      actualState R (columnSum r R) 1=⟨1,1,0,1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,1,0,9,true⟩) ∨
     (R=n ∧ carry (columnSum r R) R=0 ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) (R-3)=1 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      ((wordPrefix (columnSum r R) 3=[1,0,9] ∧
        carry (columnSum r R) 3=0 ∧
        actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
        OneZeroNineOrFourteenEarlierAt (t-1) R 0 r) ∨
       (wordPrefix (columnSum r R) 3=[1,0,14] ∧
        carry (columnSum r R) 3=1 ∧
        actualState R (columnSum r R) 3=⟨0,1,1,-1,true⟩ ∧
        OneZeroNineOrFourteenEarlierAt (t-1) R 1 r))))

theorem previous_two_one_nine
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[2,1,9]) :
    TwoOneNineEarlierAt t n d := by
  have room5 := actual_room_five_of_three
    t n 2 1 9 d can head (by decide) (by decide)
  have third : columnSum d n 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room6 := actual_nine_center_room t n d room5 can third
  have clock3 := actual_width_five_three t n d room5 can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have roomR5 : 5≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  have priorClock := actual_width_five_three (t-1) R r roomR5 canR
  have clock4 : 4≤t := by omega
  by_cases zero : carry q R=0
  · have width : R=n := by simpa [nextWidth,zero] using next
    have roomR : 6≤R := by omega
    obtain ⟨low1,far1,low2,far2,far3,choices⟩ :=
      nongrowing_two_one_nine_ports q R adR (by omega) zero image
    have cut1 := nongrowing_next_cut q R 0 0 0 zero low1 far1
    have cut2 := nongrowing_next_cut q R 1 0 1 zero low2 far2
    rcases choices with ⟨source,low3⟩ | ⟨source,low3⟩
    · have older := previous_one_zero_nine_or_fourteen
        (t-1) R 0 r (by decide) canR (by simpa using source)
      have cut3 := nongrowing_next_cut q R 2 0 1 zero low3 far3
      exact ⟨can,head,room6,clock4,r,R,canR,adR,roomR,next,mapR,
        Or.inr ⟨width,zero,low1,far1,low2,far2,far3,cut1,cut2,
          Or.inl ⟨source,low3,cut3,older⟩⟩⟩
    · have older := previous_one_zero_nine_or_fourteen
        (t-1) R 1 r (by decide) canR (by simpa using source)
      have cut3 := nongrowing_next_cut q R 2 1 1 zero low3 far3
      exact ⟨can,head,room6,clock4,r,R,canR,adR,roomR,next,mapR,
        Or.inr ⟨width,zero,low1,far1,low2,far2,far3,cut1,cut2,
          Or.inr ⟨source,low3,cut3,older⟩⟩⟩
  · have bit := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
    have one : carry q R=1 := by omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
      growing_low_pair_nine_ports q R 2 adR (by omega)
        (by decide) (by decide) one image
    have q0 : q 0=11 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have roomR := actual_nine_center_room (t-1) R r roomR5 canR q2
    have cut1 := growing_next_cut q R 0 1 0 1 adR (by omega)
      one low1 far1 (by rw [q0])
    have cut2 := growing_next_cut q R 1 1 0 9 adR (by omega)
      one low2 far2 (by rw [q1])
    have cut3 := growing_next_cut q R 2 1 0 9 adR (by omega)
      one low3 far3 (by rw [q2])
    exact ⟨can,head,room6,clock4,r,R,canR,adR,roomR,next,mapR,
      Or.inl ⟨width,one,source,low1,far1,low2,far2,low3,far3,cut1,cut2,cut3⟩⟩

#print axioms Direct196Overflow.BTwoOneNineReturn.previous_one_zero_nine_or_fourteen
#print axioms Direct196Overflow.BTwoOneNineReturn.previous_two_one_nine
#print axioms Direct196Overflow.BTwoOneNineReturn.OneZeroNineOrFourteenEarlierAt
#print axioms Direct196Overflow.BTwoOneNineReturn.TwoOneNineEarlierAt
end Direct196Overflow.BTwoOneNineReturn
