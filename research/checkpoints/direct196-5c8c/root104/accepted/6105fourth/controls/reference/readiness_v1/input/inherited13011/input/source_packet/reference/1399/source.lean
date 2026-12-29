import P196.Direct196Overflow.BSixNineThirdBound
import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-! SOURCE_ONLY_UNCOMPILED. Actual [13,9,9] incoming return with an arbitrary
fourth coefficient. The supplied current row is unchanged. All three original
nongrowing inverses are retained in the private classification; the pending
BSixNineThirdBound supplier removes only the SAME [6,9,14] predecessor.
The entry width is five. Width five is excluded by the current odd center,
and width six by the retained predecessor's conflicting third ports.
Six literal private helper copies have zero new mathematical credit.
No native invocation, transition query, historical restoration or replay.
-/
namespace Direct196Overflow.BThirteenNineNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (prefix_two prefix_three prefix_four image_three actual_width_five_three)
open Actual196FourteenSourceEighteenZeroReturn
  (forward_head_gt_ten_nongrowing actual_nongrowing_four_relation)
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

private theorem ng_0_1_9 (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    (x=9 ∧ a=0 ∧ b=1) ∨ (x=14 ∧ a=1 ∧ b=1) := by
  obtain ⟨_xb,_ab,_bb,_low,_high,_emitted⟩ := h
  omega

private theorem ng_119 (x a b : Nat) (cell : NgCell x 1 1 9 a b) :
    x=14 ∧ a=1 ∧ b=0 := by
  obtain ⟨_xb,_ab,_bb,_low,_high,_emitted⟩ := cell
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;> omega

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

private theorem nongrowing_next_cut
    (q : Nat → Nat) (K i lo hi : Nat)
    (zero : carry q K=0) (low : carry q (i+1)=lo)
    (high : carry q (K-(i+1))=hi) :
    actualState K q (i+1)=⟨0,lo,hi,-1,true⟩ := by
  have started : decide (0<i+1)=true := by simp
  simp only [actualState,zero,if_pos rfl,low,high,started] <;> rfl

/-- The complete physical inverse, before the actual [6,9] bound.
Both upper-one nine inverses are kept; the third upper-one/low-one cell
uses the literal accepted ng_119 helper. -/
private theorem nongrowing_thirteen_nine_nine_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[13,9,9]) :
    carry q 1=0 ∧ carry q (K-1)=1 ∧ carry q (K-2)=1 ∧
    ((wordPrefix q 3=[6,9,9] ∧ carry q 2=0 ∧
      carry q 3=0 ∧ carry q (K-3)=1) ∨
     (wordPrefix q 3=[6,9,14] ∧ carry q 2=0 ∧
      carry q 3=1 ∧ carry q (K-3)=1) ∨
     (wordPrefix q 3=[6,14,14] ∧ carry q 2=1 ∧
      carry q 3=1 ∧ carry q (K-3)=0)) := by
  have y0 : nextColumns q K 0=13 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨h0,hf1,hl1⟩ := nongrowing_inverse_at q K 0 13 0 0 ha
    (by omega) zero rfl (by simpa only [Nat.sub_zero] using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=6 := by simpa using h0
  have low1 : carry q 1=0 := by simpa using hl1
  have far1 : carry q (K-1)=1 := by simpa using hf1
  have cell1 := ng_cell q K 1 0 1 9 ha (by omega) zero low1 far1 y1
  rcases ng_0_1_9 (q 1) (carry q 2) (carry q (K-2)) cell1 with
    ⟨q1,low2,far2⟩ | ⟨q1,low2,far2⟩
  · have cell2 := ng_cell q K 2 0 1 9 ha (by omega) zero low2 far2 y2
    rcases ng_0_1_9 (q 2) (carry q 3) (carry q (K-3)) cell2 with
      ⟨q2,low3,far3⟩ | ⟨q2,low3,far3⟩
    · have source : wordPrefix q 3=[6,9,9] := by rw [prefix_three,q0,q1,q2]
      exact ⟨low1,far1,far2,Or.inl ⟨source,low2,low3,far3⟩⟩
    · have source : wordPrefix q 3=[6,9,14] := by rw [prefix_three,q0,q1,q2]
      exact ⟨low1,far1,far2,Or.inr (Or.inl ⟨source,low2,low3,far3⟩)⟩
  · have cell2 := ng_cell q K 2 1 1 9 ha (by omega) zero low2 far2 y2
    obtain ⟨q2,low3,far3⟩ :=
      ng_119 (q 2) (carry q 3) (carry q (K-3)) cell2
    have source : wordPrefix q 3=[6,14,14] := by rw [prefix_three,q0,q1,q2]
    exact ⟨low1,far1,far2,Or.inr (Or.inr ⟨source,low2,low3,far3⟩)⟩

private theorem thirteen_nine_nine_width_six
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,9,9]) : 6≤n := by
  by_cases wide : 6≤n
  · exact wide
  · have n5 : n=5 := by omega
    have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
    have third : columnSum d n 2=9 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) head
    have center := ad.2.2.2.2 2 (by omega) (by omega)
    rw [third] at center
    omega
/-- The bit a distinguishes the two surviving physical heads:
a=0 gives [6,9,9], and a=1 gives [6,14,14].
The fourth coefficient remains arbitrary. Its actual low/far bits, reverse
equation, emission, complete NoOverflow relation and cut4 are all retained. -/
def ThirteenNineNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[13,9,9] ∧ 7≤n ∧ 4≤t ∧
  ∃ (r : Nat → Nat) (R a l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 7≤R ∧ 3≤t-1 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    NoOverflow [13,9,9,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    a<2 ∧ wordPrefix (columnSum r R) 3=[6,9+5*a,9+5*a] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=a ∧ carry (columnSum r R) (R-3)=1-a ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,a,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,a,1-a,-1,true⟩ ∧
    l<2 ∧ c<2 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) a ∧
    SevenColumn.carry (columnSum r R 3) c=1-a ∧
    columnSum d n 3=SevenColumn.lowDigit (columnSum r R 3) a+
      SevenColumn.lowDigit (columnSum r R 3) c ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩

/-- A width-five entry suffices; no age or fourth-column premise is added.
One canonical predecessor is selected by the established four-column API.
The new [6,9] bound is applied only to that SAME row in the rejected branch. -/
theorem previous_thirteen_nine_nine
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,9,9]) :
    ThirteenNineNineEarlierAt t n d := by
  have room6 := thirteen_nine_nine_width_six t n d room can head
  have h0 : columnSum d n 0=13 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (columnSum d n) 4=[13,9,9,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  obtain ⟨r,R,canR,width,next,mapR,zero,noOverflow⟩ :=
    actual_nongrowing_four_relation t n 13 9 9 (columnSum d n 3) d room can head4
      (by
        intro q K ha _fit image
        have first : nextColumns q K 0=13 :=
          congrArg (fun xs : List Nat => xs.getD 0 0) image
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  have roomR6 : 6≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨low1,far1,far2,choices⟩ :=
    nongrowing_thirteen_nine_nine_ports q R adR (by omega) zero image
  have retained : ∃ a, a<2 ∧ wordPrefix q 3=[6,9+5*a,9+5*a] ∧
      carry q 2=a ∧ carry q 3=a ∧ carry q (R-3)=1-a := by
    rcases choices with ⟨source,low2,low3,far3⟩ |
      ⟨source,low2,low3,far3⟩ | ⟨source,low2,low3,far3⟩
    · exact ⟨0,by decide,by simpa using source,low2,low3,by simpa using far3⟩
    · have q0 : q 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) source
      have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) source
      have q2 : q 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) source
      have pair : wordPrefix q 2=[6,9] := by rw [prefix_two,q0,q1]
      have bound := BSixNineThirdBound.actual_six_nine_third_le_thirteen
        (t-1) R r (by omega) canR pair
      change q 2≤13 at bound
      omega
    · exact ⟨1,by decide,by simpa using source,low2,low3,by simpa using far3⟩
  obtain ⟨a,abit,source,low2,low3,far3⟩ := retained
  have roomR7 : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · have index : R-3=3 := by omega
      rw [index] at far3
      omega
  have room7 : 7≤n := by omega
  have priorClock := actual_width_five_three (t-1) R r (by omega) canR
  have clock : 4≤t := by omega
  have cut1 := nongrowing_next_cut q R 0 0 1 zero low1 far1
  have cut2 := nongrowing_next_cut q R 1 a 1 zero low2 far2
  have cut3 := nongrowing_next_cut q R 2 a (1-a) zero low3 far3
  let l := carry q 4
  let c := carry q (R-4)
  have lbit : l<2 := by
    have h := carry_bounded q R adR.2.2.1 4 (by omega)
    change carry q 4<2
    omega
  have cbit : c<2 := by
    have h := carry_bounded q R adR.2.2.1 (R-4) (Nat.sub_le R 4)
    change carry q (R-4)<2
    omega
  have forward : l=SevenColumn.carry (q 3) a := by
    change SevenColumn.carry (q 3) (carry q 3)=SevenColumn.carry (q 3) a
    rw [low3]
  have reverse : SevenColumn.carry (q 3) c=1-a := by
    have h := (folded_carry_transition q R 3 (by omega) adR.2.2.2.1).2
    rw [show R-1-3=R-4 by omega,far3] at h
    exact h.symm
  have emission : columnSum d n 3=SevenColumn.lowDigit (q 3) a+
      SevenColumn.lowDigit (q 3) c := by
    have h := folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
    rw [show R-1-3=R-4 by omega,low3,mapR 3 (by omega)] at h
    exact h
  have cut4 := nongrowing_next_cut q R 3 l c zero rfl rfl
  exact ⟨can,head,room7,clock,r,R,a,l,c,canR,adR,width,roomR7,priorClock,
    next,mapR,zero,noOverflow,abit,source,low1,far1,low2,far2,low3,far3,
    cut1,cut2,cut3,lbit,cbit,rfl,rfl,forward,reverse,emission,cut4⟩

#print axioms Direct196Overflow.BThirteenNineNineReturn.previous_thirteen_nine_nine
#print axioms Direct196Overflow.BThirteenNineNineReturn.ThirteenNineNineEarlierAt

end Direct196Overflow.BThirteenNineNineReturn
