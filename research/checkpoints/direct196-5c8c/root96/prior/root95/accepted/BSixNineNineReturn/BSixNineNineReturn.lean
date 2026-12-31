import P196.Direct196Overflow.BFifteenThreeFivePlusReturn
import P196.Direct196Overflow.BFifteenTwelveThirdGap
import P196.Direct196Overflow.BThreeFourNineReturn
import P196.Actual196TwoFourteenOuterBoundary

/-! SOURCE_ONLY_UNCOMPILED. Generic actual [6,9,9] incoming classification.
The fourth coefficient is arbitrary. One canonical predecessor is selected.
The two raw nongrowing heads and the complete growing two-bit family are
retained before the existing actual exclusions are applied to that SAME row.
The entire accepted349 or F1 history is appended on that supplied predecessor.
Eight literal private helper copies have zero new mathematical credit.
No native, transition query, accepted-proof replay or object restoration.
-/
namespace Direct196Overflow.BSixNineNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_three image_four growing_four_frame
   nongrowing_prefix growing_actual_interior_balance actual_width_five_three)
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

private theorem ng_0_0_9 (x a b : Nat) (h : NgCell x 0 0 9 a b) :
    x=4 ∧ a=0 ∧ b=1 := by
  obtain ⟨_xb,_ab,_bb,_low,_high,_emitted⟩ := h
  omega

private theorem ng_0_1_9 (x a b : Nat) (h : NgCell x 0 1 9 a b) :
    (x=9 ∧ a=0 ∧ b=1) ∨ (x=14 ∧ a=1 ∧ b=1) := by
  obtain ⟨_xb,_ab,_bb,_low,_high,_emitted⟩ := h
  omega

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

private theorem six_nine_nine_width_six
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,9,9]) : 6≤n := by
  by_cases wide : 6≤n
  · exact wide
  · have n5 : n=5 := by omega
    have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
    have third : columnSum d n 2=9 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) head
    have center := ad.2.2.2.2 2 (by omega) (by omega)
    rw [third] at center
    omega

/-- Both raw coefficient-nine alternatives are retained before actual exclusion. -/
private theorem nongrowing_six_nine_nine_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[6,9,9]) :
    carry q 1=0 ∧ carry q (K-1)=0 ∧
    carry q 2=0 ∧ carry q (K-2)=1 ∧ carry q (K-3)=1 ∧
    ((wordPrefix q 3=[3,4,9] ∧ carry q 3=0) ∨
     (wordPrefix q 3=[3,4,14] ∧ carry q 3=1)) := by
  have y0 : nextColumns q K 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨h0,hf1,hl1⟩ := nongrowing_inverse_at q K 0 6 0 0 ha
    (by omega) zero rfl (by simpa only [Nat.sub_zero] using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=3 := by simpa using h0
  have low1 : carry q 1=0 := by simpa using hl1
  have far1 : carry q (K-1)=0 := by simpa using hf1
  have cell1 := ng_cell q K 1 0 0 9 ha (by omega) zero low1 far1 y1
  obtain ⟨q1,low2,far2⟩ :=
    ng_0_0_9 (q 1) (carry q 2) (carry q (K-2)) cell1
  have cell2 := ng_cell q K 2 0 1 9 ha (by omega) zero low2 far2 y2
  rcases ng_0_1_9 (q 2) (carry q 3) (carry q (K-3)) cell2 with
    ⟨q2,low3,far3⟩ | ⟨q2,low3,far3⟩
  · have source : wordPrefix q 3=[3,4,9] := by rw [prefix_three,q0,q1,q2]
    exact ⟨low1,far1,low2,far2,far3,Or.inl ⟨source,low3⟩⟩
  · have source : wordPrefix q 3=[3,4,14] := by rw [prefix_three,q0,q1,q2]
    exact ⟨low1,far1,low2,far2,far3,Or.inr ⟨source,low3⟩⟩

/-- Two direct uses of the established physical interior balance.
No scalar table is re-proved; all three reflected bits are the actual carries. -/
private theorem growing_six_nine_nine_ports
    (q : Nat → Nat) (K Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[6,9,9,Y]) :
    ∃ a j f : Nat, a<2 ∧ j<2 ∧ f<2 ∧
      wordPrefix q 3=[15,3+9*a,6+9*j] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=j ∧
      carry q 3=j ∧ carry q (K-3)=f ∧
      SevenColumn.carry (6+9*j) f=j ∧
      OverflowTail [9,9,Y] (segment q 1 3) 15 1 1 := by
  have y1 : nextColumns q K 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 6 9 9 Y
    (by decide) (by decide) q K ha room one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (K-1)
  let j := carry q (K-2)
  let f := carry q (K-3)
  have abit : a<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have jbit : j<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have fbit : f<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 6 3 1
    ha (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 (by simpa using y1)
  have upper2 : carry q (K-2+1)=a := by
    rw [show K-2+1=K-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 3 6 a
    ha (by decide) (by omega) one (by decide) (by decide) abit
    (by simpa using q1) low2 upper2 (by simpa using y2)
  have back : SevenColumn.carry (6+9*j) f=j := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have source : wordPrefix q 3=[15,3+9*a,6+9*j] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨a,j,f,abit,jbit,fbit,source,low1,rfl,low2,rfl,low3,rfl,back,tail⟩

private theorem fourth_carry_data
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 4≤K)
    (low3 : carry q 3=0) :
    ∃ l c : Nat,l<2 ∧ c<2 ∧
      carry q 4=l ∧ carry q (K-4)=c ∧
      l=SevenColumn.carry (q 3) 0 ∧
      SevenColumn.carry (q 3) c=carry q (K-3) := by
  let l := carry q 4
  let c := carry q (K-4)
  have lbit : l<2 := by
    have h := carry_bounded q K ha.2.2.1 4 (by omega)
    change carry q 4<2
    omega
  have cbit : c<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-4) (Nat.sub_le K 4)
    change carry q (K-4)<2
    omega
  have forward : l=SevenColumn.carry (q 3) 0 := by
    change SevenColumn.carry (q 3) (carry q 3)=SevenColumn.carry (q 3) 0
    rw [low3]
  have reverse : SevenColumn.carry (q 3) c=carry q (K-3) := by
    have h := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
    rw [show K-1-3=K-4 by omega] at h
    exact h.symm
  exact ⟨l,c,lbit,cbit,rfl,rfl,forward,reverse⟩
/-- The complete selected predecessor and its accepted older history.
The arbitrary fourth coefficient is represented by the original physical
four-column relation, its actual ports, emission equation and cut4. -/
def SixNineNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[6,9,9] ∧ 7≤n ∧ 7≤t ∧
  ∃ (e : Nat → Nat) (K l c : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
    6≤K ∧ 6≤t-1 ∧ nextWidth (columnSum e K) K=n ∧
    (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
    l<2 ∧ c<2 ∧
    carry (columnSum e K) 3=0 ∧
    carry (columnSum e K) 4=l ∧ carry (columnSum e K) (K-4)=c ∧
    l=SevenColumn.carry (columnSum e K 3) 0 ∧
    ((K=n ∧ 8≤K ∧ carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[3,4,9] ∧
      carry (columnSum e K) 1=0 ∧ carry (columnSum e K) (K-1)=0 ∧
      carry (columnSum e K) 2=0 ∧ carry (columnSum e K) (K-2)=1 ∧
      carry (columnSum e K) (K-3)=1 ∧
      actualState K (columnSum e K) 1=⟨0,0,0,-1,true⟩ ∧
      actualState K (columnSum e K) 2=⟨0,0,1,-1,true⟩ ∧
      actualState K (columnSum e K) 3=⟨0,0,1,-1,true⟩ ∧
      actualState K (columnSum e K) 4=⟨0,l,c,-1,true⟩ ∧
      NoOverflow [6,9,9,columnSum d n 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
      SevenColumn.carry (columnSum e K 3) c=1 ∧
      columnSum d n 3=SevenColumn.lowDigit (columnSum e K 3) 0+
        SevenColumn.lowDigit (columnSum e K 3) c ∧
      BThreeFourNineReturn.ReturnAt (t-1) K e) ∨
     (K+1=n ∧ carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[15,3,6] ∧
      ∃ f : Nat,f<2 ∧
      carry (columnSum e K) 1=1 ∧ carry (columnSum e K) (K-1)=0 ∧
      carry (columnSum e K) 2=0 ∧ carry (columnSum e K) (K-2)=0 ∧
      carry (columnSum e K) (K-3)=f ∧ SevenColumn.carry 6 f=0 ∧
      actualState K (columnSum e K) 1=⟨1,1,0,5,true⟩ ∧
      actualState K (columnSum e K) 2=⟨1,0,0,3,true⟩ ∧
      actualState K (columnSum e K) 3=⟨1,0,f,Int.ofNat (6+f),true⟩ ∧
      actualState K (columnSum e K) 4=
        ⟨1,l,c,Int.ofNat ((columnSum e K 3+c)%10),true⟩ ∧
      OverflowTail [9,9,columnSum d n 3] (segment (columnSum e K) 1 3) 15 1 1 ∧
      SevenColumn.carry (columnSum e K 3) c=f ∧
      columnSum d n 3=(columnSum e K 3)%10+(6+f) ∧
      BFifteenThreeFivePlusReturn.FifteenThreeFivePlusEarlierAt (t-1) K 1 0 e))

/-- Generic actual699 at width at least five, with no fourth or age premise.
The existing actual exclusions refine the two raw modes on the SAME selected
canonical predecessor. The complete accepted349 or F1 payload is retained. -/
theorem previous_six_nine_nine
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,9,9]) :
    SixNineNineEarlierAt t n d := by
  have room6 := six_nine_nine_width_six t n d room can head
  have clock := actual_width_five_three t n d room can
  obtain ⟨e,K,canE,next,mapE⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=n at next
  have growthBound : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomE5 : 5≤K := by omega
  have image := (image_three q K n d (by omega) mapE).trans head
  have h0 : columnSum d n 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (columnSum d n) 4=[6,9,9,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image4 := (image_four q K n d (by omega) mapE).trans head4
  by_cases zero : carry q K=0
  · have width : K=n := by simpa [nextWidth,zero] using next
    obtain ⟨low1,far1,low2,far2,far3,raw⟩ :=
      nongrowing_six_nine_nine_ports q K adE (by omega) zero image
    have retained : wordPrefix q 3=[3,4,9] ∧ carry q 3=0 := by
      rcases raw with first | ⟨bad,_badLow3⟩
      · exact first
      · exact False.elim
          (Actual196TwoFourteenOuterAncestry.actual_three_four_high_impossible
            (t-1) K 14 e roomE5 (by decide) canE bad)
    obtain ⟨source,low3⟩ := retained
    have older := BThreeFourNineReturn.actual_three_four_nine_return
      (t-1) K e canE source
    have roomE8 : 8≤K := older.2.2.1
    have priorClock : 6≤t-1 := older.2.2.2.1
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      fourth_carry_data q K adE (by omega) low3
    have reverse : SevenColumn.carry (q 3) c=1 := reverseRaw.trans far3
    have emission : columnSum d n 3=SevenColumn.lowDigit (q 3) 0+
        SevenColumn.lowDigit (q 3) c := by
      have h := folded_emission_no_overflow q K 3 (by omega) adE.2.2.2.1 zero
      rw [show K-1-3=K-4 by omega,low3,far4,mapE 3 (by omega)] at h
      exact h
    have cut1 := nongrowing_next_cut q K 0 0 0 zero low1 far1
    have cut2 := nongrowing_next_cut q K 1 0 1 zero low2 far2
    have cut3 := nongrowing_next_cut q K 2 0 1 zero low3 far3
    have cut4 := nongrowing_next_cut q K 3 l c zero low4 far4
    have noOverflow := nongrowing_prefix q K 4
      [6,9,9,columnSum d n 3] adE (by omega) zero image4
    exact ⟨can,head,by omega,by omega,e,K,l,c,canE,adE,by omega,priorClock,
      next,mapE,lbit,cbit,low3,low4,far4,forward,
      Or.inl ⟨width,roomE8,zero,source,low1,far1,low2,far2,far3,
        cut1,cut2,cut3,cut4,noOverflow,reverse,emission,older⟩⟩
  · have one : carry q K=1 := by
      have bounded := carry_bounded q K adE.2.2.1 K (Nat.le_refl K)
      omega
    have width : K+1=n := by simpa [nextWidth,one] using next
    obtain ⟨a,j,f,abit,jbit,fbit,rawHead,low1,far1,low2,far2,low3,far3,back,tail⟩ :=
      growing_six_nine_nine_ports q K (columnSum d n 3) adE (by omega) one image4
    have a0 : a=0 := by
      by_cases azero : a=0
      · exact azero
      · have a1 : a=1 := by omega
        have badHead : wordPrefix q 3=[15,12,6+9*j] := by simpa [a1] using rawHead
        have gap := BFifteenTwelveThirdGap.actual_fifteen_twelve_third_gap
          (t-1) K (6+9*j) e roomE5 canE badHead
        omega
    have headF1 : wordPrefix q 3=[15,3,1+5+9*j] := by
      simpa [a0] using rawHead
    have olderRaw := BFifteenThreeFivePlusReturn.previous_fifteen_three_five_plus
      (t-1) K 1 j e (by decide) jbit canE headF1
    have j0 : j=0 := olderRaw.2.2.2.2.1
    have roomE6 : 6≤K := olderRaw.2.2.2.2.2.1
    have priorClock : 6≤t-1 := olderRaw.2.2.2.2.2.2.1
    have older : BFifteenThreeFivePlusReturn.FifteenThreeFivePlusEarlierAt
        (t-1) K 1 0 e := by simpa only [j0] using olderRaw
    have source : wordPrefix q 3=[15,3,6] := by simpa [a0,j0] using rawHead
    have fixedFar1 : carry q (K-1)=0 := far1.trans a0
    have fixedLow2 : carry q 2=0 := low2.trans a0
    have fixedFar2 : carry q (K-2)=0 := far2.trans j0
    have fixedLow3 : carry q 3=0 := low3.trans j0
    have fixedBack : SevenColumn.carry 6 f=0 := by simpa [j0] using back
    have q0 : q 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) source
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      fourth_carry_data q K adE (by omega) fixedLow3
    have reverse : SevenColumn.carry (q 3) c=f := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3)%10+(6+f) := by
      have h := growing_emission q K 3 adE (by omega) (by omega) one
      change nextColumns q K 3=(q 3+carry q 3)%10+(q 2+carry q (K-3))%10 at h
      rw [mapE 3 (by omega),fixedLow3,q2,far3,Nat.add_zero,
        Nat.mod_eq_of_lt (show 6+f<10 by omega)] at h
      exact h
    have cut1 := growing_next_cut q K 0 1 0 5 adE (by omega) one low1 fixedFar1
      (by rw [q0])
    have cut2 := growing_next_cut q K 1 0 0 3 adE (by omega) one fixedLow2 fixedFar2
      (by rw [q1])
    have cut3 := growing_next_cut q K 2 0 f (6+f) adE (by omega) one fixedLow3 far3
      (by rw [q2]; exact Nat.mod_eq_of_lt (by omega))
    have cut4 := growing_next_cut q K 3 l c ((q 3+c)%10) adE (by omega)
      one low4 far4 rfl
    exact ⟨can,head,by omega,by omega,e,K,l,c,canE,adE,roomE6,priorClock,
      next,mapE,lbit,cbit,fixedLow3,low4,far4,forward,
      Or.inr ⟨width,one,source,f,fbit,low1,fixedFar1,fixedLow2,fixedFar2,far3,
        fixedBack,cut1,cut2,cut3,cut4,tail,reverse,emission,older⟩⟩

#print axioms Direct196Overflow.BSixNineNineReturn.previous_six_nine_nine
#print axioms Direct196Overflow.BSixNineNineReturn.SixNineNineEarlierAt

end Direct196Overflow.BSixNineNineReturn
