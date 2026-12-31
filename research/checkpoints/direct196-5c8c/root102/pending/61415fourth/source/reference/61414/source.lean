import P196.Actual196FourteenSourceNineReturnSlice03
import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-! SOURCE_ONLY_UNCOMPILED. Arbitrary-fourth actual [6,14,14] incoming return.
The supplied actual row has only its own width-five lower bound and head3.
Its nongrowing SAME predecessor [3,7,7] is extended on that exact row.
For [3,7,7], the raw nongrowing [1,13,13] case is excluded solely by the
established public actual-one high-second theorem. Both growing bit families
are retained with their actual ports, own widths, complete maps and fourth
coefficient equations. Width-five and width-six correlations remain explicit.
The four whole private utility copies below have zero new mathematical credit.
The existing growing source balance is used through its accepted public
actual-column wrapper at (6,8), (8,6), (3,4) and (4,3).
No native action, transition query, finite enumeration, provider replay or
historical-object restoration is represented by this source.
-/
namespace Direct196Overflow.BSixFourteenFourteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_three image_four growing_four_frame
   nongrowing_prefix growing_actual_interior_balance actual_width_five_three
   actual_one_large_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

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

private theorem nongrowing_three_seven_seven_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[3,7,7]) :
    wordPrefix q 3=[1,13,13] ∧
      carry q 1=0 ∧ carry q (K-1)=1 ∧
      carry q 2=1 ∧ carry q (K-2)=1 ∧
      carry q 3=1 ∧ carry q (K-3)=0 := by
  have y0 : nextColumns q K 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := nongrowing_inverse_at q K 0 3 0 0
    ha (by omega) zero rfl (by simpa using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at q0
  change carry q (K-1)=1 at far1
  change carry q 1=0 at low1
  obtain ⟨q1,far2,low2⟩ := nongrowing_inverse_at q K 1 7 0 1
    ha (by omega) zero low1 far1 y1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=13 at q1
  change carry q (K-2)=1 at far2
  change carry q 2=1 at low2
  obtain ⟨q2,far3,low3⟩ := nongrowing_inverse_at q K 2 7 1 1
    ha (by omega) zero low2 far2 y2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=13 at q2
  change carry q (K-3)=0 at far3
  change carry q 3=1 at low3
  have source : wordPrefix q 3=[1,13,13] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_six_fourteen_fourteen_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 3≤K)
    (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[6,14,14]) :
    wordPrefix q 3=[3,7,7] ∧
      carry q 1=0 ∧ carry q (K-1)=0 ∧
      carry q 2=0 ∧ carry q (K-2)=0 ∧
      carry q 3=0 ∧ carry q (K-3)=0 := by
  have y0 : nextColumns q K 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q K 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=14 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := nongrowing_inverse_at q K 0 6 0 0
    ha (by omega) zero rfl (by simpa using zero) y0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=3 at q0
  change carry q (K-1)=0 at far1
  change carry q 1=0 at low1
  obtain ⟨q1,far2,low2⟩ := nongrowing_inverse_at q K 1 14 0 0
    ha (by omega) zero low1 far1 y1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=7 at q1
  change carry q (K-2)=0 at far2
  change carry q 2=0 at low2
  obtain ⟨q2,far3,low3⟩ := nongrowing_inverse_at q K 2 14 0 0
    ha (by omega) zero low2 far2 y2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=7 at q2
  change carry q (K-3)=0 at far3
  change carry q 3=0 at low3
  have source : wordPrefix q 3=[3,7,7] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem growing_three_seven_seven_ports
    (q : Nat → Nat) (K Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[3,7,7,Y]) :
    ∃ a j f : Nat, a<2 ∧ j<2 ∧ f<2 ∧
      wordPrefix q 3=[12,4+9*a,3+9*j] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=j ∧
      carry q 3=j ∧ carry q (K-3)=f ∧
      SevenColumn.carry (3+9*j) f=j ∧
      OverflowTail [7,7,Y] (segment q 1 3) 12 1 1 := by
  have y1 : nextColumns q K 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 3 7 7 Y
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
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 3 4 1
    ha (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 (by simpa using y1)
  have upper2 : carry q (K-2+1)=a := by
    rw [show K-2+1=K-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 4 3 a
    ha (by decide) (by omega) one (by decide) (by decide) abit
    (by simpa using q1) low2 upper2 (by simpa using y2)
  have back : SevenColumn.carry (3+9*j) f=j := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have source : wordPrefix q 3=[12,4+9*a,3+9*j] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨a,j,f,abit,jbit,fbit,source,low1,rfl,low2,rfl,low3,rfl,back,tail⟩

private theorem growing_six_fourteen_fourteen_ports
    (q : Nat → Nat) (K Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[6,14,14,Y]) :
    ∃ a j f : Nat, a<2 ∧ j<2 ∧ f<2 ∧
      wordPrefix q 3=[15,8+9*a,6+9*j] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=j ∧
      carry q 3=j ∧ carry q (K-3)=f ∧
      SevenColumn.carry (6+9*j) f=j ∧
      OverflowTail [14,14,Y] (segment q 1 3) 15 1 1 := by
  have y1 : nextColumns q K 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q K 2=14 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 6 14 14 Y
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
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 6 8 1
    ha (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 (by simpa using y1)
  have upper2 : carry q (K-2+1)=a := by
    rw [show K-2+1=K-1 by omega]
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 8 6 a
    ha (by decide) (by omega) one (by decide) (by decide) abit
    (by simpa using q1) low2 upper2 (by simpa using y2)
  have back : SevenColumn.carry (6+9*j) f=j := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have source : wordPrefix q 3=[15,8+9*a,6+9*j] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨a,j,f,abit,jbit,fbit,source,low1,rfl,low2,rfl,low3,rfl,back,tail⟩

private theorem fourth_ports
    (q : Nat → Nat) (K lo : Nat) (ha : Admissible K q) (room : 4≤K)
    (low3 : carry q 3=lo) :
    ∃ l c : Nat,l<2 ∧ c<2 ∧
      carry q 4=l ∧ carry q (K-4)=c ∧
      l=SevenColumn.carry (q 3) lo ∧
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
  have forward : l=SevenColumn.carry (q 3) lo := by
    change SevenColumn.carry (q 3) (carry q 3)=SevenColumn.carry (q 3) lo
    rw [low3]
  have reverse : SevenColumn.carry (q 3) c=carry q (K-3) := by
    have h := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
    rw [show K-1-3=K-4 by omega] at h
    exact h.symm
  exact ⟨l,c,lbit,cbit,rfl,rfl,forward,reverse⟩

def ThreeSevenSevenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,7,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a j f l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ a<2 ∧ j<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
    wordPrefix (columnSum r R) 3=[12,4+9*a,3+9*j] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=j ∧
    carry (columnSum r R) 3=j ∧ carry (columnSum r R) (R-3)=f ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (3+9*j) f=j ∧
    l=SevenColumn.carry (columnSum r R 3) j ∧
    SevenColumn.carry (columnSum r R 3) c=f ∧
    columnSum d n 3=(columnSum r R 3+j)%10+(3+9*j+f)%10 ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (2+a),true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,j,Int.ofNat ((4+9*a+j)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,j,f,Int.ofNat ((3+9*j+f)%10),true⟩ ∧
    actualState R (columnSum r R) 4=
      ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
    OverflowTail [7,7,columnSum d n 3] (segment (columnSum r R) 1 3) 12 1 1 ∧
    (R=5 → j=1 ∧ f=a) ∧ (R=6 → f=j)

theorem previous_three_seven_seven
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,7,7]) :
    ThreeSevenSevenEarlierAt t n d := by
  have h0 : columnSum d n 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have n5 : n=5 := by omega
      have ad := canonical_admissible _ _ _ can
      have center := ad.2.2.2.2 2 (by omega) (by omega)
      rw [h2] at center
      omega
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have roomR : 5≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  by_cases zero : carry q R=0
  · obtain ⟨bad,_low1,_far1,_low2,_far2,_low3,_far3⟩ :=
      nongrowing_three_seven_seven_ports q R adR (by omega) zero image
    have first : q 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) bad
    have second : q 1=13 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) bad
    exact False.elim (actual_one_large_impossible (t-1) R r
      (by omega) (by omega) canR first (by change 11≤q 1; omega))
  · have one : carry q R=1 := by
      have bound := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    have head4 : wordPrefix (columnSum d n) 4=[3,7,7,columnSum d n 3] := by
      rw [prefix_four,h0,h1,h2]
    have image4 := (image_four q R n d (by omega) mapR).trans head4
    obtain ⟨a,j,f,abit,jbit,fbit,source,low1,far1,low2,far2,low3,far3,back,tail⟩ :=
      growing_three_seven_seven_ports q R (columnSum d n 3)
        adR (by omega) one image4
    have q0 : q 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=4+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=3+9*j := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have priorClock := actual_width_five_three (t-1) R r roomR canR
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      fourth_ports q R j adR (by omega) low3
    have reverse : SevenColumn.carry (q 3) c=f := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3+j)%10+(3+9*j+f)%10 := by
      have h := growing_emission q R 3 adR (by omega) (by omega) one
      change nextColumns q R 3=(q 3+carry q 3)%10+
        (q 2+carry q (R-3))%10 at h
      rw [mapR 3 (by omega),low3,q2,far3] at h
      exact h
    have cut1 := growing_next_cut q R 0 1 a (2+a) adR (by omega)
      one low1 far1 (by rw [q0]; omega)
    have cut2 := growing_next_cut q R 1 a j ((4+9*a+j)%10) adR (by omega)
      one low2 far2 (by rw [q1])
    have cut3 := growing_next_cut q R 2 j f ((3+9*j+f)%10) adR (by omega)
      one low3 far3 (by rw [q2])
    have cut4 := growing_next_cut q R 3 l c ((q 3+c)%10) adR (by omega)
      one low4 far4 rfl
    have fiveCorner : R=5 → j=1 ∧ f=a := by
      intro R5
      have center := adR.2.2.2.2 2 (by omega) (by omega)
      rw [q2] at center
      have final := far3
      rw [show R-3=2 by omega,low2] at final
      exact ⟨by omega,final.symm⟩
    have sixCorner : R=6 → f=j := by
      intro R6
      have final := far3
      rw [show R-3=3 by omega,low3] at final
      exact final.symm
    exact ⟨can,head,room6,by omega,r,R,a,j,f,l,c,canR,adR,roomR,priorClock,
      width,next,mapR,one,abit,jbit,fbit,lbit,cbit,source,low1,far1,low2,far2,
      low3,far3,low4,far4,back,forward,reverse,emission,cut1,cut2,cut3,cut4,
      tail,fiveCorner,sixCorner⟩

def SixFourteenFourteenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,14,14] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R=n ∧ carry (columnSum r R) R=0 ∧
      wordPrefix (columnSum r R) 3=[3,7,7] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=0 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [6,14,14,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
        ThreeSevenSevenEarlierAt (t-1) R r) ∨
     (R+1=n ∧ carry (columnSum r R) R=1 ∧
      ∃ a j f l c : Nat,a<2 ∧ j<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
        wordPrefix (columnSum r R) 3=[15,8+9*a,6+9*j] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=j ∧
        carry (columnSum r R) 3=j ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry (6+9*j) f=j ∧
        l=SevenColumn.carry (columnSum r R 3) j ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+j)%10+(6+9*j+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (5+a),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,j,Int.ofNat ((8+9*a+j)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,j,f,Int.ofNat ((6+9*j+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [14,14,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1 ∧
        (R=5 → j=0 ∧ f=a) ∧ (R=6 → f=j)))

theorem previous_six_fourteen_fourteen
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,14,14]) :
    SixFourteenFourteenEarlierAt t n d := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have roomR4 : 4≤R := by omega
  have image := (image_three q R n d (by omega) mapR).trans head
  have h0 : columnSum d n 0=6 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=14 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (columnSum d n) 4=[6,14,14,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  by_cases zero : carry q R=0
  · have width : R=n := by simpa [nextWidth,zero] using next
    obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
      nongrowing_six_fourteen_fourteen_ports q R adR (by omega) zero image
    have older := previous_three_seven_seven (t-1) R r (by omega) canR source
    have roomR6 : 6≤R := older.2.2.1
    have priorClock : 4≤t-1 := older.2.2.2.1
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      fourth_ports q R 0 adR (by omega) low3
    have reverse : SevenColumn.carry (q 3) c=0 := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3)%10+(q 3+c)%10 := by
      have h := folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
      rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
      simpa only [Nat.add_zero] using h
    have cut1 := nongrowing_next_cut q R 0 0 0 zero low1 far1
    have cut2 := nongrowing_next_cut q R 1 0 0 zero low2 far2
    have cut3 := nongrowing_next_cut q R 2 0 0 zero low3 far3
    have cut4 := nongrowing_next_cut q R 3 l c zero low4 far4
    have trace := nongrowing_prefix q R 4 [6,14,14,columnSum d n 3]
      adR (by omega) zero image4
    exact ⟨can,head,by omega,by omega,r,R,canR,adR,by omega,by omega,next,mapR,
      Or.inl ⟨width,zero,source,low1,far1,low2,far2,low3,far3,
        l,c,lbit,cbit,low4,far4,forward,reverse,emission,cut1,cut2,cut3,cut4,
        trace,older⟩⟩
  · have one : carry q R=1 := by
      have bound := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨a,j,f,abit,jbit,fbit,source,low1,far1,low2,far2,low3,far3,back,tail⟩ :=
      growing_six_fourteen_fourteen_ports q R (columnSum d n 3)
        adR roomR4 one image4
    have q0 : q 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=8+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=6+9*j := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have roomR : 5≤R := by
      by_cases wide : 5≤R
      · exact wide
      · have R4 : R=4 := by omega
        have reflected := adR.2.2.2.1 1 (by omega)
        rw [show R-1-1=2 by omega,q1,q2] at reflected
        omega
    have priorClock := actual_width_five_three (t-1) R r roomR canR
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      fourth_ports q R j adR (by omega) low3
    have reverse : SevenColumn.carry (q 3) c=f := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3+j)%10+(6+9*j+f)%10 := by
      have h := growing_emission q R 3 adR (by omega) (by omega) one
      change nextColumns q R 3=(q 3+carry q 3)%10+
        (q 2+carry q (R-3))%10 at h
      rw [mapR 3 (by omega),low3,q2,far3] at h
      exact h
    have cut1 := growing_next_cut q R 0 1 a (5+a) adR (by omega)
      one low1 far1 (by rw [q0]; omega)
    have cut2 := growing_next_cut q R 1 a j ((8+9*a+j)%10) adR (by omega)
      one low2 far2 (by rw [q1])
    have cut3 := growing_next_cut q R 2 j f ((6+9*j+f)%10) adR (by omega)
      one low3 far3 (by rw [q2])
    have cut4 := growing_next_cut q R 3 l c ((q 3+c)%10) adR (by omega)
      one low4 far4 rfl
    have fiveCorner : R=5 → j=0 ∧ f=a := by
      intro R5
      have center := adR.2.2.2.2 2 (by omega) (by omega)
      rw [q2] at center
      have final := far3
      rw [show R-3=2 by omega,low2] at final
      exact ⟨by omega,final.symm⟩
    have sixCorner : R=6 → f=j := by
      intro R6
      have final := far3
      rw [show R-3=3 by omega,low3] at final
      exact final.symm
    exact ⟨can,head,by omega,by omega,r,R,canR,adR,roomR,priorClock,next,mapR,
      Or.inr ⟨width,one,a,j,f,l,c,abit,jbit,fbit,lbit,cbit,source,
        low1,far1,low2,far2,low3,far3,low4,far4,back,forward,reverse,emission,
        cut1,cut2,cut3,cut4,tail,fiveCorner,sixCorner⟩⟩

end Direct196Overflow.BSixFourteenFourteenReturn

#print axioms Direct196Overflow.BSixFourteenFourteenReturn.previous_three_seven_seven
#print axioms Direct196Overflow.BSixFourteenFourteenReturn.previous_six_fourteen_fourteen
#print axioms Direct196Overflow.BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt
#print axioms Direct196Overflow.BSixFourteenFourteenReturn.SixFourteenFourteenEarlierAt
