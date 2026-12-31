import P196.Actual196FourteenSourceNineReturnSlice03
import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-! SOURCE_ONLY_UNCOMPILED.
The width-five actual family [15,8+9*a,6+9*j] reduces to a=0,j=1.
The SAME supplied current row retains its SAME nongrowing predecessor
[7,14,7], then one growing predecessor [16,7+9*u,9*v], v<=u and v<=w.
Every own-width map, physical port, fourth-column equation, cut and
width-five/six correlation is retained. No fourth or clock entrance premise
is added. The seed pair [7,18] at width three is outside the stated scope.
The existing actual-three-large exclusion, non-nine inverse, growing
balance, growing output bounds and first-two nongrowing equations are
called directly. Literal private utilities have zero new mathematical credit.
No native/checker action, transition query, enumeration, provider replay
or historical-object restoration is represented by this source.
-/
namespace Direct196Overflow.BFifteenEightFamilyReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196FourteenSourceNineReturnSlice
  (prefix_two prefix_three prefix_four image_two image_three image_four
   growing_four_frame nongrowing_prefix growing_actual_interior_balance
   actual_width_five_three actual_three_large_impossible
   forward_head_gt_ten_nongrowing short_forward_nongrowing
   nongrowth_front_equations overflow_uncons)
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

private theorem seven_eighteen_image_impossible
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 2≤K)
    (head : wordPrefix (nextColumns q K) 2=[7,18]) : False := by
  have dead : ∀ s,OverflowTail [18] s 16 1 1 → False := by
    intro s tail
    obtain ⟨x,z,_r,_source,_xbound,zbit,back,out,_rest⟩ := overflow_uncons tail
    have bounds := growing_output_bounds 7 1 18 x z
      (by decide) zbit back out
    omega
  have zero := short_forward_nongrowing 7 [18]
    (by decide) (by decide) dead q K ha (by simpa using room) head
  have out0 : nextColumns q K 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have out1 : nextColumns q K 1=18 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  obtain ⟨first,second,_reverse⟩ := nongrowth_front_equations q K ha room zero
  have far1bit := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have far2bit := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
  have bound := ha.2.2.1 1 (by omega)
  rw [out0] at first
  have far1 : carry q (K-1)=1 := by omega
  rw [out1,far1] at second
  by_cases small : q 1<10
  · have quotient : q 1/10=0 := Nat.div_eq_of_lt small
    rw [quotient] at second
    omega
  · have quotient : q 1/10=1 := by omega
    rw [quotient] at second
    omega

private theorem nongrowing_seven_fourteen_pair
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (room : 2≤K)
    (zero : carry q K=0)
    (out0 : nextColumns q K 0=7) (out1 : nextColumns q K 1=14) :
    q 0=3 ∧ q 1=17 ∧ carry q 1=0 ∧ carry q (K-1)=1 ∧
      carry q 2=1 ∧ carry q (K-2)=0 := by
  obtain ⟨q0,far1,low1⟩ := nongrowing_inverse_at q K 0 7 0 0
    ha (by omega) zero rfl (by simpa using zero) out0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=3 at q0
  change carry q (K-1)=1 at far1
  change carry q 1=0 at low1
  obtain ⟨q1,far2,low2⟩ := nongrowing_inverse_at q K 1 14 0 1
    ha (by omega) zero low1 far1 out1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=17 at q1
  change carry q (K-2)=0 at far2
  change carry q 2=1 at low2
  exact ⟨q0,q1,low1,far1,low2,far2⟩

private theorem seven_fourteen_growing_lower
    (v : Nat) (s : List Nat)
    (tail : OverflowTail [14,v] s 16 1 1) : 6≤v := by
  obtain ⟨x,a,_r,_source,xbound,abit,back,out,rest⟩ := overflow_uncons tail
  obtain ⟨b,bbit,reverse⟩ := rest.outer_carry
  obtain ⟨xform,low⟩ := growing_source_balance 7 7 1 x a b
    (by decide) (by decide) (by decide) xbound abit bbit back out reverse
  rw [low,xform] at rest
  obtain ⟨y,c,_s,_source2,_ybound,cbit,back2,out2,_rest2⟩ := overflow_uncons rest
  have bounds := growing_output_bounds 7 a v y c abit cbit back2 out2
  omega

private theorem growing_seven_equal_cell
    (x a b f : Nat) (bound : x≤18)
    (abit : a<2) (bbit : b<2) (fbit : f<2)
    (reverse : (x+f)/10=b)
    (out : 7=(x+a)%10+(7+9*a+b)%10) :
    x=9*b ∧ (x+a)/10=b ∧ b≤a ∧ b≤f := by
  have acases : a=0 ∨ a=1 := by omega
  have bcases : b=0 ∨ b=1 := by omega
  have fcases : f=0 ∨ f=1 := by omega
  rcases acases with rfl | rfl <;>
    rcases bcases with rfl | rfl <;>
    rcases fcases with rfl | rfl
  all_goals
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add] at reverse out
    refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem nongrowing_fifteen_family_ports
    (q : Nat → Nat) (K a j : Nat) (ha : Admissible K q) (room : 3≤K)
    (abit : a<2) (jbit : j<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[15,8+9*a,6+9*j]) :
    wordPrefix q 3=[7,14+4*a,2+5*j+10*a] ∧
      carry q 1=0 ∧ carry q (K-1)=1 ∧
      carry q 2=1 ∧ carry q (K-2)=a ∧
      carry q 3=a ∧ carry q (K-3)=1-j := by
  have out0 : nextColumns q K 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have out1 : nextColumns q K 1=8+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q K 2=6+9*j :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := nongrowing_inverse_at q K 0 15 0 0
    ha (by omega) zero rfl (by simpa using zero) out0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=7 at q0
  change carry q (K-1)=1 at far1
  change carry q 1=0 at low1
  obtain ⟨q1raw,far2raw,low2⟩ := nongrowing_inverse_at q K 1 (8+9*a) 0 1
    ha (by omega) zero low1 far1 out1
    (by omega) (by omega) (by omega) (by decide)
  change q 1=10+(8+9*a)/2 at q1raw
  change carry q (K-2)=(8+9*a)%2 at far2raw
  have q1 : q 1=14+4*a := by
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> omega
  have far2 : carry q (K-2)=a := by
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> omega
  change carry q 2=1 at low2
  obtain ⟨q2raw,far3raw,low3⟩ := nongrowing_inverse_at q K 2 (6+9*j) 1 a
    ha (by omega) zero low2 far2 out2
    (by omega) (by omega) (by omega) (by decide)
  change q 2=10*a+(6+9*j-1)/2 at q2raw
  change carry q (K-3)=(6+9*j-1)%2 at far3raw
  have q2 : q 2=2+5*j+10*a := by
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> omega
  have far3 : carry q (K-3)=1-j := by
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> omega
  change carry q 3=a at low3
  have source : wordPrefix q 3=[7,14+4*a,2+5*j+10*a] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem growing_seven_fourteen_seven_ports
    (q : Nat → Nat) (K Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[7,14,7,Y]) :
    ∃ u v w : Nat,u<2 ∧ v<2 ∧ w<2 ∧ v≤u ∧ v≤w ∧
      wordPrefix q 3=[16,7+9*u,9*v] ∧
      carry q 1=1 ∧ carry q (K-1)=u ∧
      carry q 2=u ∧ carry q (K-2)=v ∧
      carry q 3=v ∧ carry q (K-3)=w ∧
      SevenColumn.carry (9*v) w=v ∧
      OverflowTail [14,7,Y] (segment q 1 3) 16 1 1 := by
  have out1 : nextColumns q K 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q K 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 7 14 7 Y
    (by decide) (by decide) q K ha room one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let u := carry q (K-1)
  let v := carry q (K-2)
  let w := carry q (K-3)
  have ubit : u<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have vbit : v<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have wbit : w<2 := by
    have h := carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 7 7 1
    ha (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa using q0) low1 upper1 (by simpa using out1)
  have reverse : (q 2+w)/10=v := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega] at h
    exact h.symm
  have emitted : 7=(q 2+u)%10+(7+9*u+v)%10 := by
    have h := growing_emission q K 2 ha (by decide) (by omega) one
    rw [out2,low2,q1] at h
    exact h
  obtain ⟨q2,low3raw,order,backOrder⟩ :=
    growing_seven_equal_cell (q 2) u v w (ha.2.2.1 2 (by omega))
      ubit vbit wbit reverse emitted
  have low3 : carry q 3=v := by
    change (q 2+carry q 2)/10=v
    rw [low2]
    exact low3raw
  have back : SevenColumn.carry (9*v) w=v := by
    change (9*v+w)/10=v
    rw [← q2]
    exact reverse
  have source : wordPrefix q 3=[16,7+9*u,9*v] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨u,v,w,ubit,vbit,wbit,order,backOrder,source,low1,rfl,
    low2,rfl,low3,rfl,back,tail⟩

theorem actual_seven_eighteen_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 2=[7,18]) : False := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have image := (image_two q R n d (by omega) mapR).trans head
  exact seven_eighteen_image_impossible q R adR (by omega) image

theorem actual_seven_fourteen_two_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[7,14,2]) : False := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have image := (image_three q R n d (by omega) mapR).trans head
  have dead : ∀ s,OverflowTail [14,2] s 16 1 1 → False := by
    intro s tail
    have lower := seven_fourteen_growing_lower 2 s tail
    omega
  have zero := short_forward_nongrowing 7 [14,2]
    (by decide) (by decide) dead q R adR (by simpa using (show 3≤R by omega)) image
  have width : R=n := by simpa [nextWidth,zero] using next
  have out0 : nextColumns q R 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have out1 : nextColumns q R 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  obtain ⟨first,second,_low1,_far1,_low2,_far2⟩ :=
    nongrowing_seven_fourteen_pair q R adR (by omega) zero out0 out1
  exact actual_three_large_impossible (t-1) R r (by omega) (by omega) canR
    first (by change 13≤q 1; omega)

def SevenFourteenSevenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[7,14,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R u v w l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    u<2 ∧ v<2 ∧ w<2 ∧ l<2 ∧ c<2 ∧ v≤u ∧ v≤w ∧
    wordPrefix (columnSum r R) 3=[16,7+9*u,9*v] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=u ∧
    carry (columnSum r R) 2=u ∧ carry (columnSum r R) (R-2)=v ∧
    carry (columnSum r R) 3=v ∧ carry (columnSum r R) (R-3)=w ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (9*v) w=v ∧
    l=SevenColumn.carry (columnSum r R 3) v ∧
    SevenColumn.carry (columnSum r R 3) c=w ∧
    columnSum d n 3=(columnSum r R 3+v)%10+(9*v+w)%10 ∧
    actualState R (columnSum r R) 1=⟨1,1,u,Int.ofNat (6+u),true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,u,v,Int.ofNat ((7+9*u+v)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,v,w,Int.ofNat ((9*v+w)%10),true⟩ ∧
    actualState R (columnSum r R) 4=
      ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
    OverflowTail [14,7,columnSum d n 3] (segment (columnSum r R) 1 3) 16 1 1 ∧
    (R=5 → v=0 ∧ w=u ∧ columnSum r R 3=7+9*u) ∧
    (R=6 → w=v ∧ columnSum r R 3=9*v)

theorem previous_seven_fourteen_seven
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[7,14,7]) :
    SevenFourteenSevenEarlierAt t n d := by
  have h0 : columnSum d n 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=14 :=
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
  have out0 := (mapR 0 (by omega)).trans h0
  have out1 := (mapR 1 (by omega)).trans h1
  have one : carry q R=1 := by
    by_cases zero : carry q R=0
    · have width : R=n := by simpa [nextWidth,zero] using next
      obtain ⟨first,second,_low1,_far1,_low2,_far2⟩ :=
        nongrowing_seven_fourteen_pair q R adR (by omega) zero out0 out1
      exact False.elim (actual_three_large_impossible (t-1) R r
        (by omega) (by omega) canR first (by change 13≤q 1; omega))
    · have bound := carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
  have width : R+1=n := by simpa [nextWidth,one] using next
  have head4 : wordPrefix (columnSum d n) 4=[7,14,7,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  obtain ⟨u,v,w,ubit,vbit,wbit,order,backOrder,source,low1,far1,
    low2,far2,low3,far3,back,tail⟩ :=
    growing_seven_fourteen_seven_ports q R (columnSum d n 3)
      adR (by omega) one image4
  have q0 : q 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=7+9*u := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : q 2=9*v := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have priorClock := actual_width_five_three (t-1) R r roomR canR
  obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
    fourth_ports q R v adR (by omega) low3
  have reverse : SevenColumn.carry (q 3) c=w := reverseRaw.trans far3
  have emission : columnSum d n 3=(q 3+v)%10+(9*v+w)%10 := by
    have h := growing_emission q R 3 adR (by omega) (by omega) one
    change nextColumns q R 3=(q 3+carry q 3)%10+
      (q 2+carry q (R-3))%10 at h
    rw [mapR 3 (by omega),low3,q2,far3] at h
    exact h
  have cut1 := growing_next_cut q R 0 1 u (6+u) adR (by omega)
    one low1 far1 (by rw [q0]; omega)
  have cut2 := growing_next_cut q R 1 u v ((7+9*u+v)%10) adR (by omega)
    one low2 far2 (by rw [q1])
  have cut3 := growing_next_cut q R 2 v w ((9*v+w)%10) adR (by omega)
    one low3 far3 (by rw [q2])
  have cut4 := growing_next_cut q R 3 l c ((q 3+c)%10) adR (by omega)
    one low4 far4 rfl
  have fiveCorner : R=5 → v=0 ∧ w=u ∧ q 3=7+9*u := by
    intro R5
    have center := adR.2.2.2.2 2 (by omega) (by omega)
    rw [q2] at center
    have final := far3
    rw [show R-3=2 by omega,low2] at final
    have reflected := adR.2.2.2.1 1 (by omega)
    rw [show R-1-1=3 by omega,q1] at reflected
    exact ⟨by omega,final.symm,reflected.symm⟩
  have sixCorner : R=6 → w=v ∧ q 3=9*v := by
    intro R6
    have final := far3
    rw [show R-3=3 by omega,low3] at final
    have reflected := adR.2.2.2.1 2 (by omega)
    rw [show R-1-2=3 by omega,q2] at reflected
    exact ⟨final.symm,reflected.symm⟩
  exact ⟨can,head,room6,by omega,r,R,u,v,w,l,c,canR,adR,roomR,priorClock,
    width,next,mapR,one,ubit,vbit,wbit,lbit,cbit,order,backOrder,source,
    low1,far1,low2,far2,low3,far3,low4,far4,back,forward,reverse,emission,
    cut1,cut2,cut3,cut4,tail,fiveCorner,sixCorner⟩

def FifteenEightFamilyEarlierAt (t n a j : Nat) (d : Nat → Nat) : Prop :=
  a<2 ∧ j<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[15,8+9*a,6+9*j] ∧
  a=0 ∧ j=1 ∧ 6≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    6≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 3=[7,14,7] ∧ l<2 ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 0 ∧
    SevenColumn.carry (columnSum r R 3) c=0 ∧
    columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
    NoOverflow [15,8,15,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    SevenFourteenSevenEarlierAt (t-1) R r

theorem previous_fifteen_eight_family
    (t n a j : Nat) (d : Nat → Nat) (abit : a<2) (jbit : j<2)
    (room : 5≤n) (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[15,8+9*a,6+9*j]) :
    FifteenEightFamilyEarlierAt t n a j d := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have first : columnSum d n 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have zero := forward_head_gt_ten_nongrowing q R adR
    (by rw [mapR 0 (by omega),first] <;> decide)
  have width : R=n := by simpa [nextWidth,zero] using next
  have image := (image_three q R n d (by omega) mapR).trans head
  obtain ⟨source,low1,far1,low2,far2raw,low3raw,far3raw⟩ :=
    nongrowing_fifteen_family_ports q R a j adR (by omega) abit jbit zero image
  have q0 : q 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : q 1=14+4*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have a0 : a=0 := by
    by_cases small : a=0
    · exact small
    · have a1 : a=1 := by omega
      have bad : wordPrefix q 2=[7,18] := by
        rw [prefix_two,q0,q1,a1]
      exact False.elim (actual_seven_eighteen_impossible
        (t-1) R r (by omega) canR bad)
  have j1 : j=1 := by
    by_cases large : j=1
    · exact large
    · have j0 : j=0 := by omega
      have bad : wordPrefix q 3=[7,14,2] := by
        simpa only [a0,j0,Nat.mul_zero,Nat.add_zero] using source
      exact False.elim (actual_seven_fourteen_two_impossible
        (t-1) R r (by omega) canR bad)
  have refined : wordPrefix q 3=[7,14,7] := by
    simpa only [a0,j1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using source
  have far2 : carry q (R-2)=0 := far2raw.trans a0
  have low3 : carry q 3=0 := low3raw.trans a0
  have far3 : carry q (R-3)=0 := by simpa only [j1] using far3raw
  have older := previous_seven_fourteen_seven (t-1) R r (by omega) canR refined
  have roomR6 : 6≤R := older.2.2.1
  have priorClock : 4≤t-1 := older.2.2.2.1
  obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
    fourth_ports q R 0 adR (by omega) low3
  have reverse : SevenColumn.carry (q 3) c=0 := reverseRaw.trans far3
  have emission : columnSum d n 3=(q 3)%10+(q 3+c)%10 := by
    have h := folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
    rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
    simpa only [Nat.add_zero] using h
  have cut1 := nongrowing_next_cut q R 0 0 1 zero low1 far1
  have cut2 := nongrowing_next_cut q R 1 1 0 zero low2 far2
  have cut3 := nongrowing_next_cut q R 2 0 0 zero low3 far3
  have cut4 := nongrowing_next_cut q R 3 l c zero low4 far4
  have currentHead : wordPrefix (columnSum d n) 3=[15,8,15] := by
    simpa only [a0,j1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using head
  have second : columnSum d n 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) currentHead
  have third : columnSum d n 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) currentHead
  have head4 : wordPrefix (columnSum d n) 4=[15,8,15,columnSum d n 3] := by
    rw [prefix_four,first,second,third]
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  have trace := nongrowing_prefix q R 4 [15,8,15,columnSum d n 3]
    adR (by omega) zero image4
  exact ⟨abit,jbit,can,head,a0,j1,by omega,by omega,r,R,l,c,
    canR,adR,roomR6,priorClock,width,next,mapR,zero,refined,lbit,cbit,
    low1,far1,low2,far2,low3,far3,low4,far4,forward,reverse,emission,
    cut1,cut2,cut3,cut4,trace,older⟩

end Direct196Overflow.BFifteenEightFamilyReturn

#print axioms Direct196Overflow.BFifteenEightFamilyReturn.actual_seven_eighteen_impossible
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.actual_seven_fourteen_two_impossible
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.previous_seven_fourteen_seven
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.previous_fifteen_eight_family
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt
#print axioms Direct196Overflow.BFifteenEightFamilyReturn.FifteenEightFamilyEarlierAt
