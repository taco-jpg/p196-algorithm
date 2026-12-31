import Lean
import P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-! SOURCE_ONLY_UNCOMPILED.
Necessary SAME-row ancestry for actual [16,16,9*v], v<2, at supplied own
width at least five. Both zero and nine are retained. The SAME nongrowing
row [8,8,4*v] has a nongrowing [4,4,2*v] predecessor or the complete
growing family [17,9*a,4*v+9*b]. Only the actual [17,0,0] arm is excluded.
All canonical clocks, own widths, complete pointwise maps, original fourth
equations and physical cuts are retained. The growing width-four corner
is retained for v=0; no uniform width-five premise is added to that source.
Existing equal/interior balances, non-nine and zero-port inversion APIs are
consumed directly. Attributed literal utilities receive zero new credit.
No native, original transition query, enumeration or provider replay.
-/
namespace Direct196Overflow.BSixteenSixteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Agent107.FoldedTransducer
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons prefix_three prefix_four image_three image_four
   growing_four_frame nongrowing_prefix growing_actual_interior_balance
   growing_actual_equal_balance actual_width_five_three
   actual_width_four_positive forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "acceptedEightEightZeroPorts" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
    `Actual196TwoFourteenOuterOneZero.zero_zero_ports))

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

private theorem actual_nongrowing_relation
    (t L u v w : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [u,v,w])
    (hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [u,v,w] →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [u,v,w] (wordPrefix (columnSum e K) 3) 0 0 := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [u,v,w] ha hK ho hip
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hno⟩

private theorem zero_high_one_source
    (C z : Nat) (_hC : C<19) (hz : z<2)
    (reverse : SevenColumn.carry C z=1)
    (emission : 0=lowDigit C 0+lowDigit C z) : C=10 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at reverse emission
  have remZero : C%10=0 := by omega
  have division := Nat.mod_add_div C 10
  rcases (show C/10=0 ∨ C/10=1 by omega) with quotientZero | quotientOne
  · have Czero : C=0 := by omega
    rw [Czero] at reverse
    simp only [Nat.zero_add] at reverse
    omega
  · omega

private theorem nongrowing_cell_at
    (q : Nat → Nat) (K i y lo hi : Nat) (ha : Admissible K q)
    (fit : i<K) (zero : carry q K=0)
    (low : carry q i=lo) (high : carry q (K-i)=hi)
    (out : nextColumns q K i=y) :
    carry q (K-(i+1))<2 ∧
      SevenColumn.carry (q i) (carry q (K-(i+1)))=hi ∧
      y=lowDigit (q i) lo+lowDigit (q i) (carry q (K-(i+1))) ∧
      carry q (i+1)=SevenColumn.carry (q i) lo := by
  have bound := carry_bounded q K ha.2.2.1 (K-(i+1)) (Nat.sub_le K (i+1))
  have reverse := (folded_carry_transition q K i fit ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega,high] at reverse
  have emitted := folded_emission_no_overflow q K i fit ha.2.2.2.1 zero
  rw [show K-1-i=K-(i+1) by omega,low,out] at emitted
  have next : carry q (i+1)=SevenColumn.carry (q i) lo := by
    change SevenColumn.carry (q i) (carry q i)=SevenColumn.carry (q i) lo
    rw [low]
  exact ⟨by omega,reverse.symm,emitted,next⟩

private theorem nongrowing_zero_nine_at
    (q : Nat → Nat) (K i v : Nat) (ha : Admissible K q)
    (fit : i<K) (vbit : v<2) (zero : carry q K=0)
    (low : carry q i=0) (high : carry q (K-i)=0)
    (out : nextColumns q K i=9*v) :
    q i=4*v ∧ carry q (K-(i+1))=v ∧ carry q (i+1)=0 := by
  obtain ⟨farbit,reverse,emitted,next⟩ :=
    nongrowing_cell_at q K i (9*v) 0 0 ha fit zero low high out
  have bound : q i<19 := by have h:=ha.2.2.1 i fit; omega
  rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
  · obtain ⟨source,far,lowSource⟩ :=
      acceptedEightEightZeroPorts (q i) (carry q (K-(i+1)))
        bound farbit reverse (by simpa using emitted)
    exact ⟨by simpa using source,far,next.trans lowSource⟩
  · obtain ⟨source,far,lowSource⟩ :=
      nine_zero_ports (q i) (carry q (K-(i+1)))
        bound farbit reverse (by simpa using emitted)
    exact ⟨by simpa using source,far,next.trans lowSource⟩

private theorem nongrowing_zero_four_at
    (q : Nat → Nat) (K i v : Nat) (ha : Admissible K q)
    (fit : i<K) (vbit : v<2) (zero : carry q K=0)
    (low : carry q i=0) (high : carry q (K-i)=0)
    (out : nextColumns q K i=4*v) :
    q i=2*v ∧ carry q (K-(i+1))=0 ∧ carry q (i+1)=0 := by
  rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
  · obtain ⟨farbit,reverse,emitted,next⟩ :=
      nongrowing_cell_at q K i 0 0 0 ha fit zero low high
        (by simpa using out)
    have bound : q i<19 := by have h:=ha.2.2.1 i fit; omega
    obtain ⟨source,far,lowSource⟩ :=
      acceptedEightEightZeroPorts (q i) (carry q (K-(i+1)))
        bound farbit reverse emitted
    exact ⟨by simpa using source,far,next.trans lowSource⟩
  · obtain ⟨source,far,next⟩ := nongrowing_inverse_at q K i 4 0 0
      ha fit zero low high (by simpa using out)
      (by decide) (by decide) (by decide) (by decide)
    exact ⟨by simpa using source,by simpa using far,next⟩

private theorem nongrowing_sixteen_sixteen_ports
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (room : 3≤K)
    (vbit : v<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[16,16,9*v]) :
    wordPrefix q 3=[8,8,4*v] ∧
      carry q 1=0 ∧ carry q (K-1)=0 ∧
      carry q 2=0 ∧ carry q (K-2)=0 ∧
      carry q 3=0 ∧ carry q (K-3)=v := by
  have out0 : nextColumns q K 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have out1 : nextColumns q K 1=16 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q K 2=9*v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := nongrowing_inverse_at q K 0 16 0 0
    ha (by omega) zero rfl (by simpa using zero) out0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=8 at q0
  change carry q (K-1)=0 at far1
  change carry q 1=0 at low1
  obtain ⟨q1,far2,low2⟩ := nongrowing_inverse_at q K 1 16 0 0
    ha (by omega) zero low1 far1 out1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=8 at q1
  change carry q (K-2)=0 at far2
  change carry q 2=0 at low2
  obtain ⟨q2,far3,low3⟩ := nongrowing_zero_nine_at
    q K 2 v ha (by omega) vbit zero low2 far2 out2
  have source : wordPrefix q 3=[8,8,4*v] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_eight_eight_ports
    (q : Nat → Nat) (K v : Nat) (ha : Admissible K q) (room : 3≤K)
    (vbit : v<2) (zero : carry q K=0)
    (head : wordPrefix (nextColumns q K) 3=[8,8,4*v]) :
    wordPrefix q 3=[4,4,2*v] ∧
      carry q 1=0 ∧ carry q (K-1)=0 ∧
      carry q 2=0 ∧ carry q (K-2)=0 ∧
      carry q 3=0 ∧ carry q (K-3)=0 := by
  have out0 : nextColumns q K 0=8 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have out1 : nextColumns q K 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q K 2=4*v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,far1,low1⟩ := nongrowing_inverse_at q K 0 8 0 0
    ha (by omega) zero rfl (by simpa using zero) out0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=4 at q0
  change carry q (K-1)=0 at far1
  change carry q 1=0 at low1
  obtain ⟨q1,far2,low2⟩ := nongrowing_inverse_at q K 1 8 0 0
    ha (by omega) zero low1 far1 out1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=4 at q1
  change carry q (K-2)=0 at far2
  change carry q 2=0 at low2
  obtain ⟨q2,far3,low3⟩ := nongrowing_zero_four_at
    q K 2 v ha (by omega) vbit zero low2 far2 out2
  have source : wordPrefix q 3=[4,4,2*v] := by rw [prefix_three,q0,q1,q2]
  exact ⟨source,low1,far1,low2,far2,low3,far3⟩

private theorem nongrowing_seventeen_zero_zero_impossible
    (s : List Nat) (tail : NoOverflow [17,0,0] s 0 0) : False := by
  obtain ⟨A,x,_s1,_source,hA,hx,reverse0,emission0,tail0⟩ :=
    nongrowing_uncons tail
  obtain ⟨_A8,far1,low1⟩ := nongrowing_inverse_unique 17 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx reverse0 emission0
  change x=1 at far1
  change SevenColumn.carry A 0=0 at low1
  rw [low1,far1] at tail0
  obtain ⟨B,y,_s2,_source1,hB,hy,reverse1,emission1,tail1⟩ :=
    nongrowing_uncons tail0
  have B10 : B=10 := zero_high_one_source B y hB hy reverse1 emission1
  have y0 : y=0 := by
    rw [B10] at emission1
    simp only [SevenColumn.lowDigit] at emission1
    omega
  have low2 : SevenColumn.carry B 0=1 := by rw [B10]; rfl
  rw [low2,y0] at tail1
  obtain ⟨C,z,_s3,_source2,_hC,_hz,reverse2,emission2,_rest⟩ :=
    nongrowing_uncons tail1
  exact Actual196TwoFourteenOuterOneZero.zero_low_one_high_zero_impossible
    C z reverse2 emission2

/-- The zero-zero growing branch is excluded on its SAME actual row.
Only its own width at least four and the supplied three-column head are used. -/
theorem actual_seventeen_zero_zero_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[17,0,0]) : False := by
  have mode : ∀ q K,Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[17,0,0] → carry q K=0 := by
    intro q K ad _fit image
    have first : nextColumns q K 0=17 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨_e,_K,_canK,_width,_next,_map,_zero,ng⟩ :=
    actual_nongrowing_relation t n 17 0 0 d room can head mode
  exact nongrowing_seventeen_zero_zero_impossible _ ng

private theorem nine_reverse_order
    (a b : Nat) (abit : a<2) (bbit : b<2)
    (reverse : SevenColumn.carry (9*a) b=a) : a≤b := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  · omega
  · simp only [Nat.mul_one,SevenColumn.carry] at reverse
    omega

private theorem growing_eight_eight_ports
    (q : Nat → Nat) (K v Y : Nat) (ha : Admissible K q) (room : 4≤K)
    (vbit : v<2) (one : carry q K=1)
    (head : wordPrefix (nextColumns q K) 4=[8,8,4*v,Y]) :
    ∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2 ∧
      wordPrefix q 3=[17,9*a,4*v+9*b] ∧
      carry q 1=1 ∧ carry q (K-1)=a ∧
      carry q 2=a ∧ carry q (K-2)=b ∧
      carry q 3=b ∧ carry q (K-3)=f ∧
      SevenColumn.carry (9*a) b=a ∧
      SevenColumn.carry (4*v+9*b) f=b ∧
      (v=0 → b≤a) ∧ (v=1 → a≤b) ∧
      OverflowTail [8,4*v,Y] (segment q 1 3) 17 1 1 := by
  have out1 : nextColumns q K 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have out2 : nextColumns q K 2=4*v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  obtain ⟨q0,tail⟩ := growing_four_frame 8 8 (4*v) Y
    (by decide) (by decide) q K ha room one head
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [q0]
  let a := carry q (K-1)
  let b := carry q (K-2)
  let f := carry q (K-3)
  have abit : a<2 := by
    have h:=carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
    change carry q (K-1)<2
    omega
  have bbit : b<2 := by
    have h:=carry_bounded q K ha.2.2.1 (K-2) (Nat.sub_le K 2)
    change carry q (K-2)<2
    omega
  have fbit : f<2 := by
    have h:=carry_bounded q K ha.2.2.1 (K-3) (Nat.sub_le K 3)
    change carry q (K-3)<2
    omega
  have upper1 : carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact one
  obtain ⟨q1,low2,_order1⟩ := growing_actual_equal_balance q K 1 8 1
    ha (by decide) (by omega) one (by decide)
    (by simpa using q0) low1 upper1 out1
  change q 1=9*a at q1
  change carry q 2=a at low2
  have upper2 : carry q (K-2+1)=a := by
    rw [show K-2+1=K-1 by omega]
  have back1 : SevenColumn.carry (9*a) b=a := by
    have h := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
    rw [show K-1-1=K-2 by omega,q1] at h
    exact h.symm
  have third : q 2=4*v+9*b ∧ carry q 3=b ∧
      (v=0 → b≤a) ∧ (v=1 → a≤b) := by
    rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
    · obtain ⟨q2,low3,order⟩ := growing_actual_equal_balance q K 2 0 a
        ha (by decide) (by omega) one abit
        (by simpa only [Nat.zero_add] using q1) low2 upper2
        (by simpa using out2)
      refine ⟨by simpa using q2,low3,?_,?_⟩
      · intro _v0
        exact order
      · intro impossible
        omega
    · obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 0 4 a
        ha (by decide) (by omega) one (by decide) (by decide) abit
        (by simpa only [Nat.zero_add] using q1) low2 upper2
        (by simpa using out2)
      refine ⟨by simpa using q2,low3,?_,?_⟩
      · intro impossible
        omega
      · intro _v1
        exact nine_reverse_order a b abit bbit back1
  obtain ⟨q2,low3,order0,order1⟩ := third
  have back2 : SevenColumn.carry (4*v+9*b) f=b := by
    have h := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
    rw [show K-1-2=K-3 by omega,q2] at h
    exact h.symm
  have source : wordPrefix q 3=[17,9*a,4*v+9*b] := by
    rw [prefix_three,q0,q1,q2]
  exact ⟨a,b,f,abit,bbit,fbit,source,low1,rfl,low2,rfl,low3,rfl,
    back1,back2,order0,order1,tail⟩

def EightEightEarlierAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  v<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[8,8,4*v] ∧ 5≤n ∧ 3≤t ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    4≤R ∧ 2≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧
      wordPrefix (columnSum r R) 3=[4,4,2*v] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=0 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [8,8,4*v,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      ∃ a b f l c : Nat,a<2 ∧ b<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
        wordPrefix (columnSum r R) 3=[17,9*a,4*v+9*b] ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
        carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=b ∧
        carry (columnSum r R) 3=b ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry (9*a) b=a ∧
        SevenColumn.carry (4*v+9*b) f=b ∧
        (v=0 → a=1 ∧ b=1 ∧ f=1) ∧ (v=1 → a≤b) ∧
        l=SevenColumn.carry (columnSum r R 3) b ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+b)%10+(4*v+9*b+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (7+a),true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,a,b,Int.ofNat ((9*a+b)%10),true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,b,f,Int.ofNat ((4*v+9*b+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [8,4*v,columnSum d n 3]
          (segment (columnSum r R) 1 3) 17 1 1 ∧
        (v=1 → 5≤R) ∧
        (R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ columnSum r R 3=17) ∧
        (R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ columnSum r R 3=0)))

/-- Preserve both modes of the SAME actual predecessor. The low zero-zero
growing source is removed only by its actual obstruction, after selection. -/
theorem previous_eight_eight_zero_or_four
    (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[8,8,4*v]) :
    EightEightEarlierAt t n v d := by
  have clock := actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q := columnSum r R
  have adR : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have growthBound : nextWidth q R≤R+1 := by
    unfold nextWidth
    split <;> omega
  have roomR : 4≤R := by omega
  have h0 : columnSum d n 0=8 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=4*v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head4 : wordPrefix (columnSum d n) 4=[8,8,4*v,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image4 := (image_four q R n d (by omega) mapR).trans head4
  refine ⟨vbit,can,head,room,clock,r,R,canR,adR,roomR,by omega,next,mapR,?_⟩
  by_cases zero : carry q R=0
  · have width : R=n := by simpa [nextWidth,zero] using next
    have image3 := (image_three q R n d (by omega) mapR).trans head
    obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
      nongrowing_eight_eight_ports q R v adR (by omega) vbit zero image3
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      fourth_ports q R 0 adR roomR low3
    have reverse : SevenColumn.carry (q 3) c=0 := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3)%10+(q 3+c)%10 := by
      have h:=folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
      rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
      simpa only [Nat.add_zero] using h
    have cut1:=nongrowing_next_cut q R 0 0 0 zero low1 far1
    have cut2:=nongrowing_next_cut q R 1 0 0 zero low2 far2
    have cut3:=nongrowing_next_cut q R 2 0 0 zero low3 far3
    have cut4:=nongrowing_next_cut q R 3 l c zero low4 far4
    have trace:=nongrowing_prefix q R 4 [8,8,4*v,columnSum d n 3]
      adR roomR zero image4
    exact Or.inl ⟨zero,width,source,l,c,lbit,cbit,low1,far1,low2,far2,
      low3,far3,low4,far4,forward,reverse,emission,cut1,cut2,cut3,cut4,trace⟩
  · have one : carry q R=1 := by
      have h:=carry_bounded q R adR.2.2.1 R (Nat.le_refl R)
      omega
    have width : R+1=n := by simpa [nextWidth,one] using next
    obtain ⟨a,b,f,abit,bbit,fbit,source,low1,far1,low2,far2,low3,far3,
      back1,back2,order0,order1,tail⟩ :=
      growing_eight_eight_ports q R v (columnSum d n 3) adR roomR vbit one image4
    have q0 : q 0=17 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : q 1=9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : q 2=4*v+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have fixed0 : v=0 → a=1 ∧ b=1 ∧ f=1 := by
      intro v0
      have a1 : a=1 := by
        by_cases high : a=1
        · exact high
        · have a0 : a=0 := by omega
          have b0 : b=0 := by have h:=order0 v0; omega
          have bad : wordPrefix q 3=[17,0,0] := by
            simpa only [v0,a0,b0,Nat.mul_zero,Nat.add_zero] using source
          exact False.elim
            (actual_seventeen_zero_zero_impossible (t-1) R r roomR canR bad)
      have aLeB := nine_reverse_order a b abit bbit back1
      have b1 : b=1 := by omega
      have back : SevenColumn.carry (9*b) f=b := by
        simpa only [v0,Nat.mul_zero,Nat.zero_add] using back2
      have bLeF := nine_reverse_order b f bbit fbit back
      exact ⟨a1,b1,by omega⟩
    obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
      fourth_ports q R b adR roomR low3
    have reverse : SevenColumn.carry (q 3) c=f := reverseRaw.trans far3
    have emission : columnSum d n 3=(q 3+b)%10+(4*v+9*b+f)%10 := by
      have h:=growing_emission q R 3 adR (by omega) (by omega) one
      change nextColumns q R 3=(q 3+carry q 3)%10+
        (q 2+carry q (R-3))%10 at h
      rw [mapR 3 (by omega),low3,q2,far3] at h
      exact h
    have cut1:=growing_next_cut q R 0 1 a (7+a) adR (by omega)
      one low1 far1 (by rw [q0]; omega)
    have cut2:=growing_next_cut q R 1 a b ((9*a+b)%10) adR (by omega)
      one low2 far2 (by rw [q1])
    have cut3:=growing_next_cut q R 2 b f ((4*v+9*b+f)%10) adR (by omega)
      one low3 far3 (by rw [q2])
    have cut4:=growing_next_cut q R 3 l c ((q 3+c)%10) adR (by omega)
      one low4 far4 rfl
    have wide1 : v=1 → 5≤R := by
      intro v1
      by_cases wide : 5≤R
      · exact wide
      · have R4 : R=4 := by omega
        have reflected:=adR.2.2.2.1 1 (by omega)
        rw [show R-1-1=2 by omega,q1,q2,v1] at reflected
        omega
    have fourCorner : R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ q 3=17 := by
      intro R4
      have v0 : v=0 := by
        by_cases low : v=0
        · exact low
        · have v1 : v=1 := by omega
          have h:=wide1 v1
          omega
      obtain ⟨a1,b1,f1⟩:=fixed0 v0
      have reflected:=adR.2.2.2.1 0 (by omega)
      rw [show R-1-0=3 by omega,q0] at reflected
      exact ⟨v0,a1,b1,f1,reflected.symm⟩
    have fiveCorner : R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ q 3=0 := by
      intro R5
      have center:=adR.2.2.2.2 2 (by omega) (by omega)
      rw [q2] at center
      have b0 : b=0 := by
        rcases (show v=0 ∨ v=1 by omega) with rfl | rfl <;>
          rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> omega
      have v1 : v=1 := by
        by_cases high : v=1
        · exact high
        · have v0 : v=0 := by omega
          have h:=(fixed0 v0).2.1
          omega
      have a0 : a=0 := by have h:=order1 v1; omega
      have f0 : f=0 := by
        have h:=far3
        rw [show R-3=2 by omega,low2,a0] at h
        exact h.symm
      have reflected:=adR.2.2.2.1 1 (by omega)
      rw [show R-1-1=3 by omega,q1,a0] at reflected
      have fourth : q 3=0 := by simpa using reflected.symm
      exact ⟨v1,a0,b0,f0,fourth⟩
    exact Or.inr ⟨one,width,a,b,f,l,c,abit,bbit,fbit,lbit,cbit,source,
      low1,far1,low2,far2,low3,far3,low4,far4,back1,back2,fixed0,order1,
      forward,reverse,emission,cut1,cut2,cut3,cut4,tail,wide1,fourCorner,fiveCorner⟩

def SixteenSixteenEarlierAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  v<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[16,16,9*v] ∧ 5≤n ∧ 4≤t ∧
  (v=1 → 6≤n) ∧ ∃ (r : Nat → Nat) (R l c : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 3=[8,8,4*v] ∧ l<2 ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=v ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 0 ∧
    SevenColumn.carry (columnSum r R 3) c=v ∧
    columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,v,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
    NoOverflow [16,16,9*v,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    EightEightEarlierAt (t-1) R v r

/-- The two retained third-bit arms share one actual nongrowing row.
The complete incoming return is attached to that SAME row, without reselection. -/
theorem previous_sixteen_sixteen_zero_or_nine
    (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[16,16,9*v]) :
    SixteenSixteenEarlierAt t n v d := by
  have clock:=actual_width_five_three t n d room can
  obtain ⟨r,R,canR,next,mapR⟩ :=
    ZeroGapASecondActual.previous_columns t n d (by omega) can
  let q:=columnSum r R
  have adR : Admissible R q:=canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have h0 : columnSum d n 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=16 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=9*v :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have zero:=forward_head_gt_ten_nongrowing q R adR
    (by rw [mapR 0 (by omega),h0] <;> decide)
  have width : R=n := by simpa [nextWidth,zero] using next
  have image3:=(image_three q R n d (by omega) mapR).trans head
  obtain ⟨source,low1,far1,low2,far2,low3,far3⟩ :=
    nongrowing_sixteen_sixteen_ports q R v adR (by omega) vbit zero image3
  have older:=previous_eight_eight_zero_or_four
    (t-1) R v r vbit (by omega) canR source
  have priorClock : 3≤t-1:=older.2.2.2.2.1
  have wide1 : v=1 → 6≤n := by
    intro v1
    by_cases wide : 6≤n
    · exact wide
    · have n5 : n=5 := by omega
      have ad:=canonical_admissible _ _ _ can
      have center:=ad.2.2.2.2 2 (by omega) (by omega)
      rw [h2,v1] at center
      omega
  obtain ⟨l,c,lbit,cbit,low4,far4,forward,reverseRaw⟩ :=
    fourth_ports q R 0 adR (by omega) low3
  have reverse : SevenColumn.carry (q 3) c=v:=reverseRaw.trans far3
  have emission : columnSum d n 3=(q 3)%10+(q 3+c)%10 := by
    have h:=folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero
    rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h
    simpa only [Nat.add_zero] using h
  have cut1:=nongrowing_next_cut q R 0 0 0 zero low1 far1
  have cut2:=nongrowing_next_cut q R 1 0 0 zero low2 far2
  have cut3:=nongrowing_next_cut q R 2 0 v zero low3 far3
  have cut4:=nongrowing_next_cut q R 3 l c zero low4 far4
  have head4 : wordPrefix (columnSum d n) 4=[16,16,9*v,columnSum d n 3] := by
    rw [prefix_four,h0,h1,h2]
  have image4:=(image_four q R n d (by omega) mapR).trans head4
  have trace:=nongrowing_prefix q R 4 [16,16,9*v,columnSum d n 3]
    adR (by omega) zero image4
  exact ⟨vbit,can,head,room,by omega,wide1,r,R,l,c,canR,adR,by omega,
    priorClock,width,next,mapR,zero,source,lbit,cbit,low1,far1,low2,far2,
    low3,far3,low4,far4,forward,reverse,emission,cut1,cut2,cut3,cut4,trace,older⟩

end Direct196Overflow.BSixteenSixteenReturn

#print axioms Direct196Overflow.BSixteenSixteenReturn.actual_seventeen_zero_zero_impossible
#print axioms Direct196Overflow.BSixteenSixteenReturn.previous_eight_eight_zero_or_four
#print axioms Direct196Overflow.BSixteenSixteenReturn.previous_sixteen_sixteen_zero_or_nine
#print axioms Direct196Overflow.BSixteenSixteenReturn.EightEightEarlierAt
#print axioms Direct196Overflow.BSixteenSixteenReturn.SixteenSixteenEarlierAt
