import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196BandP1TerminalHistories

/-! SOURCE_ONLY_UNCOMPILED. Actual1060 fourth3/12 has three SAME NG rows.
The existing CP162 actual211 mode theorem and actual1514-large exclusion
are consumed directly. The fourth12 arm is excluded; the fourth3 arm
retains the actual15915 row, every own-width map, physical carry and cut.
No orbit computation, accepted-proof replay, native action or restoration.
-/
namespace Direct196Overflow.BTenSixZeroFourthReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_four image_four overflow_uncons growing_four_frame growing_prefix_frame
   actual_width_five_three)
open Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted1060Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted1060Terminal[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let space := `Actual196BandP1TerminalHistories
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem parameter_values (c : Nat) (bit : c<2) :
    (3+9*c)/2=1+5*c ∧ (3+9*c)%2=1-c ∧
    (1+5*c-1)/2=2*c ∧ (1+5*c-1)%2=c ∧
    (10+2*c)/2=5+c ∧ (10+2*c)%2=0 ∧
    (10+2*c-1)/2=4+c ∧ (10+2*c-1)%2=1 := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> decide

private theorem ten_six_zero_growing_impossible
    (v : Nat) (s : List Nat) (h : OverflowTail [6,0,v] s 9 0 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have z1 : z=1 := by
    change (9+z)/10=1 at hy1
    omega
  rw [z1] at hv1 hy2
  change 6=(a+0)%10+0 at hv1
  simp only [Nat.add_zero] at hv1
  change (a+w)/10=1 at hy2
  have a16 : a=16 := by omega
  rw [a16] at hv2
  change 0=(b+1)%10+(16+w)%10 at hv2
  have delay : (16+w)%10=6+w := by omega
  rw [delay] at hv2
  omega

private theorem mode_ten_six_zero
    (v : Nat) (q : Nat → Nat) (R : Nat) (ad : Admissible R q)
    (room : 4≤R) (head : wordPrefix (nextColumns q R) 4=[10,6,0,v]) :
    carry q R=0 := by
  by_cases zero : carry q R=0
  · exact zero
  have one : carry q R=1 := by
    have bit := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
    omega
  obtain ⟨_first,tail⟩ := growing_prefix_frame 10 [6,0,v] q R ad
    (by change 4≤R; exact room) one head
  change OverflowTail [6,0,v] (segment q 1 3) 9 0 1 at tail
  exact False.elim (ten_six_zero_growing_impossible v _ tail)

private theorem mode_five_three_zero
    (v : Nat) (q : Nat → Nat) (R : Nat) (ad : Admissible R q)
    (room : 4≤R) (head : wordPrefix (nextColumns q R) 4=[5,3,0,v]) :
    carry q R=0 := by
  by_cases zero : carry q R=0
  · exact zero
  have one : carry q R=1 := by
    have bit := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
    omega
  obtain ⟨_first,tail⟩ := growing_four_frame 5 3 0 v
    (by decide) (by decide) q R ad room one head
  obtain ⟨a,z,_s,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons tail
  have lower := (growing_output_bounds 5 1 3 a z (by decide) hz hy hv).1
  omega

private theorem one_five_nine_sixteen_growing_impossible
    (s : List Nat) (h : OverflowTail [5,9,16] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,f,_s3,_hs3,_hd,hf,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨aform,alow⟩ := growing_source_balance 1 4 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [alow,aform] at hv2
  rw [aform] at hy2
  obtain ⟨bform,blow⟩ := growing_source_balance 4 5 z b w f
    (by decide) (by decide) hz hb hw hf hy2 hv2 hy3
  rw [blow,bform] at hv3
  rw [bform] at hy3
  have upper := (growing_output_bounds 5 w 16 d f hw hf hy3 hv3).2
  omega

private theorem actual_one_five_nine_sixteen_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,5,9,16]) : False :=
  accepted1060Terminal[actual_one_five_dead_four] t n 9 16 d room can head
    one_five_nine_sixteen_growing_impossible

private theorem nongrowing_ten_six_zero_ports
    (c : Nat) (bit : c<2) (q : Nat → Nat) (R : Nat)
    (ad : Admissible R q) (room : 4≤R) (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[10,6,0,3+9*c]) :
    wordPrefix q 4=[5,3,0,1+5*c] ∧
    carry q 1=0 ∧ carry q (R-1)=0 ∧
    carry q 2=0 ∧ carry q (R-2)=0 ∧
    carry q 3=0 ∧ carry q (R-3)=0 ∧
    carry q 4=0 ∧ carry q (R-4)=1-c := by
  have y0 : nextColumns q R 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=3+9*c := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted1060Ten[ng_cell] q R 0 0 0 10 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0,far1,low1⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=5 at q0
  change carry q (R-1)=0 at far1
  change carry q 1=0 at low1
  have cell1 := accepted1060Ten[ng_cell] q R 1 0 0 6 ad (by omega) zero low1 far1 y1
  obtain ⟨q1,far2,low2⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=3 at q1
  change carry q (R-2)=0 at far2
  change carry q 2=0 at low2
  have cell2 := accepted1060Ten[ng_cell] q R 2 0 0 0 ad (by omega) zero low2 far2 y2
  obtain ⟨q2,low3,far3⟩ := accepted1060Ten[ng_zero_zero_zero] _ _ _ cell2
  have cell3 := accepted1060Ten[ng_cell] q R 3 0 0 (3+9*c) ad (by omega) zero low3 far3 y3
  obtain ⟨q3,far4,low4⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell3
    (by omega) (by omega) (by omega) (by decide)
  obtain ⟨half,parity,_rest⟩ := parameter_values c bit
  have last : q 3=1+5*c := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,half] using q3
  have lastFar : carry q (R-4)=1-c := by
    simpa only [Nat.sub_zero,parity] using far4
  have source : wordPrefix q 4=[5,3,0,1+5*c] := by
    rw [prefix_four,q0,q1,q2,last]
  exact ⟨source,low1,far1,low2,far2,low3,far3,low4,lastFar⟩

private theorem nongrowing_five_three_zero_ports
    (c : Nat) (bit : c<2) (q : Nat → Nat) (R : Nat)
    (ad : Admissible R q) (room : 4≤R) (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[5,3,0,1+5*c]) :
    wordPrefix q 4=[2,11,9,10+2*c] ∧
    carry q 1=0 ∧ carry q (R-1)=1 ∧
    carry q 2=1 ∧ carry q (R-2)=1 ∧
    carry q 3=1 ∧ carry q (R-3)=1 ∧
    carry q 4=1 ∧ carry q (R-4)=c := by
  have y0 : nextColumns q R 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=1+5*c := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted1060Ten[ng_cell] q R 0 0 0 5 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0,far1,low1⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at q0
  change carry q (R-1)=1 at far1
  change carry q 1=0 at low1
  have cell1 := accepted1060Ten[ng_cell] q R 1 0 1 3 ad (by omega) zero low1 far1 y1
  obtain ⟨q1,far2,low2⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=11 at q1
  change carry q (R-2)=1 at far2
  change carry q 2=1 at low2
  have cell2 := accepted1060Ten[ng_cell] q R 2 1 1 0 ad (by omega) zero low2 far2 y2
  obtain ⟨q2,low3,far3⟩ := accepted1060Ten[ng_one_one_zero] _ _ _ cell2
  have cell3 := accepted1060Ten[ng_cell] q R 3 1 1 (1+5*c) ad (by omega) zero low3 far3 y3
  obtain ⟨q3,far4,low4⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell3
    (by omega) (by omega) (by omega) (by decide)
  obtain ⟨_a,_b,half,parity,_rest⟩ := parameter_values c bit
  have last : q 3=10+2*c := by simpa only [Nat.mul_one,half] using q3
  have lastFar : carry q (R-4)=c := by simpa only [parity] using far4
  have source : wordPrefix q 4=[2,11,9,10+2*c] := by
    rw [prefix_four,q0,q1,q2,last]
  exact ⟨source,low1,far1,low2,far2,low3,far3,low4,lastFar⟩

private theorem nongrowing_two_eleven_nine_ports
    (c : Nat) (bit : c<2) (q : Nat → Nat) (R : Nat)
    (ad : Admissible R q) (room : 4≤R) (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[2,11,9,10+2*c]) :
    carry q 1=0 ∧ carry q (R-1)=0 ∧
    carry q 2=0 ∧ carry q (R-2)=1 ∧
    carry q (R-3)=1 ∧ carry q 4=1 ∧
    ((wordPrefix q 4=[1,5,9,15+c] ∧ carry q 3=0 ∧ carry q (R-4)=0) ∨
     (wordPrefix q 4=[1,5,14,14+c] ∧ carry q 3=1 ∧ carry q (R-4)=1)) := by
  have y0 : nextColumns q R 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=11 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=10+2*c := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted1060Ten[ng_cell] q R 0 0 0 2 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0,far1,low1⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at q0
  change carry q (R-1)=0 at far1
  change carry q 1=0 at low1
  have cell1 := accepted1060Ten[ng_cell] q R 1 0 0 11 ad (by omega) zero low1 far1 y1
  obtain ⟨q1,far2,low2⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=5 at q1
  change carry q (R-2)=1 at far2
  change carry q 2=0 at low2
  have cell2 := accepted1060Ten[ng_cell] q R 2 0 1 9 ad (by omega) zero low2 far2 y2
  obtain ⟨far3,cases⟩ := accepted1060Ten[ng_zero_one_nine] _ _ _ cell2
  rcases cases with ⟨q2,low3⟩ | ⟨q2,low3⟩
  · have cell3 := accepted1060Ten[ng_cell] q R 3 0 1 (10+2*c) ad (by omega) zero low3 far3 y3
    obtain ⟨q3,far4,low4⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell3
      (by omega) (by omega) (by omega) (by decide)
    obtain ⟨_a,_b,_c,_d,half,parity,_rest⟩ := parameter_values c bit
    have last : q 3=15+c := by
      simp only [Nat.mul_one,Nat.sub_zero,half] at q3
      omega
    have lastFar : carry q (R-4)=0 := by
      simpa only [Nat.sub_zero,parity] using far4
    have source : wordPrefix q 4=[1,5,9,15+c] := by
      rw [prefix_four,q0,q1,q2,last]
    exact ⟨low1,far1,low2,far2,far3,low4,Or.inl ⟨source,low3,lastFar⟩⟩
  · have cell3 := accepted1060Ten[ng_cell] q R 3 1 1 (10+2*c) ad (by omega) zero low3 far3 y3
    obtain ⟨q3,far4,low4⟩ := accepted1060Ten[ng_old_inverse] _ _ _ _ _ _ cell3
      (by omega) (by omega) (by omega) (by decide)
    obtain ⟨_a,_b,_c,_d,_e,_f,half,parity⟩ := parameter_values c bit
    have last : q 3=14+c := by
      simp only [Nat.mul_one,half] at q3
      omega
    have lastFar : carry q (R-4)=1 := by simpa only [parity] using far4
    have source : wordPrefix q 4=[1,5,14,14+c] := by
      rw [prefix_four,q0,q1,q2,last]
    exact ⟨low1,far1,low2,far2,far3,low4,Or.inr ⟨source,low3,lastFar⟩⟩

private theorem room_ten_six_zero
    (t n c : Nat) (_bit : c<2) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,6,0,3+9*c]) : 7≤n := by
  have room3 := accepted1060Ten[actual_width_at_least_three] t n d can
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have d0 : columnSum d n 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=3+9*c := congrArg (fun xs : List Nat => xs.getD 3 0) head
  by_cases wide : 7≤n
  · exact wide
  · rcases (show n=3 ∨ n=4 ∨ n=5 ∨ n=6 by omega) with n3 | n4 | n5 | n6
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=2 by omega,d0,d2] at mirror
      omega
    · have mirror := ad.2.2.2.1 1 (by omega)
      rw [show n-1-1=2 by omega,d1,d2] at mirror
      omega
    · have mirror := ad.2.2.2.1 1 (by omega)
      rw [show n-1-1=3 by omega,d1,d3] at mirror
      omega
    · have mirror := ad.2.2.2.1 2 (by omega)
      rw [show n-1-2=3 by omega,d2,d3] at mirror
      omega

private theorem three_prior_clock (t : Nat) (prior : 3≤t-3) : 6≤t := by omega

/-- Three nongrowing predecessors of the retained fourth-three arm. Every
row is the predecessor selected by the corresponding complete map. -/
def TenSixZeroThreeEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[10,6,0,3] ∧
  9≤n ∧ 6≤t ∧ ∃ (r : Nat → Nat) (R : Nat) (s : Nat → Nat) (S : Nat)
    (u : Nat → Nat) (U : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 9≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 4=[5,3,0,1] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩ ∧
    NoOverflow [10,6,0,3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    Canonical (orbit 196 (t-2)) s S ∧ Admissible S (columnSum s S) ∧
    S=R ∧ 9≤S ∧ 3≤t-2 ∧ nextWidth (columnSum s S) S=R ∧
    (∀ i,i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
    carry (columnSum s S) S=0 ∧ wordPrefix (columnSum s S) 4=[2,11,9,10] ∧
    carry (columnSum s S) 1=0 ∧ carry (columnSum s S) (S-1)=1 ∧
    carry (columnSum s S) 2=1 ∧ carry (columnSum s S) (S-2)=1 ∧
    carry (columnSum s S) 3=1 ∧ carry (columnSum s S) (S-3)=1 ∧
    carry (columnSum s S) 4=1 ∧ carry (columnSum s S) (S-4)=0 ∧
    actualState S (columnSum s S) 1=⟨0,0,1,-1,true⟩ ∧
    actualState S (columnSum s S) 2=⟨0,1,1,-1,true⟩ ∧
    actualState S (columnSum s S) 3=⟨0,1,1,-1,true⟩ ∧
    actualState S (columnSum s S) 4=⟨0,1,0,-1,true⟩ ∧
    NoOverflow [5,3,0,1] (wordPrefix (columnSum s S) 4) 0 0 ∧
    Canonical (orbit 196 (t-3)) u U ∧ Admissible U (columnSum u U) ∧
    U=S ∧ 9≤U ∧ 3≤t-3 ∧ nextWidth (columnSum u U) U=S ∧
    (∀ i,i<S → nextColumns (columnSum u U) U i=columnSum s S i) ∧
    carry (columnSum u U) U=0 ∧ wordPrefix (columnSum u U) 4=[1,5,9,15] ∧
    carry (columnSum u U) 1=0 ∧ carry (columnSum u U) (U-1)=0 ∧
    carry (columnSum u U) 2=0 ∧ carry (columnSum u U) (U-2)=1 ∧
    carry (columnSum u U) 3=0 ∧ carry (columnSum u U) (U-3)=1 ∧
    carry (columnSum u U) 4=1 ∧ carry (columnSum u U) (U-4)=0 ∧
    actualState U (columnSum u U) 1=⟨0,0,0,-1,true⟩ ∧
    actualState U (columnSum u U) 2=⟨0,0,1,-1,true⟩ ∧
    actualState U (columnSum u U) 3=⟨0,0,1,-1,true⟩ ∧
    actualState U (columnSum u U) 4=⟨0,1,0,-1,true⟩ ∧
    NoOverflow [2,11,9,10] (wordPrefix (columnSum u U) 4) 0 0

theorem previous_ten_six_zero_three_or_twelve
    (t n c : Nat) (d : Nat → Nat) (bit : c<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,6,0,3+9*c]) :
    c=0 ∧ TenSixZeroThreeEarlierAt t n d := by
  have room := room_ten_six_zero t n c bit d can head
  obtain ⟨r,R,canR,widthR,nextR,mapsR,zeroR,rawR⟩ :=
    actual_nongrowing_four_relation t n 10 6 0 (3+9*c) d (by omega) can head
      (mode_ten_six_zero (3+9*c))
  let qR := columnSum r R
  have adR : Admissible R qR := canonical_admissible _ _ _ canR
  have imageR := (image_four qR R n d (by omega) mapsR).trans head
  obtain ⟨sourceR,rlo1,rhi1,rlo2,rhi2,rlo3,rhi3,rlo4,rhi4⟩ :=
    nongrowing_ten_six_zero_ports c bit qR R adR (by omega) zeroR imageR
  obtain ⟨s,S,canSraw,widthS,nextS,mapsS,zeroS,rawS⟩ :=
    actual_nongrowing_four_relation (t-1) R 5 3 0 (1+5*c) r
      (by omega) canR sourceR (mode_five_three_zero (1+5*c))
  have canS : Canonical (orbit 196 (t-2)) s S := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using canSraw
  let qS := columnSum s S
  have adS : Admissible S qS := canonical_admissible _ _ _ canS
  have imageS := (image_four qS S R r (by omega) mapsS).trans sourceR
  obtain ⟨sourceS,slo1,shi1,slo2,shi2,slo3,shi3,slo4,shi4⟩ :=
    nongrowing_five_three_zero_ports c bit qS S adS (by omega) zeroS imageS
  obtain ⟨u,U,canUraw,widthU,nextU,mapsU,zeroU,rawU⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      (t-2) S 9 (10+2*c) s (by omega) canS sourceS
  have canU : Canonical (orbit 196 (t-3)) u U := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using canUraw
  let qU := columnSum u U
  have adU : Admissible U qU := canonical_admissible _ _ _ canU
  have imageU := (image_four qU U S s (by omega) mapsU).trans sourceS
  obtain ⟨ulo1,uhi1,ulo2,uhi2,uhi3,ulo4,cases⟩ :=
    nongrowing_two_eleven_nine_ports c bit qU U adU (by omega) zeroU imageU
  have retained : wordPrefix qU 4=[1,5,9,15+c] ∧ carry qU 3=0 ∧ carry qU (U-4)=0 := by
    rcases cases with live | ⟨dead,_deadLow,_deadFar⟩
    · exact live
    · exact False.elim
        (Actual196BandP1TerminalHistories.actual_one_five_fourteen_large_impossible
          (t-3) U (14+c) u (by omega) (by omega) canU dead)
  obtain ⟨sourceU,ulo3,uhi4⟩ := retained
  have c0 : c=0 := by
    by_cases selected : c=0
    · exact selected
    · have c1 : c=1 := by omega
      subst c
      exact False.elim
        (actual_one_five_nine_sixteen_impossible (t-3) U u (by omega) canU sourceU)
  subst c
  have wide : 9≤n := by
    by_cases enough : 9≤n
    · exact enough
    · rcases (show n=7 ∨ n=8 by omega) with n7 | n8
      · have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
        have d3 : columnSum d n 3=3 := congrArg (fun xs : List Nat => xs.getD 3 0) head
        have center := ad.2.2.2.2 3 (by omega) (by omega)
        rw [d3] at center
        omega
      · have opposite : carry qR (R-4)=1 := by simpa using rhi4
        rw [show R-4=4 by omega,rlo4] at opposite
        omega
  have clockR := actual_width_five_three (t-1) R r (by omega) canR
  have clockS := actual_width_five_three (t-2) S s (by omega) canS
  have clockU := actual_width_five_three (t-3) U u (by omega) canU
  have rcut1 := accepted1060Ten[nongrowing_next_cut] qR R 0 0 0 zeroR rlo1 rhi1
  have rcut2 := accepted1060Ten[nongrowing_next_cut] qR R 1 0 0 zeroR rlo2 rhi2
  have rcut3 := accepted1060Ten[nongrowing_next_cut] qR R 2 0 0 zeroR rlo3 rhi3
  have rcut4 := accepted1060Ten[nongrowing_next_cut] qR R 3 0 1 zeroR rlo4 rhi4
  have scut1 := accepted1060Ten[nongrowing_next_cut] qS S 0 0 1 zeroS slo1 shi1
  have scut2 := accepted1060Ten[nongrowing_next_cut] qS S 1 1 1 zeroS slo2 shi2
  have scut3 := accepted1060Ten[nongrowing_next_cut] qS S 2 1 1 zeroS slo3 shi3
  have scut4 := accepted1060Ten[nongrowing_next_cut] qS S 3 1 0 zeroS slo4 shi4
  have ucut1 := accepted1060Ten[nongrowing_next_cut] qU U 0 0 0 zeroU ulo1 uhi1
  have ucut2 := accepted1060Ten[nongrowing_next_cut] qU U 1 0 1 zeroU ulo2 uhi2
  have ucut3 := accepted1060Ten[nongrowing_next_cut] qU U 2 0 1 zeroU ulo3 uhi3
  have ucut4 := accepted1060Ten[nongrowing_next_cut] qU U 3 1 0 zeroU ulo4 uhi4
  refine ⟨rfl,can,head,wide,three_prior_clock t clockU,r,R,s,S,u,U,
    canR,adR,widthR,by omega,clockR,nextR,mapsR,zeroR,sourceR,
    rlo1,rhi1,rlo2,rhi2,rlo3,rhi3,rlo4,rhi4,rcut1,rcut2,rcut3,rcut4,rawR,
    canS,adS,widthS,by omega,clockS,nextS,mapsS,zeroS,sourceS,
    slo1,shi1,slo2,shi2,slo3,shi3,slo4,shi4,scut1,scut2,scut3,scut4,rawS,
    canU,adU,widthU,by omega,clockU,nextU,mapsU,zeroU,sourceU,
    ulo1,uhi1,ulo2,uhi2,ulo3,uhi3,ulo4,uhi4,ucut1,ucut2,ucut3,ucut4,rawU⟩

theorem actual_ten_six_zero_twelve_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,6,0,12]) : False := by
  have impossible := (previous_ten_six_zero_three_or_twelve t n 1 d
    (by decide) can head).1
  omega

theorem previous_ten_six_zero_three
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,6,0,3]) :
    TenSixZeroThreeEarlierAt t n d :=
  (previous_ten_six_zero_three_or_twelve t n 0 d (by decide) can head).2

end Direct196Overflow.BTenSixZeroFourthReturn

#print axioms Direct196Overflow.BTenSixZeroFourthReturn.previous_ten_six_zero_three_or_twelve
#print axioms Direct196Overflow.BTenSixZeroFourthReturn.actual_ten_six_zero_twelve_impossible
#print axioms Direct196Overflow.BTenSixZeroFourthReturn.previous_ten_six_zero_three
#print axioms Direct196Overflow.BTenSixZeroFourthReturn.TenSixZeroThreeEarlierAt
