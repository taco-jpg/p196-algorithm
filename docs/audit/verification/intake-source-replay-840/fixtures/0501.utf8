import P196.Actual196C2BOneFifthCoupling
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
Earlier actual ancestry of the retained original C2 b-one growing mode.
The fourth16/18/8 chain is separate from accepted b3e6's fourth7/13/6
obstruction. Every predecessor below keeps its genuine canonical witness,
width and full column map. The fifth equations force the only competing
growing mode at [2,8,14,8] into the exact lower0/reverse1/reverse1
whole-word obstruction. The nongrowing predecessor is retained.
Four private frame utilities are exact zero-credit b3e6 copies.
This source has not entered native verification.
-/
namespace Actual196C2BOneGrowingEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling
open P196.Direct196Nongrowth.GrowingZeroLowNineTail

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

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem nine_fourteen_first_scalar (A p r : Nat)
    (_hA : A<19) (hp : p<2) (hr : r<2)
    (hc : SevenColumn.carry A r=p)
    (he : 14=lowDigit A 1+lowDigit 18 p) :
    A=5+9*p ∧ SevenColumn.carry A 1=p := by
  have hp01 : p=0 ∨ p=1 := by omega
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hp01 with rfl | rfl <;> rcases hr01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢ <;> omega

private theorem nine_fourteen_eighteen_growing_impossible
    (s : List Nat) (h : OverflowTail [14,18,16] s 18 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hc0,he1,tail1⟩ := overflow_uncons h
  obtain ⟨B,r,_s2,_hs1,_hB,hr,hc1,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAc⟩ := nine_fourteen_first_scalar A p r hA hp hr hc1 he1
  rw [hAc,hAeq] at he2
  have hlow : lowDigit B p≤9 := by
    have hb := Nat.mod_lt (B+p) (by decide : 0<10)
    exact Nat.le_of_lt_succ hb
  have hdelay : lowDigit (5+9*p) r≤6 := by
    have hp01 : p=0 ∨ p=1 := by omega
    have hr01 : r=0 ∨ r=1 := by omega
    rcases hp01 with rfl | rfl <;> rcases hr01 with rfl | rfl <;>
      decide +kernel
  have he2normalized : (18 : Nat)=lowDigit B p+lowDigit (5+9*p) r := he2
  omega

private theorem four_seventeen_growing_impossible
    (s : List Nat) (h : OverflowTail [17,8,18] s 13 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,_hA,hp,_hc0,he1,_tail1⟩ := overflow_uncons h
  have hlow : lowDigit A 1≤9 := by
    have hb := Nat.mod_lt (A+1) (by decide : 0<10)
    exact Nat.le_of_lt_succ hb
  simp only [SevenColumn.lowDigit] at he1 hlow
  omega

private theorem nine_fourteen_eighteen_sixteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [9,14,18,16] s 0 0) :
    s=[4,17,8,18] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 9 14 18 16 s h
  have hstep0 : A=4 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hstep0 with ⟨rfl,rfl⟩
  have hstep1 : B=17 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hstep1 with ⟨rfl,rfl⟩
  have hstep2 : C=8 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases hstep2 with ⟨rfl,rfl⟩
  have hstep3 : D=18 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases hstep3 with ⟨rfl,rfl⟩
  exact hs

private theorem four_seventeen_eight_eighteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,17,8,18] s 0 0) :
    s=[2,8,14,8] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 4 17 8 18 s h
  have hstep0 : A=2 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hstep0 with ⟨rfl,rfl⟩
  have hstep1 : B=8 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hstep1 with ⟨rfl,rfl⟩
  have hstep2 : C=14 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases hstep2 with ⟨rfl,rfl⟩
  have hstep3 : D=8 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases hstep3 with ⟨rfl,rfl⟩
  exact hs

private theorem two_eight_fourteen_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,8,14,8] s 0 0) :
    s=[1,4,7,4] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 8 14 8 s h
  have hstep0 : A=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hstep0 with ⟨rfl,rfl⟩
  have hstep1 : B=4 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hstep1 with ⟨rfl,rfl⟩
  have hstep2 : C=7 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases hstep2 with ⟨rfl,rfl⟩
  have hstep3 : D=4 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases hstep3 with ⟨rfl,rfl⟩
  exact hs


private theorem first_fifth_scalar (j u A r : Nat)
    (hj : j<2) (hu : u<2) (_hA : A<19) (hr : r<2)
    (hc : SevenColumn.carry A r=0)
    (he : 4+j+9*u=lowDigit A 1+lowDigit A r) :
    A=1+j+5*u-j*u ∧ SevenColumn.carry A 1=0 ∧
      r+j+u=1+2*j*u := by
  have hj01 : j=0 ∨ j=1 := by omega
  have hu01 : u=0 ∨ u=1 := by omega
  rcases hj01 with rfl | rfl <;> rcases hu01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢ <;> omega

private theorem second_fifth_scalar (j u A r : Nat)
    (hj : j<2) (hu : u<2) (_hA : A<19) (hr : r<2)
    (hc : SevenColumn.carry A r=1)
    (he : 1+j+5*u-j*u=lowDigit A 0+lowDigit A r) :
    A=10+j+3*u-j*u ∧ SevenColumn.carry A 0=1 ∧
      r+j+u=1+j*u := by
  have hj01 : j=0 ∨ j=1 := by omega
  have hu01 : u=0 ∨ u=1 := by omega
  rcases hj01 with rfl | rfl <;> rcases hu01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢ <;> omega

private theorem third_fifth_scalar (j u A r : Nat)
    (hj : j<2) (hu : u<2) (_hA : A<19) (hr : r<2)
    (hc : SevenColumn.carry A r=0)
    (he : 10+j+3*u-j*u=lowDigit A 0+lowDigit A r) :
    A=5+u ∧ SevenColumn.carry A 0=0 ∧ r+j*u=j+u := by
  have hj01 : j=0 ∨ j=1 := by omega
  have hu01 : u=0 ∨ u=1 := by omega
  rcases hj01 with rfl | rfl <;> rcases hu01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢ <;> omega

private theorem second_fifth_bounds (j u r B : Nat)
    (hj : j<2) (hu : u<2)
    (hB : B=10+j+3*u-j*u) (hr : r+j+u=1+j*u) :
    10≤B ∧ (B=10 → r=1) := by
  have hj01 : j=0 ∨ j=1 := by omega
  have hu01 : u=0 ∨ u=1 := by omega
  rcases hj01 with rfl | rfl <;> rcases hu01 with rfl | rfl <;> omega

private theorem two_eight_first_scalar (A p r : Nat)
    (_hA : A<19) (hp : p<2) (hr : r<2)
    (hc : SevenColumn.carry A r=p)
    (he : 8=lowDigit A 1+lowDigit 11 p) :
    A=6+9*p ∧ SevenColumn.carry A 1=p := by
  have hp01 : p=0 ∨ p=1 := by omega
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hp01 with rfl | rfl <;> rcases hr01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢ <;> omega

private theorem two_eight_fourteen_second_scalar (B p r s : Nat)
    (_hB : B<19) (hp : p<2) (hr : r<2) (hs : s<2)
    (hc : SevenColumn.carry B s=r)
    (he : 14=lowDigit B p+lowDigit (6+9*p) r) :
    B=8+9*r ∧ SevenColumn.carry B p=r := by
  have hp01 : p=0 ∨ p=1 := by omega
  have hr01 : r=0 ∨ r=1 := by omega
  have hs01 : s=0 ∨ s=1 := by omega
  rcases hp01 with rfl | rfl <;> rcases hr01 with rfl | rfl <;> rcases hs01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢ <;> omega

private theorem two_eight_fourteen_eight_third_scalar (C r s z : Nat)
    (hC : C<19) (hr : r<2) (hs : s<2) (hz : z<2)
    (hc : SevenColumn.carry C z=s)
    (he : 8=lowDigit C r+lowDigit (8+9*r) s) :
    C=9*s ∧ s≤r ∧ SevenColumn.carry C r=s := by
  have hr01 : r=0 ∨ r=1 := by omega
  have hs01 : s=0 ∨ s=1 := by omega
  have hz01 : z=0 ∨ z=1 := by omega
  rcases hr01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> rcases hz01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢ <;> omega



private theorem two_eight_fourteen_eight_growing_source
    (s : List Nat) (h : OverflowTail [8,14,8] s 11 1 1) :
    ∃ a b c, a<2 ∧ b<2 ∧ c<2 ∧ c≤b ∧
      s=[6+9*a,8+9*b,9*c] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,_hc0,he1,tail1⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hc1,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hc2,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨z,hz,hc3⟩ := tail3.outer_carry
  obtain ⟨hAeq,hAc⟩ := two_eight_first_scalar A a b hA ha hb hc1 he1
  rw [hAc,hAeq] at he2
  rw [hAc] at he3
  obtain ⟨hBeq,hBc⟩ :=
    two_eight_fourteen_second_scalar B a b c hB ha hb hc hc2 he2
  rw [hBc,hBeq] at he3
  obtain ⟨hCeq,hle,_hCc⟩ :=
    two_eight_fourteen_eight_third_scalar C b c z hC hb hc hz hc3 he3
  cases tail3
  refine ⟨a,b,c,ha,hb,hc,hle,?_⟩
  rw [hs0,hs1,hs2,hAeq,hBeq,hCeq]

private theorem growing_source_lower (a b c : Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hle : c≤b) :
    SevenColumn.carry (8+9*b)
      (SevenColumn.carry (6+9*a) (SevenColumn.carry 11 0))=b ∧
    SevenColumn.carry (9*c)
      (SevenColumn.carry (8+9*b)
        (SevenColumn.carry (6+9*a) (SevenColumn.carry 11 0)))=c := by
  have ha01 : a=0 ∨ a=1 := by omega
  have hb01 : b=0 ∨ b=1 := by omega
  have hc01 : c=0 ∨ c=1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    rcases hc01 with rfl | rfl
  all_goals
    first | omega | decide +kernel

private theorem growing_source_reverse_three (b c r : Nat)
    (hb : b<2) (hc : c<2) (hr : r<2) (_hle : c≤b)
    (he : 8=lowDigit (9*c) b+lowDigit (8+9*b) r) : r=c := by
  have hb01 : b=0 ∨ b=1 := by omega
  have hc01 : c=0 ∨ c=1 := by omega
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hb01 with rfl | rfl <;> rcases hc01 with rfl | rfl <;>
    rcases hr01 with rfl | rfl
  all_goals
    simp only [SevenColumn.lowDigit] at he <;> omega

private theorem growing_large_fifth_scalar (c A r s B : Nat)
    (hc : c<2) (hA : A<19) (hr : r<2) (hs : s<2) (hB : 10≤B)
    (hprev : SevenColumn.carry (9*c) r=c)
    (hcurrent : SevenColumn.carry A s=r)
    (he : B=lowDigit A c+lowDigit (9*c) r) :
    c=0 ∧ B=10 ∧ A=9 ∧ SevenColumn.carry A c=0 ∧ s=1 := by
  have hmod0 : A%10<10 := Nat.mod_lt A (by decide : 0<10)
  have hmod1 : (A+1)%10<10 := Nat.mod_lt (A+1) (by decide : 0<10)
  have hc01 : c=0 ∨ c=1 := by omega
  have hr01 : r=0 ∨ r=1 := by omega
  have hs01 : s=0 ∨ s=1 := by omega
  rcases hc01 with rfl | rfl <;> rcases hr01 with rfl | rfl <;>
    rcases hs01 with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceMul,
      Nat.reduceAdd,Nat.add_zero,Nat.zero_add,Nat.reduceDiv,Nat.reduceMod]
      at hprev hcurrent he ⊢ <;>
      first
      | omega
      | have hBten : B=10 := by omega
        have hAnine : A=9 := by omega
        subst B
        subst A
        decide +kernel



private theorem two_eight_fourteen_eight_large_growing_impossible
    (q p : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hp : Admissible L p)
    (hL : 7≤L) (hwidth : K+1=L)
    (hcols : ∀ i, i<L → nextColumns q K i=p i)
    (hg : DecimalDigits.carry q K=1)
    (hprefix : wordPrefix p 4=[2,8,14,8])
    (hfifth : 10≤p 4)
    (hreverse : p 4=10 → DecimalDigits.carry p (L-5)=1) : False := by
  have hK : 6≤K := by omega
  have hip : wordPrefix (nextColumns q K) 4=[2,8,14,8] := by
    have h0 := hcols 0 (by omega)
    have h1 := hcols 1 (by omega)
    have h2 := hcols 2 (by omega)
    have h3 := hcols 3 (by omega)
    simpa only [prefix_four,h0,h1,h2,h3] using hprefix
  obtain ⟨hq0,htail⟩ := growing_four_frame 2 8 14 8
    (by decide) (by decide) q K hq (by omega) hg hip
  obtain ⟨a,b,c,ha,hb,hc,hle,hseg⟩ :=
    two_eight_fourteen_eight_growing_source (segment q 1 3) htail
  have hq1 := congrArg (fun s : List Nat => s.getD 0 0) hseg
  have hq2 := congrArg (fun s : List Nat => s.getD 1 0) hseg
  have hq3 := congrArg (fun s : List Nat => s.getD 2 0) hseg
  change q 1=6+9*a at hq1
  change q 2=8+9*b at hq2
  change q 3=9*c at hq3
  have hsp : wordPrefix q 4=[11,6+9*a,8+9*b,9*c] := by
    rw [prefix_four,hq0,hq1,hq2,hq3]
  obtain ⟨_h2,_h3,hl3raw,hl4raw⟩ :=
    prefix_four_frame q 11 (6+9*a) (8+9*b) (9*c) hsp
  have hlo := growing_source_lower a b c ha hb hc hle
  have hl3 : DecimalDigits.carry q 3=b := hl3raw.trans hlo.1
  have hl4 : DecimalDigits.carry q 4=c := hl4raw.trans hlo.2
  have hp3 := congrArg (fun s : List Nat => s.getD 3 0) hprefix
  change p 3=8 at hp3
  have hr3bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-3) (by omega)
  have hr4bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-5) (by omega)
  have he3 := growing_emission q K 3 hq (by omega) (by decide) hg
  change nextColumns q K 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 2) (DecimalDigits.carry q (K-3)) at he3
  rw [hcols 3 (by omega),hp3,hq3,hl3,hq2] at he3
  have hr3 := growing_source_reverse_three b c (DecimalDigits.carry q (K-3))
    hb hc (by omega) hle he3
  have hprev := reverse_frame q K 3 hq (by omega)
  change SevenColumn.carry (q 3) (DecimalDigits.carry q (K-4))=
    DecimalDigits.carry q (K-3) at hprev
  rw [hq3,hr3] at hprev
  have hcurrent := reverse_frame q K 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (K-5))=
    DecimalDigits.carry q (K-4) at hcurrent
  have he4 := growing_emission q K 4 hq (by omega) (by decide) hg
  change nextColumns q K 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 3) (DecimalDigits.carry q (K-4)) at he4
  rw [hcols 4 (by omega),hl4,hq3] at he4
  obtain ⟨_hc0,hp4,hq4,hlo5,hr5⟩ := growing_large_fifth_scalar
    c (q 4) (DecimalDigits.carry q (K-4)) (DecimalDigits.carry q (K-5)) (p 4)
    hc (by have hb4 := hq.2.2.1 4 (by omega); omega)
    (by omega) (by omega) hfifth hprev hcurrent he4
  have hl5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hl4]
    exact hlo5
  exact growing_zero_low_nine_tail_impossible
    q p K L 4 hq hp hwidth.symm (by omega) hg hcols
    hq4 hl5 hr5 (hreverse hp4)


private theorem actual_nine_fourteen_step
    (t L j u : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hu : u<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[9,14,18,16,4+j+9*u]) :
    ∃ e, SameNongrowingFourStep t L d e L [9,14,18,16] [4,17,8,18] ∧
      wordPrefix (columnSum e L) 5=[4,17,8,18,1+j+5*u-j*u] ∧
      DecimalDigits.carry (columnSum e L) 5=0 ∧
      DecimalDigits.carry (columnSum e L) (L-5)+j+u=1+2*j*u := by
  have hp4 : wordPrefix (columnSum d L) 4=[9,14,18,16] := by
    have h := congrArg (fun p : List Nat => p.take 4) hp
    change wordPrefix (columnSum d L) 4=[9,14,18,16] at h
    exact h
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 9 14 18 16 d (by omega) hd hp4
      (by
        intro q K hq hK hip
        exact short_forward_nongrowing 9 [14,18,16]
          (by decide) (by decide) nine_fourteen_eighteen_growing_impossible
          q K hq (by simpa only [List.length_cons,List.length_nil] using hK) hip)
  subst K
  have hs := nine_fourteen_eighteen_sixteen_nongrowing_source (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[4,17,8,18] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 4 17 8 18 hsp
  change DecimalDigits.carry q 3=0 at hl3
  change DecimalDigits.carry q 4=1 at hl4
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  have ho4 := congrArg (fun p : List Nat => p.getD 4 0) hp
  change columnSum d L 3=16 at ho3
  change columnSum d L 4=4+j+9*u at ho4
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)=0 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  rw [hr4] at hreverse
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),ho4,hl4] at he4
  obtain ⟨hq4,hl5scalar,hr5⟩ := first_fifth_scalar
    j u (q 4) (DecimalDigits.carry q (L-5)) hj hu
    (by have hb := hq.2.2.1 4 (by omega); omega) (by omega) hreverse he4
  have hl5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hl4]
    exact hl5scalar
  have hs5 : wordPrefix q 5=[4,17,8,18,1+j+5*u-j*u] := by
    have h := congrArg (fun p : List Nat => p++[q 4]) hsp
    change wordPrefix q 5=[4,17,8,18,q 4] at h
    rw [hq4] at h
    exact h
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp4,hs,hno⟩,hs5,hl5,hr5⟩

private theorem actual_four_seventeen_step
    (t L j u : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hu : u<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,17,8,18,1+j+5*u-j*u]) :
    ∃ e, SameNongrowingFourStep t L d e L [4,17,8,18] [2,8,14,8] ∧
      wordPrefix (columnSum e L) 5=[2,8,14,8,10+j+3*u-j*u] ∧
      DecimalDigits.carry (columnSum e L) 5=1 ∧
      DecimalDigits.carry (columnSum e L) (L-5)+j+u=1+j*u := by
  have hp4 : wordPrefix (columnSum d L) 4=[4,17,8,18] := by
    have h := congrArg (fun p : List Nat => p.take 4) hp
    change wordPrefix (columnSum d L) 4=[4,17,8,18] at h
    exact h
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 4 17 8 18 d (by omega) hd hp4
      (by
        intro q K hq hK hip
        exact short_forward_nongrowing 4 [17,8,18]
          (by decide) (by decide) four_seventeen_growing_impossible
          q K hq (by simpa only [List.length_cons,List.length_nil] using hK) hip)
  subst K
  have hs := four_seventeen_eight_eighteen_nongrowing_source (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[2,8,14,8] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 2 8 14 8 hsp
  change DecimalDigits.carry q 3=1 at hl3
  change DecimalDigits.carry q 4=0 at hl4
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  have ho4 := congrArg (fun p : List Nat => p.getD 4 0) hp
  change columnSum d L 3=18 at ho3
  change columnSum d L 4=1+j+5*u-j*u at ho4
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)=1 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  rw [hr4] at hreverse
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),ho4,hl4] at he4
  obtain ⟨hq4,hl5scalar,hr5⟩ := second_fifth_scalar
    j u (q 4) (DecimalDigits.carry q (L-5)) hj hu
    (by have hb := hq.2.2.1 4 (by omega); omega) (by omega) hreverse he4
  have hl5 : DecimalDigits.carry q 5=1 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=1
    rw [hl4]
    exact hl5scalar
  have hs5 : wordPrefix q 5=[2,8,14,8,10+j+3*u-j*u] := by
    have h := congrArg (fun p : List Nat => p++[q 4]) hsp
    change wordPrefix q 5=[2,8,14,8,q 4] at h
    rw [hq4] at h
    exact h
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp4,hs,hno⟩,hs5,hl5,hr5⟩



private theorem actual_two_eight_step
    (t L j u : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hu : u<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,8,14,8,10+j+3*u-j*u])
    (hport : DecimalDigits.carry (columnSum d L) (L-5)+j+u=1+j*u) :
    ∃ e, SameNongrowingFourStep t L d e L [2,8,14,8] [1,4,7,4] ∧
      wordPrefix (columnSum e L) 5=[1,4,7,4,5+u] ∧
      DecimalDigits.carry (columnSum e L) 5=0 ∧
      DecimalDigits.carry (columnSum e L) (L-5)+j*u=j+u := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hp4 : wordPrefix (columnSum d L) 4=[2,8,14,8] := by
    have h := congrArg (fun p : List Nat => p.take 4) hp
    change wordPrefix (columnSum d L) 4=[2,8,14,8] at h
    exact h
  have ho4 := congrArg (fun p : List Nat => p.getD 4 0) hp
  change columnSum d L 4=10+j+3*u-j*u at ho4
  have hbound := second_fifth_bounds j u
    (DecimalDigits.carry (columnSum d L) (L-5)) (columnSum d L 4)
    hj hu ho4 hport
  obtain ⟨e,M,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e M
  have hq : Admissible M q := canonical_admissible _ _ _ he
  change nextWidth q M=L at hw
  change ∀ i, i<L → nextColumns q M i=columnSum d L i at hcols
  have hmax : nextWidth q M≤M+1 := by
    unfold nextWidth
    split <;> omega
  have hM : 6≤M := by omega
  have hip := (image_four q M L d (by omega) hcols).trans hp4
  have hcarry := DecimalDigits.carry_bounded q M hq.2.2.1 M (Nat.le_refl M)
  have hmodes : DecimalDigits.carry q M=0 ∨ DecimalDigits.carry q M=1 := by
    omega
  have hn : DecimalDigits.carry q M=0 := by
    rcases hmodes with hn | hg
    · exact hn
    · have hML : M+1=L := by simpa [nextWidth,hg] using hw
      exact False.elim (two_eight_fourteen_eight_large_growing_impossible
        q (columnSum d L) M L hq (canonical_admissible _ _ _ hd)
        hL hML hcols hg hp4 hbound.1 hbound.2)
  have hML : M=L := by simpa [nextWidth,hn] using hw
  subst M
  have hno := nongrowing_prefix q L 4 [2,8,14,8] hq (by omega) hn hip
  have hs := two_eight_fourteen_eight_nongrowing_source (wordPrefix q 4) hno
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 1 4 7 4 hs
  change DecimalDigits.carry q 3=0 at hl3
  change DecimalDigits.carry q 4=0 at hl4
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=8 at ho3
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)=0 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  rw [hr4] at hreverse
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),ho4,hl4] at he4
  obtain ⟨hq4,hl5scalar,hr5⟩ := third_fifth_scalar
    j u (q 4) (DecimalDigits.carry q (L-5)) hj hu
    (by have hb := hq.2.2.1 4 (by omega); omega) (by omega) hreverse he4
  have hl5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hl4]
    exact hl5scalar
  have hs5 : wordPrefix q 5=[1,4,7,4,5+u] := by
    have h := congrArg (fun p : List Nat => p++[q 4]) hs
    change wordPrefix q 5=[1,4,7,4,q 4] at h
    rw [hq4] at h
    exact h
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp4,hs,hno⟩,hs5,hl5,hr5⟩



def BOneGrowingEarlierHistory
    (t L j u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ u<2 ∧
  wordPrefix (columnSum d L) 5=[9,14,18,16,4+j+9*u] ∧ 3≤t ∧
  ∃ e f a,
    SameNongrowingFourStep t L d e L [9,14,18,16] [4,17,8,18] ∧
    SameNongrowingFourStep (t-1) L e f L [4,17,8,18] [2,8,14,8] ∧
    SameNongrowingFourStep (t-2) L f a L [2,8,14,8] [1,4,7,4] ∧
    wordPrefix (columnSum e L) 5=[4,17,8,18,1+j+5*u-j*u] ∧
    wordPrefix (columnSum f L) 5=[2,8,14,8,10+j+3*u-j*u] ∧
    wordPrefix (columnSum a L) 5=[1,4,7,4,5+u] ∧
    DecimalDigits.carry (columnSum e L) 5=0 ∧
    DecimalDigits.carry (columnSum f L) 5=1 ∧
    DecimalDigits.carry (columnSum a L) 5=0 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j+u=1+2*j*u ∧
    DecimalDigits.carry (columnSum f L) (L-5)+j+u=1+j*u ∧
    DecimalDigits.carry (columnSum a L) (L-5)+j*u=j+u

theorem actual_bone_growing_earlier_history
    (t L j u : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hu : u<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[9,14,18,16,4+j+9*u]) :
    BOneGrowingEarlierHistory t L j u d := by
  obtain ⟨e,he,hep,hel,her⟩ := actual_nine_fourteen_step t L j u d hL hj hu hd hp
  obtain ⟨f,hf,hfp,hfl,hfr⟩ :=
    actual_four_seventeen_step (t-1) L j u e hL hj hu he.1 hep
  have hfc : Canonical (orbit 196 (t-2)) f L := by
    simpa only [Nat.sub_sub] using hf.1
  obtain ⟨a,ha,hap,hal,har⟩ :=
    actual_two_eight_step (t-2) L j u f hL hj hu hfc hfp hfr
  have htime := actual_width_four_positive (t-2) L f (by omega) hfc
  exact ⟨hd,hL,hj,hu,hp,by omega,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har⟩

def BOneGrowingEarlierFrame (t K j n : Nat) (e : Nat → Nat) : Prop :=
  n=1 ∧ ∃ u v, u<2 ∧ v<2 ∧
    columnSum e K 4=4+j+9*u ∧ DecimalDigits.carry (columnSum e K) 5=u ∧
    DecimalDigits.carry (columnSum e K) (K-4)=u ∧
    DecimalDigits.carry (columnSum e K) (K-5)=v ∧
    SevenColumn.carry (columnSum e K 4) v=u ∧
    BOneGrowingEarlierHistory t K j u e

def BOneFifthEarlierHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K)) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_fifth_earlier_history
    (t L j c n : Nat) (d : Nat → Nat) (hL : 9≤L) (hj : j<2)
    (old : BOneFifthHistory t L j c n d) :
    BOneFifthEarlierHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := old
  refine ⟨e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with hng | ⟨hc1,hg,hKL,hp,hn1,u,v,hu,hv,hq4,hl5,hr4,hr5,htail⟩
  · exact Or.inl hng
  · have hp5 : wordPrefix (columnSum e K) 5=[9,14,18,16,4+j+9*u] := by
      have h := congrArg (fun p : List Nat => p++[columnSum e K 4]) hp
      change wordPrefix (columnSum e K) 5=[9,14,18,16,columnSum e K 4] at h
      rw [hq4] at h
      exact h
    exact Or.inr ⟨hc1,hg,hKL,hp,hn1,u,v,hu,hv,hq4,hl5,hr4,hr5,htail,
      actual_bone_growing_earlier_history (t-1) K j u e (by omega) hj hu he hp5⟩

theorem bone_fifth_earlier_preserves_fifths
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFifthEarlierHistory t L j c n d) :
    BOneFifthHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := history
  refine ⟨e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with hng | ⟨hc1,hg,hKL,hp,hn1,u,v,hu,hv,hq4,hl5,hr4,hr5,htail,_hearlier⟩
  · exact Or.inl hng
  · exact Or.inr ⟨hc1,hg,hKL,hp,hn1,u,v,hu,hv,hq4,hl5,hr4,hr5,htail⟩

#print axioms actual_bone_growing_earlier_history
#print axioms refine_bone_fifth_earlier_history
#print axioms bone_fifth_earlier_preserves_fifths

end Actual196C2BOneGrowingEarlier
