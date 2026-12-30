import P196.Actual196C2BOneGrowingEarlier

/-!
The retained original C2 b-one nongrowing mode has two further genuine
nongrowing predecessors and then a genuine growing predecessor.
All original j/c/n parameters, both original incoming modes, canonical
witnesses, widths and full column maps remain attached. Four private
frame utilities are exact zero-credit copies from accepted b3e6.
This source has not entered native verification.
-/
namespace Actual196C2BOneNongrowingEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier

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

private theorem five_two_growing_impossible
    (c : Nat) (s : List Nat)
    (h : OverflowTail [2,7,3+5*c] s 14 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,_hA,hp,_hc0,he1,_tail1⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at he1
  omega

private theorem two_eleven_first_scalar (A p r : Nat)
    (_hA : A<19) (hp : p<2) (hr : r<2)
    (hc : SevenColumn.carry A r=p)
    (he : 11=lowDigit A 1+lowDigit 11 p) :
    A=18 ∧ p=1 ∧ SevenColumn.carry A 1=1 := by
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢
  <;> omega

private theorem two_eleven_three_growing_impossible
    (c : Nat) (s : List Nat)
    (h : OverflowTail [11,3,1+3*c] s 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hc0,he1,tail1⟩ := overflow_uncons h
  obtain ⟨B,r,_s2,_hs1,_hB,hr,hc1,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,_hp1,hAc⟩ := two_eleven_first_scalar A p r hA hp hr hc1 he1
  rw [hAc,hAeq] at he2
  simp only [SevenColumn.lowDigit] at he2
  omega

private theorem five_two_seven_nongrowing_source
    (c : Nat) (hc : c<2) (s : List Nat)
    (h : NoOverflow [5,2,7,3+5*c] s 0 0) :
    s=[2,11,3,1+3*c] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 5 2 7 (3+5*c) s h
  have hstep0 : A=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hstep0 with ⟨rfl,rfl⟩
  have hstep1 : B=11 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hstep1 with ⟨rfl,rfl⟩
  have hstep2 : C=3 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases hstep2 with ⟨rfl,rfl⟩
  have hstep3 : D=1+3*c := by
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    <;> omega
  rw [hstep3] at hs
  exact hs

private theorem two_eleven_three_nongrowing_source
    (c : Nat) (hc : c<2) (s : List Nat)
    (h : NoOverflow [2,11,3,1+3*c] s 0 0) :
    s=[1,5,11,10+c] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 11 3 (1+3*c) s h
  have hstep0 : A=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hstep0 with ⟨rfl,rfl⟩
  have hstep1 : B=5 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hstep1 with ⟨rfl,rfl⟩
  have hstep2 : C=11 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases hstep2 with ⟨rfl,rfl⟩
  have hstep3 : D=10+c := by
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    <;> omega
  rw [hstep3] at hs
  exact hs

private theorem first_fifth_scalar (j c n A r z V : Nat)
    (hj : j<2) (hc : c<2) (hn : n<2)
    (_hA : A<19) (hz : z<2)
    (hr : r+c=1) (hreverse : SevenColumn.carry A z=r)
    (hV : V+10*c=11+4*n+j*n)
    (he : V=lowDigit A 0+lowDigit A z) :
    A+15*c=15+2*n+j*n ∧
      SevenColumn.carry A 0+c=1 ∧ z+j*n=1 := by
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega

private theorem second_fifth_scalar (j c n A z V : Nat)
    (hj : j<2) (hc : c<2) (hn : n<2)
    (_hA : A<19) (hz : z<2)
    (hreverse : SevenColumn.carry A z=c)
    (hV : V+15*c=15+2*n+j*n)
    (he : V=lowDigit A 1+lowDigit A z) :
    A=7+2*c+n+c*j*n ∧
      SevenColumn.carry A 1=c ∧ z+2*c*j*n=c+j*n := by
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega

private theorem one_five_first_scalar (A p r : Nat)
    (_hA : A<19) (hp : p<2) (hr : r<2)
    (hc : SevenColumn.carry A r=p)
    (he : 5=lowDigit A 1+lowDigit 10 p) :
    A=4+9*p ∧ SevenColumn.carry A 1=p := by
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢
  <;> omega

private theorem one_five_eleven_second_scalar (B p r s : Nat)
    (_hB : B<19) (hp : p<2) (hr : r<2) (hs : s<2)
    (hc : SevenColumn.carry B s=r)
    (he : 11=lowDigit B p+lowDigit (4+9*p) r) :
    B=7+9*r ∧ SevenColumn.carry B p=r := by
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> rcases (show s=0 ∨ s=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he ⊢
  <;> omega

private theorem one_five_eleven_fourth_scalar (c C b r z : Nat)
    (hc : c<2) (_hC : C<19) (hb : b<2) (hr : r<2) (hz : z<2)
    (hcarry : SevenColumn.carry C z=r)
    (he : 10+c=lowDigit C b+lowDigit (7+9*b) r) :
    C=3+c+9*r ∧ SevenColumn.carry C b=r := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hcarry he ⊢
  <;> omega

private theorem one_five_eleven_growing_source
    (c : Nat) (hc : c<2) (s : List Nat)
    (h : OverflowTail [5,11,10+c] s 10 1 1) :
    ∃ a b r, a<2 ∧ b<2 ∧ r<2 ∧
      s=[4+9*a,7+9*b,3+c+9*r] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,_hc0,he1,tail1⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hc1,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hc2,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨z,hz,hc3⟩ := tail3.outer_carry
  obtain ⟨hAeq,hAc⟩ := one_five_first_scalar A a b hA ha hb hc1 he1
  rw [hAc,hAeq] at he2
  rw [hAc] at he3
  obtain ⟨hBeq,hBc⟩ :=
    one_five_eleven_second_scalar B a b r hB ha hb hr hc2 he2
  rw [hBc,hBeq] at he3
  obtain ⟨hCeq,_hCc⟩ :=
    one_five_eleven_fourth_scalar c C b r z hc hC hb hr hz hc3 he3
  cases tail3
  refine ⟨a,b,r,ha,hb,hr,?_⟩
  rw [hs0,hs1,hs2,hAeq,hBeq,hCeq]

private theorem one_five_eleven_fifth_scalar (j c n r A s z : Nat)
    (hj : j<2) (hc : c<2) (hn : n<2)
    (hr : r<2) (_hA : A<19) (hs : s<2) (hz : z<2)
    (hcarry : SevenColumn.carry A z=s)
    (he : 7+2*c+n+c*j*n=
      lowDigit A r+lowDigit (3+c+9*r) s) :
    A=4+c+n+c*j*n+9*s ∧ SevenColumn.carry A r=s := by
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> rcases (show s=0 ∨ s=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hcarry he ⊢
  <;> omega

private theorem growing_lower_frame (a b c r : Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hr : r<2) :
    SevenColumn.carry (4+9*a) (SevenColumn.carry 10 0)=a ∧
    SevenColumn.carry (7+9*b)
      (SevenColumn.carry (4+9*a) (SevenColumn.carry 10 0))=b ∧
    SevenColumn.carry (3+c+9*r)
      (SevenColumn.carry (7+9*b)
        (SevenColumn.carry (4+9*a) (SevenColumn.carry 10 0)))=r := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  <;> rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry]
  <;> omega

private theorem growing_reverse_frame (a b c r z1 z2 z3 : Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hr : r<2)
    (h1 : z1<2) (h2 : z2<2) (h3 : z3<2) :
    SevenColumn.carry (4+9*a) z1=a ∧
    SevenColumn.carry (7+9*b) z2=b ∧
    SevenColumn.carry (3+c+9*r) z3=r := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  <;> rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry]
  <;> omega

private theorem actual_five_two_step
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hc : c<2) (hnbit : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,2,7,3+5*c])
    (hfifth : columnSum d L 4+10*c=11+4*n+j*n) :
    ∃ e, SameNongrowingFourStep t L d e L
        [5,2,7,3+5*c] [2,11,3,1+3*c] ∧
      columnSum e L 4+15*c=15+2*n+j*n ∧
      DecimalDigits.carry (columnSum e L) 5+c=1 ∧
      DecimalDigits.carry (columnSum e L) (L-5)+j*n=1 := by
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 5 2 7 (3+5*c) d
      (by omega) hd hp
      (by
        intro q K hq hK hip
        exact short_forward_nongrowing 5 [2,7,3+5*c]
          (by decide) (by decide) (five_two_growing_impossible c)
          q K hq (by simpa only [List.length_cons,List.length_nil] using hK) hip)
  subst K
  have hs := five_two_seven_nongrowing_source
    c hc (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[2,11,3,1+3*c] := hs
  obtain ⟨_hq2,hq3,hl3,hl4raw⟩ := prefix_four_frame q 2 11 3 (1+3*c) hsp
  change DecimalDigits.carry q 3=0 at hl3
  have hl4 : DecimalDigits.carry q 4=0 := by
    rw [hl4raw]
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> rfl
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=3+5*c at ho3
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)+c=1 := by
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.lowDigit] at he3
    <;> omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),hl4] at he4
  obtain ⟨hq4,hl5scalar,hr5⟩ := first_fifth_scalar
    j c n (q 4) (DecimalDigits.carry q (L-4))
    (DecimalDigits.carry q (L-5)) (columnSum d L 4)
    hj hc hnbit (by have hb := hq.2.2.1 4 (by omega); omega)
    (by omega) hr4 hreverse hfifth he4
  have hl5 : DecimalDigits.carry q 5+c=1 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)+c=1
    rw [hl4]
    exact hl5scalar
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp,hs,hno⟩,hq4,hl5,hr5⟩

private theorem actual_two_eleven_step
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hc : c<2) (hnbit : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,11,3,1+3*c])
    (hfifth : columnSum d L 4+15*c=15+2*n+j*n) :
    ∃ e, SameNongrowingFourStep t L d e L
        [2,11,3,1+3*c] [1,5,11,10+c] ∧
      columnSum e L 4=7+2*c+n+c*j*n ∧
      DecimalDigits.carry (columnSum e L) 5=c ∧
      DecimalDigits.carry (columnSum e L) (L-5)+2*c*j*n=c+j*n := by
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 2 11 3 (1+3*c) d
      (by omega) hd hp
      (by
        intro q K hq hK hip
        exact short_forward_nongrowing 2 [11,3,1+3*c]
          (by decide) (by decide) (two_eleven_three_growing_impossible c)
          q K hq (by simpa only [List.length_cons,List.length_nil] using hK) hip)
  subst K
  have hs := two_eleven_three_nongrowing_source
    c hc (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[1,5,11,10+c] := hs
  obtain ⟨_hq2,hq3,hl3,hl4raw⟩ := prefix_four_frame q 1 5 11 (10+c) hsp
  change DecimalDigits.carry q 3=1 at hl3
  have hl4 : DecimalDigits.carry q 4=1 := by
    rw [hl4raw]
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl <;> rfl
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=1+3*c at ho3
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)=c := by
    rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.lowDigit] at he3
    <;> omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  rw [hr4] at hreverse
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),hl4] at he4
  obtain ⟨hq4,hl5scalar,hr5⟩ := second_fifth_scalar
    j c n (q 4) (DecimalDigits.carry q (L-5)) (columnSum d L 4)
    hj hc hnbit (by have hb := hq.2.2.1 4 (by omega); omega)
    (by omega) hreverse hfifth he4
  have hl5 : DecimalDigits.carry q 5=c := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=c
    rw [hl4]
    exact hl5scalar
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp,hs,hno⟩,hq4,hl5,hr5⟩

def BOneNongrowingUpperSource
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K a b r s z,
    Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ z<2 ∧
    wordPrefix (columnSum e K) 5=
      [10,4+9*a,7+9*b,3+c+9*r,4+c+n+c*j*n+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    DecimalDigits.carry (columnSum e K) (K-5)=z ∧
    SevenColumn.carry (columnSum e K 4) z=s

private theorem actual_one_five_eleven_source
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hc : c<2) (hnbit : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,5,11,10+c])
    (hfifth : columnSum d L 4=7+2*c+n+c*j*n) :
    BOneNongrowingUpperSource t L j c n d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun p : List Nat => p.getD 0 0) hp
  change columnSum d L 0=1 at hhead
  obtain ⟨e,K,he,hw,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change ∀ i, i<L → nextColumns q K i=columnSum d L i at hcols
  change DecimalDigits.carry q K=1 at hg
  have hKL : K+1=L := by simpa [nextWidth,hg] using hw
  have hK : 6≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨hq0,htail⟩ := growing_four_frame 1 5 11 (10+c)
    (by decide) (by decide) q K hq (by omega) hg hip
  obtain ⟨a,b,r,ha,hb,hr,hseg⟩ :=
    one_five_eleven_growing_source c hc (segment q 1 3) htail
  have hq1 := congrArg (fun p : List Nat => p.getD 0 0) hseg
  have hq2 := congrArg (fun p : List Nat => p.getD 1 0) hseg
  have hq3 := congrArg (fun p : List Nat => p.getD 2 0) hseg
  change q 1=4+9*a at hq1
  change q 2=7+9*b at hq2
  change q 3=3+c+9*r at hq3
  have hsp : wordPrefix q 4=[10,4+9*a,7+9*b,3+c+9*r] := by
    rw [prefix_four,hq0,hq1,hq2,hq3]
  obtain ⟨_h2,_h3,hl3raw,hl4raw⟩ :=
    prefix_four_frame q 10 (4+9*a) (7+9*b) (3+c+9*r) hsp
  have hlo := growing_lower_frame a b c r ha hb hc hr
  have hl1 : DecimalDigits.carry q 1=1 := by
    change SevenColumn.carry (q 0) 0=1
    rw [hq0]
    rfl
  have hl2 : DecimalDigits.carry q 2=a := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=a
    rw [hq1,hl1]
    exact hlo.1
  have hl3 : DecimalDigits.carry q 3=b := hl3raw.trans hlo.2.1
  have hl4 : DecimalDigits.carry q 4=r := hl4raw.trans hlo.2.2
  have hr2bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-2) (by omega)
  have hr3bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-3) (by omega)
  have hr4bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-5) (by omega)
  have hrv := growing_reverse_frame a b c r
    (DecimalDigits.carry q (K-2)) (DecimalDigits.carry q (K-3))
    (DecimalDigits.carry q (K-4))
    ha hb hc hr (by omega) (by omega) (by omega)
  have hreverse1 := reverse_frame q K 1 hq (by omega)
  change SevenColumn.carry (q 1) (DecimalDigits.carry q (K-2))=
    DecimalDigits.carry q (K-1) at hreverse1
  rw [hq1] at hreverse1
  have hr1 : DecimalDigits.carry q (K-1)=a := hreverse1.symm.trans hrv.1
  have hreverse2 := reverse_frame q K 2 hq (by omega)
  change SevenColumn.carry (q 2) (DecimalDigits.carry q (K-3))=
    DecimalDigits.carry q (K-2) at hreverse2
  rw [hq2] at hreverse2
  have hr2 : DecimalDigits.carry q (K-2)=b := hreverse2.symm.trans hrv.2.1
  have hreverse3 := reverse_frame q K 3 hq (by omega)
  change SevenColumn.carry (q 3) (DecimalDigits.carry q (K-4))=
    DecimalDigits.carry q (K-3) at hreverse3
  rw [hq3] at hreverse3
  have hr3 : DecimalDigits.carry q (K-3)=r := hreverse3.symm.trans hrv.2.2
  have hreverse4 := reverse_frame q K 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (K-5))=
    DecimalDigits.carry q (K-4) at hreverse4
  have he4 := growing_emission q K 4 hq (by omega) (by decide) hg
  change nextColumns q K 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 3) (DecimalDigits.carry q (K-4)) at he4
  rw [hcols 4 (by omega),hfifth,hl4,hq3] at he4
  obtain ⟨hq4,hl5scalar⟩ := one_five_eleven_fifth_scalar
    j c n r (q 4) (DecimalDigits.carry q (K-4))
    (DecimalDigits.carry q (K-5))
    hj hc hnbit hr (by have hb4 := hq.2.2.1 4 (by omega); omega)
    (by omega) (by omega) hreverse4 he4
  have hl5 : DecimalDigits.carry q 5=DecimalDigits.carry q (K-4) := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=_
    rw [hl4]
    exact hl5scalar
  have hs5 : wordPrefix q 5=
      [10,4+9*a,7+9*b,3+c+9*r,4+c+n+c*j*n+9*DecimalDigits.carry q (K-4)] := by
    have h := congrArg (fun p : List Nat => p++[q 4]) hsp
    change wordPrefix q 5=[10,4+9*a,7+9*b,3+c+9*r,q 4] at h
    rw [hq4] at h
    exact h
  exact ⟨e,K,a,b,r,DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
    he,hK,hKL,hw,hcols,hg,ha,hb,hr,by omega,by omega,hs5,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,rfl,rfl,hreverse4⟩

def BOneNongrowingEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ c<2 ∧ n<2 ∧
  wordPrefix (columnSum d L) 4=[5,2,7,3+5*c] ∧
  BOneNongrowingFifthFrame j c n L (columnSum d L) ∧
  3≤t ∧ ∃ e f,
    SameNongrowingFourStep t L d e L
      [5,2,7,3+5*c] [2,11,3,1+3*c] ∧
    SameNongrowingFourStep (t-1) L e f L
      [2,11,3,1+3*c] [1,5,11,10+c] ∧
    columnSum e L 4+15*c=15+2*n+j*n ∧
    DecimalDigits.carry (columnSum e L) 5+c=1 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j*n=1 ∧
    columnSum f L 4=7+2*c+n+c*j*n ∧
    DecimalDigits.carry (columnSum f L) 5=c ∧
    DecimalDigits.carry (columnSum f L) (L-5)+2*c*j*n=c+j*n ∧
    BOneNongrowingUpperSource (t-2) L j c n f

theorem actual_bone_nongrowing_earlier_history
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hj : j<2) (hc : c<2) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,2,7,3+5*c])
    (hframe : BOneNongrowingFifthFrame j c n L (columnSum d L)) :
    BOneNongrowingEarlierHistory t L j c n d := by
  obtain ⟨e,he,hefifth,hel,her⟩ := actual_five_two_step
    t L j c n d hL hj hc hn hd hp hframe.2.1
  have hep : wordPrefix (columnSum e L) 4=[2,11,3,1+3*c] :=
    he.2.2.2.2.2.2.1
  obtain ⟨f,hf,hffifth,hfl,hfr⟩ := actual_two_eleven_step
    (t-1) L j c n e hL hj hc hn he.1 hep hefifth
  have hfc : Canonical (orbit 196 (t-2)) f L := by
    simpa only [Nat.sub_sub] using hf.1
  have hfp : wordPrefix (columnSum f L) 4=[1,5,11,10+c] :=
    hf.2.2.2.2.2.2.1
  have hsource := actual_one_five_eleven_source
    (t-2) L j c n f hL hj hc hn hfc hfp hffifth
  have htime := actual_width_four_positive (t-2) L f (by omega) hfc
  exact ⟨hd,hL,hj,hc,hn,hp,hframe,by omega,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hsource⟩

def BOneBothEarlierHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_both_earlier_history
    (t L j c n : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hj : j<2) (hc : c<2) (hn : n<2)
    (old : BOneFifthEarlierHistory t L j c n d) :
    BOneBothEarlierHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := old
  refine ⟨e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,
      actual_bone_nongrowing_earlier_history
        (t-1) K j c n e (by omega) hj hc hn he hp hframe⟩
  · exact Or.inr hg

theorem bone_both_earlier_preserves_growing_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneBothEarlierHistory t L j c n d) :
    BOneFifthEarlierHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := history
  refine ⟨e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,_hearlier⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe⟩
  · exact Or.inr hg

end Actual196C2BOneNongrowingEarlier

#print axioms Actual196C2BOneNongrowingEarlier.actual_bone_nongrowing_earlier_history
#print axioms Actual196C2BOneNongrowingEarlier.refine_bone_both_earlier_history
#print axioms Actual196C2BOneNongrowingEarlier.bone_both_earlier_preserves_growing_earlier
