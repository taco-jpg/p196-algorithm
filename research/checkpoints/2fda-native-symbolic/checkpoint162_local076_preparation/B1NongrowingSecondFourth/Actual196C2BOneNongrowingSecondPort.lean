import P196.Actual196C2BOneNongrowingFirstPort

/-!
The same first-port-zero terminal source cannot have both its second
and fourth source bits equal to one. The proof retains all incoming
modes and the original fifth coefficient through three actual links.
The surviving bit combinations and the separate original growing
ancestry remain. Native verification has not started.
-/
namespace Actual196C2BOneNongrowingSecondPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneNongrowingEarlier
open Actual196C2BOneNongrowingFirstPort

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

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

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

private theorem ten_four_sixteen_forward_nongrowing
    (C : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4≤K)
    (hp : wordPrefix (nextColumns q K) 4=[10,4,16,C]) :
    DecimalDigits.carry q K=0 := by
  by_cases hn : DecimalDigits.carry q K=0
  · exact hn
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hhead := congrArg (fun s : List Nat => s.getD 0 0) hp
    have hsecond := congrArg (fun s : List Nat => s.getD 1 0) hp
    have hthird := congrArg (fun s : List Nat => s.getD 2 0) hp
    change nextColumns q K 0=10 at hhead
    change nextColumns q K 1=4 at hsecond
    change nextColumns q K 2=16 at hthird
    have htail := actual_overflowTail q K 1 2 ha
      (by decide) (by omega) hg
    have hidx : K-1+1=K := by omega
    rw [Nat.sub_self,hidx,hg] at htail
    change OverflowTail [nextColumns q K 1,nextColumns q K 2] [q 1,q 2]
      (q 0) (DecimalDigits.carry q 1) 1 at htail
    have hemit := folded_emission_overflow q K 0 ha.1 hg
    have hout : nextColumns q K 0=1+lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hg,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter : 10=1+lowDigit (q 0) 0 := hhead.symm.trans hout
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    have hq0bound : q 0<19 := by have hb := ha.2.2.1 0 ha.1; omega
    obtain ⟨_hv,hfirst⟩ := overflowFirst_eq hq0bound hz hy houter
    have hq0 : q 0=9 := by
      simpa only [overflowFirst,if_neg (by decide)] using hfirst.symm
    have hl1 : DecimalDigits.carry q 1=0 := by
      change (q 0+0)/10=0
      rw [hq0]
    rw [hsecond,hthird,hq0,hl1] at htail
    obtain ⟨A,p,_s1,_hs0,hA,hpbit,hreverse,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨B,r,_s2,_hs1,_hB,hrbit,hy1,he1,_tail1⟩ := overflow_uncons tail0
    have hpOne : p=1 := by
      simp only [SevenColumn.carry] at hreverse
      omega
    rw [hpOne] at he0 hy1
    have hAeq : A=14 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at he0 hy1
      omega
    have hAlow : SevenColumn.carry A 0=1 := by rw [hAeq]; rfl
    rw [hAlow,hAeq] at he1
    rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.lowDigit] at he1
    <;> omega

private theorem ten_four_sixteen_nongrowing_source
    (c : Nat) (hc : c<2) (s : List Nat)
    (h : NoOverflow [10,4,16,12+c] s 0 0) :
    s=[5,2,8,6] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 10 4 16 (12+c) s h
  have h0 : A=5 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : B=2 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : C=8 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have h3 : D=6 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  simpa only [h3] using hs

private theorem five_two_eight_growing_impossible
    (s : List Nat) (h : OverflowTail [2,8,6] s 14 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,_hA,hp,_hy0,he0,_tail0⟩ := overflow_uncons h
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.lowDigit] at he0
  <;> omega

private theorem five_two_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,2,8,6] s 0 0) :
    s=[2,11,3,13] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 5 2 8 6 s h
  have h0 : A=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : B=11 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : C=3 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have h3 : D=13 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  simpa only [h3] using hs

private theorem two_eleven_thirteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,11,3,13] s 0 0) :
    s=[1,5,11,16] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 11 3 13 s h
  have h0 : A=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : B=5 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : C=11 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have h3 : D=16 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  simpa only [h3] using hs

private theorem first_fifth_ne_nine
    (j c n s A z : Nat) (hj : j<2) (hc : c<2)
    (hn : n<2) (hs : s<2) (hz : z<2)
    (hreverse : SevenColumn.carry A z=c)
    (he : 4+c+n+c*j*n+9*s=lowDigit A 0+lowDigit A z) :
    A≠9 := by
  intro hA
  rw [hA] at hreverse he
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
  <;> rcases (show s=0 ∨ s=1 by omega) with rfl | rfl
  <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he
  <;> omega

private theorem middle_fifth_upper
    (A z Y : Nat) (_hz : z<2)
    (hreverse : SevenColumn.carry A z=0)
    (hY : Y≠9) (he : Y=lowDigit A 1+lowDigit A z) :
    A≤8 := by
  have hsum : A+z<10 := by
    simp only [SevenColumn.carry] at hreverse
    omega
  by_cases hsmall : A≤8
  · exact hsmall
  · have hA : A=9 := by omega
    have hz0 : z=0 := by omega
    have hYeq : Y=9 := by
      simpa only [hA,hz0,SevenColumn.lowDigit,
        Nat.reduceAdd,Nat.reduceMod] using he
    exact False.elim (hY hYeq)

private theorem last_fifth_small
    (A z E : Nat) (_hz : z<2)
    (hreverse : SevenColumn.carry A z=0)
    (hE : E≤8) (he : E=lowDigit A 1+lowDigit A z) :
    A≤3 := by
  have hsum : A+z<10 := by
    simp only [SevenColumn.carry] at hreverse
    omega
  by_cases hA9 : A=9
  · have hz0 : z=0 := by omega
    simp only [hA9,hz0,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] at he
    omega
  · have hA8 : A≤8 := by omega
    have hl : lowDigit A 1=A+1 := by
      exact Nat.mod_eq_of_lt (by omega)
    have hr : lowDigit A z=A+z := by
      exact Nat.mod_eq_of_lt hsum
    rw [hl,hr] at he
    omega

private theorem sixteen_delayed_fifth_lower
    (A b r z : Nat) (hA : A<19)
    (hb : b<2) (hr : r<2) (hz : z<2)
    (hreverse : SevenColumn.carry A z=r)
    (he : 16=lowDigit A b+lowDigit (7+9*b) r) :
    8≤lowDigit A z := by
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega

private theorem one_five_eleven_sixteen_small_growing_impossible
    (V : Nat) (hV : V≤3) (s : List Nat)
    (h : OverflowTail [5,11,16,V] s 10 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,r,_s2,_hs1,hB,hr,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,z,_s3,_hs2,hC,hz,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,m,_s4,_hs3,_hD,hm,hy3,he3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 4 1 A p r
    (by decide) (by decide) (by decide) hA hp hr
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hy0)
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using he0) hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 4 7 p B r z
    (by decide) (by decide) hp hB hr hz hy1 he1 hy2
  rw [hBlow,hBeq] at he2
  have hdelay := sixteen_delayed_fifth_lower C r z m hC hr hz hm hy3 he2
  omega

private theorem actual_ten_four_sixteen_step
    (t L j c n s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hj : j<2) (hc : c<2) (hnbit : n<2) (hsbit : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,4,16,12+c])
    (hfifth : columnSum d L 4=4+c+n+c*j*n+9*s) :
    ∃ e, SameNongrowingFourStep t L d e L
        [10,4,16,12+c] [5,2,8,6] ∧
      columnSum e L 4≠9 := by
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 10 4 16 (12+c) d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        exact ten_four_sixteen_forward_nongrowing (12+c) q N hq hN hip)
  subst K
  have hs := ten_four_sixteen_nongrowing_source
    c hc (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[5,2,8,6] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 5 2 8 6 hsp
  change DecimalDigits.carry q 3=0 at hl3
  change DecimalDigits.carry q 4=0 at hl4
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=12+c at ho3
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)=c := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  rw [hr4] at hreverse
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),hfifth,hl4] at he4
  have hnot := first_fifth_ne_nine
    j c n s (q 4) (DecimalDigits.carry q (L-5))
    hj hc hnbit hsbit (by omega) hreverse he4
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp,hs,hno⟩,hnot⟩

private theorem actual_five_two_eight_step
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,2,8,6])
    (hfifth : columnSum d L 4≠9) :
    ∃ e, SameNongrowingFourStep t L d e L
        [5,2,8,6] [2,11,3,13] ∧
      columnSum e L 4≤8 := by
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 5 2 8 6 d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 5 [2,8,6]
          (by decide) (by decide) five_two_eight_growing_impossible
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  have hs := five_two_eight_nongrowing_source
    (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[2,11,3,13] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 2 11 3 13 hsp
  change DecimalDigits.carry q 3=0 at hl3
  change DecimalDigits.carry q 4=1 at hl4
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=6 at ho3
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
  rw [hcols 4 (by omega),hl4] at he4
  have hbound := middle_fifth_upper (q 4) (DecimalDigits.carry q (L-5))
    (columnSum d L 4) (by omega) hreverse hfifth he4
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp,hs,hno⟩,hbound⟩

private theorem actual_two_eleven_thirteen_step
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,11,3,13])
    (hfifth : columnSum d L 4≤8) :
    ∃ e, SameNongrowingFourStep t L d e L
        [2,11,3,13] [1,5,11,16] ∧
      columnSum e L 4≤3 := by
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 2 11 3 13 d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        apply short_forward_nongrowing 2 [11,3,13]
          (by decide) (by decide) ?_
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip
        intro s h
        exact two_eleven_three_growing_impossible 4 s
          (by simpa only [Nat.reduceMul,Nat.reduceAdd] using h))
  subst K
  have hs := two_eleven_thirteen_nongrowing_source
    (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[1,5,11,16] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 1 5 11 16 hsp
  change DecimalDigits.carry q 3=1 at hl3
  change DecimalDigits.carry q 4=1 at hl4
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=13 at ho3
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
  rw [hcols 4 (by omega),hl4] at he4
  have hbound := last_fifth_small (q 4) (DecimalDigits.carry q (L-5))
    (columnSum d L 4) (by omega) hreverse hfifth he4
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp,hs,hno⟩,hbound⟩

private theorem actual_one_five_eleven_sixteen_small_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,5,11,16])
    (hfifth : columnSum d L 4≤3) : False := by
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
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨hq0,_htail⟩ := growing_four_frame 1 5 11 16
    (by decide) (by decide) q K hq (by omega) hg hip
  have hl1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [hq0]
  have h1 := congrArg (fun p : List Nat => p.getD 1 0) hp
  have h2 := congrArg (fun p : List Nat => p.getD 2 0) hp
  have h3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 1=5 at h1
  change columnSum d L 2=11 at h2
  change columnSum d L 3=16 at h3
  have htail := actual_overflowTail q K 1 4 hq
    (by decide) (by omega) hg
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,hg] at htail
  change OverflowTail
    [nextColumns q K 1,nextColumns q K 2,nextColumns q K 3,nextColumns q K 4]
    (segment q 1 4) (q 0) (DecimalDigits.carry q 1) 1 at htail
  rw [hq0,hl1,hcols 1 (by omega),hcols 2 (by omega),
    hcols 3 (by omega),hcols 4 (by omega),h1,h2,h3] at htail
  exact one_five_eleven_sixteen_small_growing_impossible
    (columnSum d L 4) hfifth (segment q 1 4) htail


theorem actual_ten_four_sixteen_coupled_fifth_impossible
    (t L j c n s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hj : j<2) (hc : c<2) (hn : n<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=
      [10,4,16,12+c,4+c+n+c*j*n+9*s]) : False := by
  have hp4 := congrArg (fun p : List Nat => p.take 4) hp
  change wordPrefix (columnSum d L) 4=[10,4,16,12+c] at hp4
  have hfifth := congrArg (fun p : List Nat => p.getD 4 0) hp
  change columnSum d L 4=4+c+n+c*j*n+9*s at hfifth
  obtain ⟨e,he,hene⟩ := actual_ten_four_sixteen_step
    t L j c n s d hL hj hc hn hs hd hp4 hfifth
  obtain ⟨f,hf,hfle⟩ := actual_five_two_eight_step
    (t-1) L e hL he.1 he.2.2.2.2.2.2.1 hene
  obtain ⟨g,hg,hgle⟩ := actual_two_eleven_thirteen_step
    (t-1-1) L f hL hf.1 hf.2.2.2.2.2.2.1 hfle
  exact actual_one_five_eleven_sixteen_small_impossible
    (t-1-1-1) L g hL hg.1 hg.2.2.2.2.2.2.1 hgle


def BOneNongrowingUpperSecondPort
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperFirstPort t L j c n d ∧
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
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0 ∧ b+r≤1

private theorem refine_nongrowing_upper_second_port
    (t L j c n : Nat) (d : Nat → Nat)
    (hj : j<2) (hc : c<2) (hn : n<2)
    (old : BOneNongrowingUpperFirstPort t L j c n d) :
    BOneNongrowingUpperSecondPort t L j c n d := by
  have oldCopy := old.2
  obtain ⟨e,K,a,b,r,s,z,he,hK6,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero⟩ := oldCopy
  have hbr : b+r≤1 := by
    by_cases hbr : b+r≤1
    · exact hbr
    · have hbOne : b=1 := by omega
      have hrOne : r=1 := by omega
      have hsecond : 4+9*a=4 := by omega
      have hthird : 7+9*b=16 := by omega
      have hfourth : 3+c+9*r=12+c := by omega
      have hpBad : wordPrefix (columnSum e K) 5=
          [10,4,16,12+c,4+c+n+c*j*n+9*s] := by
        simpa only [hsecond,hthird,hfourth] using hp
      exact False.elim (actual_ten_four_sixteen_coupled_fifth_impossible
        (t-1) K j c n s e hK6 hj hc hn hs he hpBad)
  exact ⟨old,e,K,a,b,r,s,z,he,hK6,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero,hbr⟩

def BOneNongrowingSecondPortEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingFirstPortEarlierHistory t L j c n d ∧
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
    BOneNongrowingUpperSecondPort (t-2) L j c n f

private theorem refine_nongrowing_second_port_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingFirstPortEarlierHistory t L j c n d) :
    BOneNongrowingSecondPortEarlierHistory t L j c n d := by
  have oldCopy := old.2
  obtain ⟨hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hupper⟩ := oldCopy
  have hnew := refine_nongrowing_upper_second_port (t-2) L j c n f
    hj hc hn hupper
  exact ⟨old,hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hnew⟩

def BOneSecondPortHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneFirstPortHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingSecondPortEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_second_port_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFirstPortHistory t L j c n d) :
    BOneSecondPortHistory t L j c n d := by
  have oldCopy := old.2
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := oldCopy
  refine ⟨old,e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,
      refine_nongrowing_second_port_earlier (t-1) K j c n e hearlier⟩
  · exact Or.inr hg

theorem bone_second_port_preserves_first_port
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneSecondPortHistory t L j c n d) :
    BOneFirstPortHistory t L j c n d := history.1

end Actual196C2BOneNongrowingSecondPort

#print axioms Actual196C2BOneNongrowingSecondPort.actual_ten_four_sixteen_coupled_fifth_impossible
#print axioms Actual196C2BOneNongrowingSecondPort.refine_bone_second_port_history
#print axioms Actual196C2BOneNongrowingSecondPort.bone_second_port_preserves_first_port
