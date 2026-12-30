import P196.Actual196C2BOneNongrowingLowFourth
import P196.Actual196C2BOneFixedReturnFirstPort

/-!
The retained low-fourth source has three genuine nongrowing predecessors
and a growing source of smaller width. All predecessor maps, fifths and
reverse ports stay attached to the same original witnesses.
The previous original growing branch and the other terminal bit remain.
The copied private utilities carry no independent novelty.
Native verification has not started.
-/
namespace Actual196C2BOneNongrowingFixedReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneNongrowingEarlier
open Actual196C2BOneNongrowingFirstPort
open Actual196C2BOneNongrowingSecondPort
open Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneFixedReturnFirstPort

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

private theorem ten_four_sixteen_low_nongrowing_source
    (c : Nat) (hc : c<2) (s : List Nat)
    (h : NoOverflow [10,4,16,3+c] s 0 0) :
    s=[5,2,8,1+c] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 10 4 16 (3+c) s h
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
  have h3 : D=1+c := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  simpa only [h3] using hs

private theorem five_two_eight_low_growing_impossible
    (c : Nat) (s : List Nat)
    (h : OverflowTail [2,8,1+c] s 14 1 1) : False := by
  obtain ⟨A,p,_tail,_hs,_hA,hp,_hy,he,_hrest⟩ := overflow_uncons h
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.lowDigit] at he
  <;> omega

private theorem five_two_eight_low_nongrowing_source
    (c : Nat) (hc : c<2) (s : List Nat)
    (h : NoOverflow [5,2,8,1+c] s 0 0) :
    s=[2,11,3,10+c] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 5 2 8 (1+c) s h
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
  have h3 : D=10+c := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  simpa only [h3] using hs

private theorem two_eleven_three_low_growing_impossible
    (c : Nat) (s : List Nat)
    (h : OverflowTail [11,3,10+c] s 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hc0,he1,tail1⟩ := overflow_uncons h
  obtain ⟨B,r,_s2,_hs1,_hB,hr,hc1,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,_hp1,hAc⟩ := two_eleven_first_scalar A p r hA hp hr hc1 he1
  rw [hAc,hAeq] at he2
  simp only [SevenColumn.lowDigit] at he2
  omega

private theorem two_eleven_three_low_nongrowing_source
    (c : Nat) (hc : c<2) (s : List Nat)
    (h : NoOverflow [2,11,3,10+c] s 0 0) :
    s=[1,5,11,14+c] := by
  obtain ⟨A,B,C,D,p,q,r,z,hs,hA,hB,hC,hD,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 11 3 (10+c) s h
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
  have h3 : D=14+c := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  simpa only [h3] using hs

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



private theorem nongrowing_last_two_frames
    (q v : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5≤L)
    (hn : DecimalDigits.carry q L=0)
    (hmap : ∀ i, i<L → nextColumns q L i=v i) :
    DecimalDigits.carry q (L-4)<2 ∧
    DecimalDigits.carry q (L-5)<2 ∧
    SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
      DecimalDigits.carry q (L-4) ∧
    v 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
      lowDigit (q 3) (DecimalDigits.carry q (L-4)) ∧
    v 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
      lowDigit (q 4) (DecimalDigits.carry q (L-5)) := by
  have hr4 := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5 := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have ht := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at ht
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hmap 3 (by omega)] at he3
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hmap 4 (by omega)] at he4
  exact ⟨by omega,by omega,ht,he3,he4⟩

private theorem first_fixed_fifth
    (n A z : Nat) (hn : n<2) (hA : A<19) (hz : z<2)
    (hreverse : SevenColumn.carry A z=1)
    (he : 4+n=lowDigit A 0+lowDigit A z) :
    A=12 ∧ z=n := by
  rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
  <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega

private theorem middle_fixed_fifth
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hreverse : SevenColumn.carry A z=1)
    (he : 12=lowDigit A 1+lowDigit A z) :
    A=15 ∧ z=1 := by
  rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega

private theorem last_fixed_fifth
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hreverse : SevenColumn.carry A z=1)
    (he : 15=lowDigit A 1+lowDigit A z) :
    A=17 ∧ z=0 := by
  rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega



private theorem actual_fixed_first_step
    (t L n : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hnbit : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,4,16,3])
    (hfifth : columnSum d L 4=4+n) :
    ∃ e, SameNongrowingFourStep t L d e L [10,4,16,3] [5,2,8,1] ∧
      columnSum e L 4=12 ∧
      DecimalDigits.carry (columnSum e L) (L-4)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-5)=n := by
  obtain ⟨e,K,he,hKL,hw,hcols,hmode,hno⟩ :=
    actual_nongrowing_four_relation t L 10 4 16 3 d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        exact ten_four_sixteen_forward_nongrowing 3 q N hq hN hip)
  subst K
  have hs : wordPrefix (columnSum e L) 4=[5,2,8,1] :=
    ten_four_sixteen_low_nongrowing_source 0 (by decide) (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hmode
  have hsp : wordPrefix q 4=[5,2,8,1] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 5 2 8 1 hsp
  change DecimalDigits.carry q 3=0 at hl3
  change DecimalDigits.carry q 4=0 at hl4
  obtain ⟨hr4bit,hr5bit,hreverse,he3,he4⟩ :=
    nongrowing_last_two_frames q (columnSum d L) L hq (by omega) hmode hcols
  have ho3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change columnSum d L 3=3 at ho3
  rw [ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)=1 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  rw [hr4] at hreverse
  rw [hfifth,hl4] at he4
  obtain ⟨hvalue,hport⟩ := first_fixed_fifth n (q 4) (DecimalDigits.carry q (L-5)) hnbit
    (by have h := hq.2.2.1 4 (by omega); omega) hr5bit hreverse he4
  exact ⟨e,⟨he,rfl,hw,hcols,hmode,hp,hs,hno⟩,hvalue,hr4,hport⟩

private theorem actual_fixed_middle_step
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,2,8,1])
    (hfifth : columnSum d L 4=12) :
    ∃ e, SameNongrowingFourStep t L d e L [5,2,8,1] [2,11,3,10] ∧
      columnSum e L 4=15 ∧
      DecimalDigits.carry (columnSum e L) (L-4)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-5)=1 := by
  obtain ⟨e,K,he,hKL,hw,hcols,hmode,hno⟩ :=
    actual_nongrowing_four_relation t L 5 2 8 1 d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 5 [2,8,1]
          (by decide) (by decide) (five_two_eight_low_growing_impossible 0)
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  have hs : wordPrefix (columnSum e L) 4=[2,11,3,10] :=
    five_two_eight_low_nongrowing_source 0 (by decide) (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hmode
  have hsp : wordPrefix q 4=[2,11,3,10] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 2 11 3 10 hsp
  change DecimalDigits.carry q 3=0 at hl3
  change DecimalDigits.carry q 4=1 at hl4
  obtain ⟨hr4bit,hr5bit,hreverse,he3,he4⟩ :=
    nongrowing_last_two_frames q (columnSum d L) L hq (by omega) hmode hcols
  have ho3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change columnSum d L 3=1 at ho3
  rw [ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)=1 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  rw [hr4] at hreverse
  rw [hfifth,hl4] at he4
  obtain ⟨hvalue,hport⟩ := middle_fixed_fifth (q 4) (DecimalDigits.carry q (L-5))
    (by have h := hq.2.2.1 4 (by omega); omega) hr5bit hreverse he4
  exact ⟨e,⟨he,rfl,hw,hcols,hmode,hp,hs,hno⟩,hvalue,hr4,hport⟩

private theorem actual_fixed_last_step
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,11,3,10])
    (hfifth : columnSum d L 4=15) :
    ∃ e, SameNongrowingFourStep t L d e L [2,11,3,10] [1,5,11,14] ∧
      columnSum e L 4=17 ∧
      DecimalDigits.carry (columnSum e L) (L-4)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-5)=0 := by
  obtain ⟨e,K,he,hKL,hw,hcols,hmode,hno⟩ :=
    actual_nongrowing_four_relation t L 2 11 3 10 d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 2 [11,3,10]
          (by decide) (by decide) (two_eleven_three_low_growing_impossible 0)
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  have hs : wordPrefix (columnSum e L) 4=[1,5,11,14] :=
    two_eleven_three_low_nongrowing_source 0 (by decide) (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hmode
  have hsp : wordPrefix q 4=[1,5,11,14] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 1 5 11 14 hsp
  change DecimalDigits.carry q 3=1 at hl3
  change DecimalDigits.carry q 4=1 at hl4
  obtain ⟨hr4bit,hr5bit,hreverse,he3,he4⟩ :=
    nongrowing_last_two_frames q (columnSum d L) L hq (by omega) hmode hcols
  have ho3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change columnSum d L 3=10 at ho3
  rw [ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)=1 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  rw [hr4] at hreverse
  rw [hfifth,hl4] at he4
  obtain ⟨hvalue,hport⟩ := last_fixed_fifth (q 4) (DecimalDigits.carry q (L-5))
    (by have h := hq.2.2.1 4 (by omega); omega) hr5bit hreverse he4
  exact ⟨e,⟨he,rfl,hw,hcols,hmode,hp,hs,hno⟩,hvalue,hr4,hport⟩


private theorem bit_four_carry (a z : Nat)
    (ha : a<2) (hz : z<2) :
    SevenColumn.carry (4+9*a) z=a := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry]
  <;> omega

private theorem bit_seven_carry (a z : Nat)
    (ha : a<2) (hz : z<2) :
    SevenColumn.carry (7+9*a) z=a := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry]
  <;> omega

private theorem one_five_eleven_fourteen_scalar
    (C b r z : Nat) (hC : C<19) (hb : b<2) (hr : r<2) (hz : z<2)
    (hcarry : SevenColumn.carry C z=r)
    (he : 14=lowDigit C b+lowDigit (7+9*b) r) :
    C=7+9*r ∧ SevenColumn.carry C b=r := by
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hcarry he ⊢
  <;> omega

private theorem one_five_eleven_fourteen_growing_source
    (s : List Nat) (h : OverflowTail [5,11,14] s 10 1 1) :
    ∃ a b r, a<2 ∧ b<2 ∧ r<2 ∧ s=[4+9*a,7+9*b,7+9*r] := by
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
    one_five_eleven_fourteen_scalar C b r z hC hb hr hz hc3 he3
  cases tail3
  refine ⟨a,b,r,ha,hb,hr,?_⟩
  rw [hs0,hs1,hs2,hAeq,hBeq,hCeq]

private theorem one_five_eleven_seventeen_fifth
    (r A s z : Nat) (hr : r<2) (hA : A<19) (hs : s<2) (hz : z<2)
    (hcarry : SevenColumn.carry A z=s)
    (he : 17=lowDigit A r+lowDigit (7+9*r) s) :
    r=0 ∧ A=9 ∧ s=1 ∧ z=1 := by
  rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> rcases (show s=0 ∨ s=1 by omega) with rfl | rfl
  <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hcarry he ⊢
  <;> omega

private theorem fixed_return_width_nine
    (q : Nat → Nat) (K a b : Nat) (hK : 5≤K)
    (hq : Admissible K q)
    (hp : wordPrefix q 5=[10,4+9*a,7+9*b,7,9]) : 9≤K := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  change q 0=10 at h0
  change q 1=4+9*a at h1
  change q 2=7+9*b at h2
  change q 3=7 at h3
  change q 4=9 at h4
  by_cases hlarge : 9≤K
  · exact hlarge
  · have hr := hq.2.2.2.1 4 (by omega)
    rcases (show K=5 ∨ K=6 ∨ K=7 ∨ K=8 by omega) with rfl | rfl | rfl | rfl
    · change q 4=q 0 at hr
      omega
    · change q 4=q 1 at hr
      omega
    · change q 4=q 2 at hr
      omega
    · change q 4=q 3 at hr
      omega


def FixedLowGrowingSource (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K a b, Canonical (orbit 196 (t-1)) e K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ a=0 ∧
    wordPrefix (columnSum e K) 5=[10,4+9*a,7+9*b,7,9] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=0 ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=0 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1

private theorem actual_fixed_low_growing_source
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,5,11,14])
    (hfifth : columnSum d L 4=17) :
    FixedLowGrowingSource t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hp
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
  have hK : 5≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨hq0,htail⟩ := growing_four_frame 1 5 11 14
    (by decide) (by decide) q K hq (by omega) hg hip
  obtain ⟨a,b,r,ha,hb,hr,hseg⟩ :=
    one_five_eleven_fourteen_growing_source (segment q 1 3) htail
  have hq1 := congrArg (fun xs : List Nat => xs.getD 0 0) hseg
  have hq2 := congrArg (fun xs : List Nat => xs.getD 1 0) hseg
  have hq3 := congrArg (fun xs : List Nat => xs.getD 2 0) hseg
  change q 1=4+9*a at hq1
  change q 2=7+9*b at hq2
  change q 3=7+9*r at hq3
  have hsp : wordPrefix q 4=[10,4+9*a,7+9*b,7+9*r] := by
    rw [prefix_four,hq0,hq1,hq2,hq3]
  have hl1 : DecimalDigits.carry q 1=1 := by
    change SevenColumn.carry (q 0) 0=1
    rw [hq0]
    rfl
  have hl2 : DecimalDigits.carry q 2=a := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=a
    rw [hq1,hl1]
    exact bit_four_carry a 1 ha (by decide)
  have hl3 : DecimalDigits.carry q 3=b := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=b
    rw [hq2,hl2]
    exact bit_seven_carry b a hb ha
  have hl4 : DecimalDigits.carry q 4=r := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=r
    rw [hq3,hl3]
    exact bit_seven_carry r b hr hb
  have hr2bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-2) (by omega)
  have hr3bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-3) (by omega)
  have hr4bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q K hq.2.2.1 (K-5) (by omega)
  have hreverse1 := reverse_frame q K 1 hq (by omega)
  change SevenColumn.carry (q 1) (DecimalDigits.carry q (K-2))=
    DecimalDigits.carry q (K-1) at hreverse1
  rw [hq1] at hreverse1
  have hr1 : DecimalDigits.carry q (K-1)=a :=
    hreverse1.symm.trans (bit_four_carry a _ ha (by omega))
  have hreverse2 := reverse_frame q K 2 hq (by omega)
  change SevenColumn.carry (q 2) (DecimalDigits.carry q (K-3))=
    DecimalDigits.carry q (K-2) at hreverse2
  rw [hq2] at hreverse2
  have hr2 : DecimalDigits.carry q (K-2)=b :=
    hreverse2.symm.trans (bit_seven_carry b _ hb (by omega))
  have hreverse3 := reverse_frame q K 3 hq (by omega)
  change SevenColumn.carry (q 3) (DecimalDigits.carry q (K-4))=
    DecimalDigits.carry q (K-3) at hreverse3
  rw [hq3] at hreverse3
  have hr3 : DecimalDigits.carry q (K-3)=r :=
    hreverse3.symm.trans (bit_seven_carry r _ hr (by omega))
  have hreverse4 := reverse_frame q K 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (K-5))=
    DecimalDigits.carry q (K-4) at hreverse4
  have he4 := growing_emission q K 4 hq (by omega) (by decide) hg
  change nextColumns q K 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 3) (DecimalDigits.carry q (K-4)) at he4
  rw [hcols 4 (by omega),hfifth,hl4,hq3] at he4
  obtain ⟨hrzero,hq4,hr4,hr5⟩ := one_five_eleven_seventeen_fifth
    r (q 4) (DecimalDigits.carry q (K-4)) (DecimalDigits.carry q (K-5))
    hr (by have h := hq.2.2.1 4 (by omega); omega)
    (by omega) (by omega) hreverse4 he4
  have hl5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hq4,hl4,hrzero]
    rfl
  have hs5 : wordPrefix q 5=[10,4+9*a,7+9*b,7,9] := by
    have h := congrArg (fun xs : List Nat => xs++[q 4]) hsp
    change wordPrefix q 5=[10,4+9*a,7+9*b,7+9*r,q 4] at h
    simpa only [hrzero,hq4,Nat.mul_zero,Nat.add_zero] using h
  have haZero : a=0 := by
    rcases (show a=0 ∨ a=1 by omega) with h | h
    · exact h
    · exact (actual_ten_thirteen_seven_impossible
        (t-1) K b e (by omega) hb he
        (by simpa only [h,hrzero,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hsp)).elim
  have hK9 := fixed_return_width_nine q K a b hK hq hs5
  exact ⟨e,K,a,b,he,hK9,hKL,hw,hcols,hg,ha,hb,haZero,hs5,
    hl1,hl2,hl3,hl4.trans hrzero,hl5,hr1,hr2,hr3.trans hrzero,hr4,hr5⟩


def FixedLowReturnHistory (t L n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 6≤L ∧ n<2 ∧
  wordPrefix (columnSum d L) 5=[10,4,16,3,4+n] ∧
  4≤t ∧ ∃ p q u,
    SameNongrowingFourStep t L d p L [10,4,16,3] [5,2,8,1] ∧
    SameNongrowingFourStep (t-1) L p q L [5,2,8,1] [2,11,3,10] ∧
    SameNongrowingFourStep (t-1-1) L q u L [2,11,3,10] [1,5,11,14] ∧
    columnSum p L 4=12 ∧
    DecimalDigits.carry (columnSum p L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum p L) (L-5)=n ∧
    columnSum q L 4=15 ∧
    DecimalDigits.carry (columnSum q L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum q L) (L-5)=1 ∧
    columnSum u L 4=17 ∧
    DecimalDigits.carry (columnSum u L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum u L) (L-5)=0 ∧
    FixedLowGrowingSource (t-1-1-1) L u

theorem actual_ten_four_sixteen_fixed_return
    (t L n : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hn : n<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[10,4,16,3,4+n]) :
    FixedLowReturnHistory t L n d := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  change columnSum d L 0=10 at h0
  change columnSum d L 1=4 at h1
  change columnSum d L 2=16 at h2
  change columnSum d L 3=3 at h3
  change columnSum d L 4=4+n at h4
  have hp4 : wordPrefix (columnSum d L) 4=[10,4,16,3] := by
    rw [prefix_four,h0,h1,h2,h3]
  obtain ⟨p,hpstep,hp4val,hpr4,hpr5⟩ :=
    actual_fixed_first_step t L n d hL hn hd hp4 h4
  have hpp : wordPrefix (columnSum p L) 4=[5,2,8,1] :=
    hpstep.2.2.2.2.2.2.1
  obtain ⟨q,hqstep,hq4val,hqr4,hqr5⟩ :=
    actual_fixed_middle_step (t-1) L p hL hpstep.1 hpp hp4val
  have hqp : wordPrefix (columnSum q L) 4=[2,11,3,10] :=
    hqstep.2.2.2.2.2.2.1
  obtain ⟨u,hustep,hu4val,hur4,hur5⟩ :=
    actual_fixed_last_step (t-1-1) L q hL hqstep.1 hqp hq4val
  have hup : wordPrefix (columnSum u L) 4=[1,5,11,14] :=
    hustep.2.2.2.2.2.2.1
  have hsource := actual_fixed_low_growing_source
    (t-1-1-1) L u hL hustep.1 hup hu4val
  have htime := actual_width_four_positive
    (t-1-1-1) L u (by omega) hustep.1
  exact ⟨hd,hL,hn,hp,by omega,p,q,u,hpstep,hqstep,hustep,
    hp4val,hpr4,hpr5,hq4val,hqr4,hqr5,hu4val,hur4,hur5,hsource⟩


def BOneNongrowingUpperFixedReturn
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperLowFourth t L j c n d ∧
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
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0 ∧ b+r≤1 ∧ (b=1 → c=0 ∧ s=0) ∧
    (b=1 → FixedLowReturnHistory (t-1) K n e)

private theorem refine_nongrowing_upper_fixed_return
    (t L j c n : Nat) (d : Nat → Nat) (hn : n<2)
    (old : BOneNongrowingUpperLowFourth t L j c n d) :
    BOneNongrowingUpperFixedReturn t L j c n d := by
  have oldCopy := old.2
  obtain ⟨e,K,a,b,r,s,z,he,hK6,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero,hbr,hcs⟩ := oldCopy
  have hfixed : b=1 → FixedLowReturnHistory (t-1) K n e := by
    intro hbOne
    obtain ⟨hcZero,hsZero⟩ := hcs hbOne
    have hrZero : r=0 := by omega
    have hpFixed : wordPrefix (columnSum e K) 5=[10,4,16,3,4+n] := by
      simpa only [haZero,hbOne,hcZero,hrZero,hsZero,
        Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.add_zero] using hp
    exact actual_ten_four_sixteen_fixed_return (t-1) K n e hK6 hn he hpFixed
  exact ⟨old,e,K,a,b,r,s,z,he,hK6,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero,hbr,hcs,hfixed⟩

def BOneNongrowingFixedReturnEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingLowFourthEarlierHistory t L j c n d ∧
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
    BOneNongrowingUpperFixedReturn (t-2) L j c n f

private theorem refine_nongrowing_fixed_return_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingLowFourthEarlierHistory t L j c n d) :
    BOneNongrowingFixedReturnEarlierHistory t L j c n d := by
  have oldCopy := old.2
  obtain ⟨hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hupper⟩ := oldCopy
  have hnew := refine_nongrowing_upper_fixed_return (t-2) L j c n f hn hupper
  exact ⟨old,hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hnew⟩

def BOneFixedReturnHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneLowFourthHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingFixedReturnEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_fixed_return_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneLowFourthHistory t L j c n d) :
    BOneFixedReturnHistory t L j c n d := by
  have oldCopy := old.2
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := oldCopy
  refine ⟨old,e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,
      refine_nongrowing_fixed_return_earlier (t-1) K j c n e hearlier⟩
  · exact Or.inr hg

theorem bone_fixed_return_preserves_low_fourth
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFixedReturnHistory t L j c n d) :
    BOneLowFourthHistory t L j c n d := history.1



end Actual196C2BOneNongrowingFixedReturn

#print axioms Actual196C2BOneNongrowingFixedReturn.actual_ten_four_sixteen_fixed_return
#print axioms Actual196C2BOneNongrowingFixedReturn.refine_bone_fixed_return_history
#print axioms Actual196C2BOneNongrowingFixedReturn.bone_fixed_return_preserves_low_fourth
