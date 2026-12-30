import P196.Actual196C2BOneNongrowingSecondPort

/-!
The same second-port-one low-fourth source forces its original fourth
bit and fifth carry to zero. All three nongrowing links retain their
canonical predecessors and complete maps. The other terminal bit and
the separate original growing ancestry remain. Native verification
has not started.
-/
namespace Actual196C2BOneNongrowingLowFourth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneNongrowingEarlier
open Actual196C2BOneNongrowingFirstPort
open Actual196C2BOneNongrowingSecondPort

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

private theorem first_low_fifth_bounds
    (j c n s A z : Nat) (hj : j<2) (_hc : c<2)
    (hn : n<2) (hs : s<2) (hA : A<19) (hz : z<2)
    (hreverse : SevenColumn.carry A z+c=1)
    (he : 4+c+n+c*j*n+9*s=lowDigit A 0+lowDigit A z) :
    (c=1 → A≤8) ∧ (c=0 → s=1 → 16≤A) := by
  constructor
  · intro hc1
    subst c
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    <;> rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
    <;> rcases (show s=0 ∨ s=1 by omega) with rfl | rfl
    <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
    <;> omega
  · intro hc0 hs1
    subst c
    subst s
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.zero_mul,Nat.zero_add,Nat.mul_zero] at hreverse he ⊢
    <;> omega

private theorem middle_low_fifth_bounds
    (c s A z Y : Nat) (hA : A<19) (hz : z<2)
    (hreverse : SevenColumn.carry A z+c=1)
    (he : Y=lowDigit A 1+lowDigit A z)
    (hY : (c=1 → Y≤8) ∧ (c=0 → s=1 → 16≤Y)) :
    (c=1 → A≤3) ∧ (c=0 → s=1 → 17≤A) := by
  constructor
  · intro hc1
    have hsmall := hY.1 hc1
    subst c
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
    <;> omega
  · intro hc0 hs1
    have hlarge := hY.2 hc0 hs1
    subst c
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
    <;> omega

private theorem last_low_fifth_bounds
    (c s A z E : Nat) (hA : A<19) (hz : z<2)
    (hreverse : SevenColumn.carry A z+c=1)
    (he : E=lowDigit A 1+lowDigit A z)
    (hE : (c=1 → E≤3) ∧ (c=0 → s=1 → 17≤E)) :
    (c=1 → A≤1) ∧ (c=0 → s=1 → 18≤A) := by
  constructor
  · intro hc1
    have hsmall := hE.1 hc1
    subst c
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
    <;> omega
  · intro hc0 hs1
    have hlarge := hE.2 hc0 hs1
    subst c
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
    <;> omega

private theorem fourteen_fifteen_delayed_fifth_bounds
    (c A b r z : Nat) (hc : c<2) (hA : A<19)
    (hb : b<2) (hr : r<2) (hz : z<2)
    (hreverse : SevenColumn.carry A z=r)
    (he : 14+c=lowDigit A b+lowDigit (7+9*b) r) :
    (c=1 → 7≤lowDigit A z) ∧ (c=0 → lowDigit A z≤8) := by
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  <;> rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega

private theorem one_five_eleven_low_growing_fifth
    (c V : Nat) (hc : c<2) (s : List Nat)
    (h : OverflowTail [5,11,14+c,V] s 10 1 1) :
    (c=1 → 7≤V) ∧ (c=0 → V≤17) := by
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
  have hdelay := fourteen_fifteen_delayed_fifth_bounds c C r z m
    hc hC hr hz hm hy3 he2
  rw [hAlow,hBlow] at he3
  have hlow : lowDigit D (SevenColumn.carry C r)<10 := by
    exact Nat.mod_lt _ (by decide)
  constructor
  · intro hc1
    have hd := hdelay.1 hc1
    omega
  · intro hc0
    have hd := hdelay.2 hc0
    omega

private theorem actual_ten_four_sixteen_low_step
    (t L j c n s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hj : j<2) (hc : c<2) (hnbit : n<2) (hsbit : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,4,16,3+c])
    (hfifth : columnSum d L 4=4+c+n+c*j*n+9*s) :
    ∃ e, SameNongrowingFourStep t L d e L
        [10,4,16,3+c] [5,2,8,1+c] ∧
      (c=1 → columnSum e L 4≤8) ∧
      (c=0 → s=1 → 16≤columnSum e L 4) := by
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 10 4 16 (3+c) d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        exact ten_four_sixteen_forward_nongrowing (3+c) q N hq hN hip)
  subst K
  have hs := ten_four_sixteen_low_nongrowing_source
    c hc (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[5,2,8,1+c] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 5 2 8 (1+c) hsp
  change DecimalDigits.carry q 3=0 at hl3
  have hl4zero : DecimalDigits.carry q 4=0 := by
    simp only [SevenColumn.carry] at hl4
    omega
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=3+c at ho3
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)+c=1 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  have hreverse' : SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))+c=1 := by
    rw [hreverse]
    exact hr4
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),hfifth,hl4zero] at he4
  have hbounds := first_low_fifth_bounds
    j c n s (q 4) (DecimalDigits.carry q (L-5))
    hj hc hnbit hsbit (by have hb := hq.2.2.1 4 (by omega); omega) (by omega) hreverse' he4
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp,hs,hno⟩,hbounds⟩

private theorem actual_five_two_eight_low_step
    (t L c s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hc : c<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,2,8,1+c])
    (hfifth : (c=1 → columnSum d L 4≤8) ∧
      (c=0 → s=1 → 16≤columnSum d L 4)) :
    ∃ e, SameNongrowingFourStep t L d e L
        [5,2,8,1+c] [2,11,3,10+c] ∧
      (c=1 → columnSum e L 4≤3) ∧
      (c=0 → s=1 → 17≤columnSum e L 4) := by
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 5 2 8 (1+c) d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 5 [2,8,1+c]
          (by decide) (by decide) (five_two_eight_low_growing_impossible c)
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  have hs := five_two_eight_low_nongrowing_source
    c hc (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[2,11,3,10+c] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 2 11 3 (10+c) hsp
  change DecimalDigits.carry q 3=0 at hl3
  have hl4one : DecimalDigits.carry q 4=1 := by
    simp only [SevenColumn.carry] at hl4
    omega
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=1+c at ho3
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)+c=1 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  have hreverse' : SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))+c=1 := by
    rw [hreverse]
    exact hr4
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),hl4one] at he4
  have hbounds := middle_low_fifth_bounds
    c s (q 4) (DecimalDigits.carry q (L-5)) (columnSum d L 4)
    (by have hb := hq.2.2.1 4 (by omega); omega) (by omega) hreverse' he4 hfifth
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp,hs,hno⟩,hbounds⟩

private theorem actual_two_eleven_three_low_step
    (t L c s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hc : c<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,11,3,10+c])
    (hfifth : (c=1 → columnSum d L 4≤3) ∧
      (c=0 → s=1 → 17≤columnSum d L 4)) :
    ∃ e, SameNongrowingFourStep t L d e L
        [2,11,3,10+c] [1,5,11,14+c] ∧
      (c=1 → columnSum e L 4≤1) ∧
      (c=0 → s=1 → 18≤columnSum e L 4) := by
  obtain ⟨e,K,he,hKL,hw,hcols,hn,hno⟩ :=
    actual_nongrowing_four_relation t L 2 11 3 (10+c) d
      (by omega) hd hp
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 2 [11,3,10+c]
          (by decide) (by decide) (two_eleven_three_low_growing_impossible c)
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  have hs := two_eleven_three_low_nongrowing_source
    c hc (wordPrefix (columnSum e L) 4) hno
  let q := columnSum e L
  have hq : Admissible L q := canonical_admissible _ _ _ he
  change ∀ i, i<L → nextColumns q L i=columnSum d L i at hcols
  change DecimalDigits.carry q L=0 at hn
  have hsp : wordPrefix q 4=[1,5,11,14+c] := hs
  obtain ⟨_hq2,hq3,hl3,hl4⟩ := prefix_four_frame q 1 5 11 (14+c) hsp
  change DecimalDigits.carry q 3=1 at hl3
  have hl4one : DecimalDigits.carry q 4=1 := by
    simp only [SevenColumn.carry] at hl4
    omega
  have ho3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 3=10+c at ho3
  have hr4bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-4) (by omega)
  have hr5bit := DecimalDigits.carry_bounded q L hq.2.2.1 (L-5) (by omega)
  have he3 := nongrowing_emission q L 3 hq (by omega) hn
  change nextColumns q L 3=lowDigit (q 3) (DecimalDigits.carry q 3)+
    lowDigit (q 3) (DecimalDigits.carry q (L-4)) at he3
  rw [hcols 3 (by omega),ho3,hq3,hl3] at he3
  have hr4 : DecimalDigits.carry q (L-4)+c=1 := by
    simp only [SevenColumn.lowDigit] at he3
    omega
  have hreverse := reverse_frame q L 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))=
    DecimalDigits.carry q (L-4) at hreverse
  have hreverse' : SevenColumn.carry (q 4) (DecimalDigits.carry q (L-5))+c=1 := by
    rw [hreverse]
    exact hr4
  have he4 := nongrowing_emission q L 4 hq (by omega) hn
  change nextColumns q L 4=lowDigit (q 4) (DecimalDigits.carry q 4)+
    lowDigit (q 4) (DecimalDigits.carry q (L-5)) at he4
  rw [hcols 4 (by omega),hl4one] at he4
  have hbounds := last_low_fifth_bounds
    c s (q 4) (DecimalDigits.carry q (L-5)) (columnSum d L 4)
    (by have hb := hq.2.2.1 4 (by omega); omega) (by omega) hreverse' he4 hfifth
  exact ⟨e,⟨he,rfl,hw,hcols,hn,hp,hs,hno⟩,hbounds⟩

private theorem actual_one_five_eleven_low_fifth_bounds
    (t L c : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,5,11,14+c]) :
    (c=1 → 7≤columnSum d L 4) ∧ (c=0 → columnSum d L 4≤17) := by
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
  obtain ⟨hq0,_htail⟩ := growing_four_frame 1 5 11 (14+c)
    (by decide) (by decide) q K hq (by omega) hg hip
  have hl1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [hq0]
  have h1 := congrArg (fun p : List Nat => p.getD 1 0) hp
  have h2 := congrArg (fun p : List Nat => p.getD 2 0) hp
  have h3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  change columnSum d L 1=5 at h1
  change columnSum d L 2=11 at h2
  change columnSum d L 3=14+c at h3
  have htail := actual_overflowTail q K 1 4 hq
    (by decide) (by omega) hg
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,hg] at htail
  change OverflowTail
    [nextColumns q K 1,nextColumns q K 2,nextColumns q K 3,nextColumns q K 4]
    (segment q 1 4) (q 0) (DecimalDigits.carry q 1) 1 at htail
  rw [hq0,hl1,hcols 1 (by omega),hcols 2 (by omega),
    hcols 3 (by omega),hcols 4 (by omega),h1,h2,h3] at htail
  exact one_five_eleven_low_growing_fifth
    c (columnSum d L 4) hc (segment q 1 4) htail

theorem actual_ten_four_sixteen_low_fourth_fifth_restriction
    (t L j c n s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hj : j<2) (hc : c<2) (hn : n<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=
      [10,4,16,3+c,4+c+n+c*j*n+9*s]) : c=0 ∧ s=0 := by
  have hp4 : wordPrefix (columnSum d L) 4=[10,4,16,3+c] := by
    have h := congrArg (fun p : List Nat => p.take 4) hp
    change wordPrefix (columnSum d L) 4=[10,4,16,3+c] at h
    exact h
  have hfifth := congrArg (fun p : List Nat => p.getD 4 0) hp
  change columnSum d L 4=4+c+n+c*j*n+9*s at hfifth
  obtain ⟨e,he,hE⟩ := actual_ten_four_sixteen_low_step
    t L j c n s d hL hj hc hn hs hd hp4 hfifth
  obtain ⟨f,hf,hF⟩ := actual_five_two_eight_low_step
    (t-1) L c s e hL hc he.1 he.2.2.2.2.2.2.1 hE
  obtain ⟨g,hg,hG⟩ := actual_two_eleven_three_low_step
    (t-1-1) L c s f hL hc hf.1 hf.2.2.2.2.2.2.1 hF
  have hlast := actual_one_five_eleven_low_fifth_bounds
    (t-1-1-1) L c g hL hc hg.1 hg.2.2.2.2.2.2.1
  have hc0 : c=0 := by
    by_cases hzero : c=0
    · exact hzero
    · have hc1 : c=1 := by omega
      have hsmall := hG.1 hc1
      have hlarge := hlast.1 hc1
      omega
  have hs0 : s=0 := by
    by_cases hzero : s=0
    · exact hzero
    · have hs1 : s=1 := by omega
      have hlarge := hG.2 hc0 hs1
      have hsmall := hlast.2 hc0
      omega
  exact ⟨hc0,hs0⟩

def BOneNongrowingUpperLowFourth
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperSecondPort t L j c n d ∧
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
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0 ∧ b+r≤1 ∧ (b=1 → c=0 ∧ s=0)

private theorem refine_nongrowing_upper_low_fourth
    (t L j c n : Nat) (d : Nat → Nat)
    (hj : j<2) (hc : c<2) (hn : n<2)
    (old : BOneNongrowingUpperSecondPort t L j c n d) :
    BOneNongrowingUpperLowFourth t L j c n d := by
  have oldCopy := old.2
  obtain ⟨e,K,a,b,r,s,z,he,hK6,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero,hbr⟩ := oldCopy
  have hcs : b=1 → c=0 ∧ s=0 := by
    intro hbOne
    have hrZero : r=0 := by omega
    have hsecond : 4+9*a=4 := by omega
    have hthird : 7+9*b=16 := by omega
    have hfourth : 3+c+9*r=3+c := by omega
    have hpLow : wordPrefix (columnSum e K) 5=
        [10,4,16,3+c,4+c+n+c*j*n+9*s] := by
      simpa only [hsecond,hthird,hfourth] using hp
    exact actual_ten_four_sixteen_low_fourth_fifth_restriction
      (t-1) K j c n s e hK6 hj hc hn hs he hpLow
  exact ⟨old,e,K,a,b,r,s,z,he,hK6,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero,hbr,hcs⟩

def BOneNongrowingLowFourthEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingSecondPortEarlierHistory t L j c n d ∧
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
    BOneNongrowingUpperLowFourth (t-2) L j c n f

private theorem refine_nongrowing_low_fourth_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingSecondPortEarlierHistory t L j c n d) :
    BOneNongrowingLowFourthEarlierHistory t L j c n d := by
  have oldCopy := old.2
  obtain ⟨hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hupper⟩ := oldCopy
  have hnew := refine_nongrowing_upper_low_fourth (t-2) L j c n f
    hj hc hn hupper
  exact ⟨old,hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hnew⟩

def BOneLowFourthHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneSecondPortHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingLowFourthEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_low_fourth_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneSecondPortHistory t L j c n d) :
    BOneLowFourthHistory t L j c n d := by
  have oldCopy := old.2
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := oldCopy
  refine ⟨old,e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,
      refine_nongrowing_low_fourth_earlier (t-1) K j c n e hearlier⟩
  · exact Or.inr hg

theorem bone_low_fourth_preserves_second_port
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneLowFourthHistory t L j c n d) :
    BOneSecondPortHistory t L j c n d := history.1

#print axioms actual_ten_four_sixteen_low_fourth_fifth_restriction
#print axioms refine_bone_low_fourth_history
#print axioms bone_low_fourth_preserves_second_port

end Actual196C2BOneNongrowingLowFourth
