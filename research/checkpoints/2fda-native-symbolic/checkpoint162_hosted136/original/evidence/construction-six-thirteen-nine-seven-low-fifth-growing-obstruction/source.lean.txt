import P196.Actual196SixThirteenNineSevenModeGuards

/-!
A fifth-column restriction on the SAME actual growing predecessor of
[6,13,9,7,u]. The original actual predecessor and all word maps are retained.
The first-four balance utilities are imported from their exact providers.
The small prefix/view helpers follow the existing ZeroReturnStructure pattern.
No inverse enumeration, trajectory computation or whole-branch closure is used.
-/
namespace Actual196SixThirteenNineSevenLowFifthGrowingObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196SixThirteenNineSevenModeGuards

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5=[q 0,q 1,q 2,q 3,q 4] := by
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem growing_five_frame
    (v a b c d : Nat) (hv1 : 1≤v) (hv9 : v≤9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 5=[v,a,b,c,d]) :
    q 0=v+9 ∧ OverflowTail [a,b,c,d] (segment q 1 4) (v+9) 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[v,a,b,c] at hp4
  have hzero := (growing_four_frame v a b c hv1 hv9 q K ha
    (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4=[a,b,c,d] at hrest
  have hlow : SevenColumn.carry (v+9) 0=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hrest,hzero,hlow] at htail
  exact ⟨hzero,htail⟩

private theorem overflow_four_view
    (v w x y prev : Nat) (s : List Nat)
    (h : OverflowTail [v,w,x,y] s prev 1 1) :
    ∃ A B C D p q r z n, s=[A,B,C,D] ∧
      A<19 ∧ B<19 ∧ C<19 ∧ D<19 ∧
      p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ n<2 ∧
      SevenColumn.carry prev p=1 ∧
      v=SevenColumn.lowDigit A 1+SevenColumn.lowDigit prev p ∧
      SevenColumn.carry A q=p ∧
      w=SevenColumn.lowDigit B (SevenColumn.carry A 1)+SevenColumn.lowDigit A q ∧
      SevenColumn.carry B r=q ∧
      x=SevenColumn.lowDigit C (SevenColumn.carry B (SevenColumn.carry A 1))+
        SevenColumn.lowDigit B r ∧
      SevenColumn.carry C z=r ∧
      y=SevenColumn.lowDigit D
        (SevenColumn.carry C (SevenColumn.carry B (SevenColumn.carry A 1)))+
        SevenColumn.lowDigit C z ∧
      SevenColumn.carry D n=z := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨n,hn,hy4⟩ := tail3.outer_carry
  cases tail3
  exact ⟨A,B,C,D,p,q,r,z,n,by rw [hs0,hs1,hs2,hs3],
    hA,hB,hC,hD,hp,hq,hr,hz,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3,hy4⟩

private theorem thirteen_nine_seven_source
    (u : Nat) (s : List Nat) (h : OverflowTail [13,9,7,u] s 15 1 1) :
    ∃ p q r z n D, p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ n<2 ∧ D<19 ∧
      s=[7+9*p,2+9*q,5+9*r,D] ∧
      SevenColumn.carry (5+9*r) z=r ∧
      u=SevenColumn.lowDigit D r+SevenColumn.lowDigit (5+9*r) z ∧
      SevenColumn.carry D n=z := by
  obtain ⟨A,B,C,D,p,q,r,z,n,hs,hA,hB,hC,hD,hp,hq,hr,hz,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3,hy4⟩ :=
    overflow_four_view 13 9 7 u 15 s h
  obtain ⟨hAvalue,hAlow⟩ := growing_source_balance 6 7 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 hy1
  rw [hAlow,hAvalue] at hv1
  rw [hAvalue] at hy1
  obtain ⟨hBvalue,hBlow⟩ := growing_source_balance 7 2 p B q r
    (by decide) (by decide) hp hB hq hr hy1 hv1 hy2
  rw [hAlow,hBlow,hBvalue] at hv2
  rw [hBvalue] at hy2
  obtain ⟨hCvalue,hClow⟩ := growing_source_balance 2 5 q C r z
    (by decide) (by decide) hq hC hr hz hy2 hv2 hy3
  rw [hAlow,hBlow,hClow,hCvalue] at hv3
  rw [hCvalue] at hy3
  exact ⟨p,q,r,z,n,D,hp,hq,hr,hz,hn,hD,
    by simpa only [hAvalue,hBvalue,hCvalue] using hs,hy3,hv3,hy4⟩

private theorem two_bit_nongrowing_source
    (q A z : Nat) (hq : q<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 2+9*q=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=10+5*q ∧ z=1-q ∧ SevenColumn.carry A 1=1 := by
  have hqcases : q=0 ∨ q=1 := by omega
  obtain ⟨hvalue,hport,hlow⟩ := nongrowing_inverse_unique (2+9*q) A 1 1 z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  rcases hqcases with rfl | rfl <;> simpa using And.intro hvalue (And.intro hport hlow)

private theorem five_bit_nongrowing_source
    (q r A z : Nat) (hq : q<2) (hr : r<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1-q)
    (he : 5+9*r=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=2+4*r+10*(1-q) ∧ z=r ∧ SevenColumn.carry A 1=1-q := by
  have hqcases : q=0 ∨ q=1 := by omega
  have hrcases : r=0 ∨ r=1 := by omega
  obtain ⟨hvalue,hport,hlow⟩ := nongrowing_inverse_unique (5+9*r) A 1 (1-q) z
    (by omega) (by omega) (by omega) hA (by decide) hz hy he
  rcases hqcases with rfl | rfl <;>
    rcases hrcases with rfl | rfl <;>
    simpa using And.intro hvalue (And.intro hport hlow)

private theorem fifteen_seven_nongrowing_source
    (q r D : Nat) (s : List Nat) (hq : q<2) (hr : r<2)
    (h : NoOverflow [15,7,2+9*q,5+9*r,D] s 0 0) :
    ∃ A z, A<19 ∧ z<2 ∧ s=[7,13,10+5*q,2+4*r+10*(1-q),A] ∧
      SevenColumn.carry A z=r ∧
      D=SevenColumn.lowDigit A (1-q)+SevenColumn.lowDigit A z := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ := nongrowing_inverse_unique 15 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha07 : a0=7 := by simpa using hfirst
  have hz01 : z0=1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha113 : a1=13 := by simpa using hsecond
  have hz11 : z1=1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hthird,hport2,hlow2⟩ :=
    two_bit_nongrowing_source q a2 z2 hq ha2 hz2 hy2 he2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hfourth,hport3,hlow3⟩ :=
    five_bit_nongrowing_source q r a3 z3 hq hr ha3 hz3 hy3 he3
  rw [hlow3,hport3] at tail3
  obtain ⟨A,z,_s5,hs4,hA,hz,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  rw [hs1,hs2,hs3,hs4] at hs0
  exact ⟨A,z,hA,hz,
    by simpa only [ha07,ha113,hthird,hfourth] using hs0,hy4,he4⟩

private theorem fifteen_delayed_lower
    (p B z r : Nat) (hp : p<2) (hB : B<19) (hz : z<2) (hr : r<2)
    (he : 15=SevenColumn.lowDigit B p+SevenColumn.lowDigit (6+9*p) z)
    (hy : SevenColumn.carry B r=z) :
    8≤SevenColumn.lowDigit B r := by
  have _hB_preserved := hB
  have hpc : p=0 ∨ p=1 := by omega
  have hzc : z=0 ∨ z=1 := by omega
  rcases hpc with rfl|rfl <;>
    rcases hzc with rfl|rfl <;>
    simp_all [SevenColumn.carry,SevenColumn.lowDigit] <;> omega

private theorem seven_thirteen_fifth_lower
    (q r A : Nat) (s : List Nat) (hq : q<2) (hr : r<2)
    (h : OverflowTail [13,10+5*q,2+4*r+10*(1-q),A] s 16 1 1) :
    q=0 ∧ r=0 ∧ 7≤A := by
  obtain ⟨B,C,D,E,p,u,z,n,k,_hs,hB,hC,hD,_hE,hp,hu,hz,hn,_hk,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3,_hy4⟩ :=
    overflow_four_view 13 (10+5*q) (2+4*r+10*(1-q)) A 16 s h
  obtain ⟨hBvalue,hBlow⟩ := growing_source_balance 7 6 1 B p u
    (by decide) (by decide) (by decide) hB hp hu hy0 hv0 hy1
  rw [hBlow,hBvalue] at hv1
  rw [hBvalue] at hy1
  have hqcases : q=0 ∨ q=1 := by omega
  rcases hqcases with rfl | rfl
  · obtain ⟨hCvalue,hClow⟩ := growing_source_balance 6 4 p C u z
      (by decide) (by decide) hp hC hu hz hy1 (by simpa using hv1) hy2
    rw [hBlow,hClow,hCvalue] at hv2
    rw [hCvalue] at hy2
    have hbound := growing_output_bounds 4 u (2+4*r+10*(1-0)) D z hu hz hy2 hv2
    have hr0 : r=0 := by omega
    subst r
    obtain ⟨hDvalue,hDlow⟩ := growing_source_balance 4 8 u D z n
      (by decide) (by decide) hu hD hz hn hy2 (by simpa using hv2) hy3
    rw [hBlow,hClow,hDlow,hDvalue] at hv3
    rw [hDvalue] at hy3
    have hlast := growing_output_bounds 8 z A E n hz hn hy3 hv3
    exact ⟨rfl,rfl,by omega⟩
  · have hdelayed := fifteen_delayed_lower p C u z hp hC hu hz
      (by simpa using hv1) hy2
    have hsmall : 2+4*r+10*(1-1)≤6 := by omega
    omega

private theorem low_fifth_forces_small_delayed
    (A D u z n b : Nat)
    (hA : A<19) (hD : D<19) (hu : u≤10)
    (hz : z<2) (hn : n<2) (hb : b<2)
    (hAz : SevenColumn.carry A z=0)
    (hDnext : SevenColumn.carry D n=b)
    (hDvalue : D=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z)
    (huvalue : u=SevenColumn.lowDigit D 0+SevenColumn.lowDigit 5 b) :
    A≤6 := by
  have _bounds_preserved := And.intro hA hD
  have _ports_preserved : z<2 ∧ n<2 ∧ b<2 := ⟨hz,hn,hb⟩
  have hAz10 : A+z<10 := by
    unfold SevenColumn.carry at hAz
    omega
  have hA9 : A≤9 := by omega
  have hb10 : 5+b<10 := by omega
  have hfive : SevenColumn.lowDigit 5 b=5+b :=
    Nat.mod_eq_of_lt hb10
  by_cases h9 : A=9
  · have hz0 : z=0 := by omega
    have hD9 : D=9 := by
      simpa [h9,hz0,SevenColumn.lowDigit] using hDvalue
    rw [hD9,hfive] at huvalue
    simp [SevenColumn.lowDigit] at huvalue
    omega
  · have hA8 : A≤8 := by omega
    have hA1 : A+1<10 := by omega
    have hlow : SevenColumn.lowDigit A 1=A+1 :=
      Nat.mod_eq_of_lt hA1
    have hreverse : SevenColumn.lowDigit A z=A+z :=
      Nat.mod_eq_of_lt hAz10
    rw [hlow,hreverse] at hDvalue
    by_cases hsmall : A≤6
    · exact hsmall
    · have hA7 : 7≤A := by omega
      have hD15 : 15≤D := by omega
      have hb1 : b=1 := by
        unfold SevenColumn.carry at hDnext
        omega
      have hDlow : SevenColumn.lowDigit D 0=D-10 := by
        unfold SevenColumn.lowDigit
        omega
      rw [hDlow,hfive,hb1] at huvalue
      omega

private theorem six_thirteen_nine_seven_width
    (t L u : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,13,9,7,u]) : 7≤L := by
  let y := columnSum d L
  have ha : Admissible L y := canonical_admissible _ _ _ hd
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change y 1=13 at h1
  change y 2=9 at h2
  change y 3=7 at h3
  have hcases : L=5 ∨ L=6 ∨ 7≤L := by omega
  rcases hcases with h5 | h6 | h7
  · have hi : L-1-1=3 := by omega
    have hs : y 1=y 3 := by
      simpa only [hi] using ha.2.2.2.1 1 (by omega)
    omega
  · have hi : L-1-2=3 := by omega
    have hs : y 2=y 3 := by
      simpa only [hi] using ha.2.2.2.1 2 (by omega)
    omega
  · exact h7

private theorem actual_growing_low_fifth_false
    (t K u : Nat) (e : Nat → Nat)
    (hK : 6≤K) (hu : u≤10)
    (he : Canonical (orbit 196 t) e K)
    (ho : DecimalDigits.carry (columnSum e K) K=1)
    (hp : wordPrefix (nextColumns (columnSum e K) K) 5=[6,13,9,7,u]) :
    False := by
  let R := columnSum e K
  have haR : Admissible K R := canonical_admissible _ _ _ he
  obtain ⟨hR0,hgrow⟩ := growing_five_frame 6 13 9 7 u
    (by decide) (by decide) R K haR (by omega) ho hp
  obtain ⟨p,q,r,z,n,D,hpbit,hqbit,hrbit,hz,hn,hD,hRtail,
    _hR3reverse,huvalue,hDnext⟩ := thirteen_nine_seven_source u _ hgrow
  have hR1 := congrArg (fun xs : List Nat => xs.getD 0 0) hRtail
  change R 1=7+9*p at hR1
  have hp0 : p=0 := by
    by_cases hp0 : p=0
    · exact hp0
    · have hp1 : p=1 := by omega
      have hR116 : R 1=16 := by simpa only [hp1] using hR1
      have hpair : wordPrefix R 2=[15,16] := by
        rw [prefix_two,hR0,hR116]
      exact False.elim (actual_fifteen_sixteen_impossible t K e (by omega) he hpair)
  have hRfive : wordPrefix R 5=[15,7,2+9*q,5+9*r,D] := by
    change R 0 :: segment R 1 4=[15,7,2+9*q,5+9*r,D]
    rw [hR0,hRtail,hp0]
  have ht := actual_width_four_positive t K e (by omega) he
  obtain ⟨s,W,hs,hwS,hcolsS⟩ := ZeroGapASecondActual.previous_columns t K e ht he
  let S := columnSum s W
  have haS : Admissible W S := canonical_admissible _ _ _ hs
  change nextWidth S W=K at hwS
  have hShead : nextColumns S W 0=15 := by
    exact (hcolsS 0 haR.1).trans hR0
  have hSmode : DecimalDigits.carry S W=0 :=
    forward_head_gt_ten_nongrowing S W haS
      (by simpa only [hShead] using (show 10<15 by decide))
  have hWK : W=K := by simpa only [nextWidth,hSmode,if_true] using hwS
  have hipS : wordPrefix (nextColumns S W) 5=[15,7,2+9*q,5+9*r,D] :=
    (image_five S W K e (by omega) hcolsS).trans hRfive
  have hnoS := nongrowing_prefix S W 5 [15,7,2+9*q,5+9*r,D]
    haS (by omega) hSmode hipS
  obtain ⟨A,zA,hA,hzA,hSfive,hAz,hDvalue⟩ :=
    fifteen_seven_nongrowing_source q r D _ hqbit hrbit hnoS
  have hSfirst := congrArg (fun xs : List Nat => xs.take 2) hSfive
  change wordPrefix S 2=[7,13] at hSfirst
  obtain ⟨a,U,ha,hUW,hAmode,hcolsA⟩ :=
    actual_seven_thirteen_growing_predecessor (t-1) W s (by omega) hs hSfirst
  let T := columnSum a U
  have haT : Admissible U T := canonical_admissible _ _ _ ha
  have hU : 5≤U := by omega
  have hipT :
      wordPrefix (nextColumns T U) 5=[7,13,10+5*q,2+4*r+10*(1-q),A] :=
    (image_five T U W s (by omega) hcolsA).trans hSfive
  obtain ⟨_hT0,hTtail⟩ := growing_five_frame 7 13 (10+5*q)
    (2+4*r+10*(1-q)) A (by decide) (by decide) T U haT hU hAmode hipT
  obtain ⟨hq0,hr0,hAlower⟩ :=
    seven_thirteen_fifth_lower q r A _ hqbit hrbit hTtail
  have hAz0 : SevenColumn.carry A zA=0 := by simpa only [hr0] using hAz
  have hDvalue' : D=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A zA := by
    simpa only [hq0,Nat.sub_zero] using hDvalue
  have huvalue' : u=SevenColumn.lowDigit D 0+SevenColumn.lowDigit 5 z := by
    simpa only [hr0,Nat.mul_zero,Nat.add_zero] using huvalue
  have hAupper := low_fifth_forces_small_delayed A D u zA n z
    hA hD hu hzA hn hz hAz0 hDnext hDvalue' huvalue'
  omega

theorem actual_six_thirteen_nine_seven_low_fifth_nongrowing_predecessor
    (t L u : Nat) (d : Nat → Nat) (hL : 5≤L) (hu : u≤10)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,13,9,7,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      NoOverflow [6,13,9,7,u] (wordPrefix (columnSum e K) 5) 0 0 ∧
      t-1<t := by
  have hL7 := six_thirteen_nine_seven_width t L u d hL hd hp
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let R := columnSum e K
  have haR : Admissible K R := canonical_admissible _ _ _ he
  change nextWidth R K=L at hw
  have hip : wordPrefix (nextColumns R K) 5=[6,13,9,7,u] :=
    (image_five R K L d hL hcols).trans hp
  have hmode : DecimalDigits.carry R K=0 := by
    by_cases hzero : DecimalDigits.carry R K=0
    · exact hzero
    · have hb := DecimalDigits.carry_bounded R K haR.2.2.1 K (Nat.le_refl K)
      have hone : DecimalDigits.carry R K=1 := by omega
      have hKL : K+1=L := by simpa only [nextWidth,hzero,if_false] using hw
      exact False.elim (actual_growing_low_fifth_false (t-1) K u e
        (by omega) hu he hone hip)
  have hKL : K=L := by simpa only [nextWidth,hmode,if_true] using hw
  exact ⟨e,K,he,hKL,hmode,hcols,
    nongrowing_prefix R K 5 [6,13,9,7,u] haR (by omega) hmode hip,by omega⟩

#print axioms Actual196SixThirteenNineSevenLowFifthGrowingObstruction.actual_six_thirteen_nine_seven_low_fifth_nongrowing_predecessor
end Actual196SixThirteenNineSevenLowFifthGrowingObstruction
