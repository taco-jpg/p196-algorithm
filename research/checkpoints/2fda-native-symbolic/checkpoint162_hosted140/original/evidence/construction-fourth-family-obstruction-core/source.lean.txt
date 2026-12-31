import Lean
import P196.Actual196SixThirteenNineSevenSelectedSeventh
import P196.Actual196TwelveThreeLowFifthObstruction

/-!
Actual obstruction for the complete retained [6,13,9,7,8,12,v] family with v<=5.
Every predecessor below is the same canonical actual word returned by the
existing predecessor interfaces. Source-nine alternatives are retained.
The three other selected-seventh residual families are outside this result.
Existing private arithmetic and prefix adapters are referenced, not reproved.
-/
namespace Actual196SixThirteenEightTwelveSmallSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveThreeLowFifthObstruction
open Actual196TwelveTwelveLowFifthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourthFamilySeventh%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenSelectedSeventh
    (`Actual196SixThirteenNineSevenSelectedSeventh ++ n.getId)))

macro "fourthFamilySecondTwelve%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

macro "fourthFamilySecondThree%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveThreeLowFifthObstruction
    (`Actual196TwelveThreeLowFifthObstruction ++ n.getId)))

private theorem growing_fifteen_after_six
    (u A v w : Nat) (hu : u<2) (hA : A<19) (hv : v<2) (hw : w<2)
    (hy : SevenColumn.carry A w=v)
    (he : 15=SevenColumn.lowDigit A u+SevenColumn.lowDigit (6+9*u) v) :
    A=9+9*v ∧ SevenColumn.carry A u=v ∧ u≤v := by
  have hshift : SevenColumn.lowDigit (6+9*u) v =
      SevenColumn.lowDigit (5+9*u) v+1 := by
    have hu01 : u=0 ∨ u=1 := by omega
    have hv01 : v=0 ∨ v=1 := by omega
    rcases hu01 with rfl|rfl <;> rcases hv01 with rfl|rfl <;>
      decide +kernel
  have hfourteen : 14=SevenColumn.lowDigit A u+
      SevenColumn.lowDigit (5+9*u) v := by omega
  have hsource := (fourthFamilySeventh% growing_fourteen_source)
    u A v w hu hA hv hw hy hfourteen
  have huv : u≤v := by
    by_cases hv0 : v=0
    · have hA9 : A=9 := by omega
      have hc : SevenColumn.carry 9 u=0 := by
        simpa only [hA9,hv0] using hsource.2
      unfold SevenColumn.carry at hc
      omega
    · omega
  exact ⟨hsource.1,hsource.2,huv⟩

private theorem thirteen_fifteen_growing_tail_source
    (C : Nat) (s : List Nat)
    (h : OverflowTail [6,9,13,13,15,C] s 12 1 1) :
    ∃ a b c u v D z,
      a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧ z<2 ∧ D<19 ∧
      s=[3+9*a,6+9*b,7+9*c,6+9*u,9+9*v,D] ∧ u≤v ∧
      SevenColumn.carry (9+9*v) z=v ∧
      C=SevenColumn.lowDigit D v+SevenColumn.lowDigit (9+9*v) z ∧
      (∃ n, n<2 ∧ SevenColumn.carry D n=z) := by
  obtain ⟨A0,a,s1,hs0,hA0,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨A1,b,s2,hs1,hA1,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 3 3 1 A0 a b
    (by decide) (by decide) (by decide) hA0 ha hb hy0 he0 hy1
  rw [h0.2,h0.1] at he1
  rw [h0.1] at hy1
  rw [h0.2] at tail1
  obtain ⟨A2,c,s3,hs2,hA2,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 3 6 a A1 b c
    (by decide) (by decide) ha hA1 hb hc hy1 he1 hy2
  rw [h1.2,h1.1] at he2
  rw [h1.1] at hy2
  rw [h1.2] at tail2
  obtain ⟨A3,u,s4,hs3,hA3,hu,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 6 7 b A2 c u
    (by decide) (by decide) hb hA2 hc hu hy2 he2 hy3
  rw [h2.2,h2.1] at he3
  rw [h2.1] at hy3
  rw [h2.2] at tail3
  obtain ⟨A4,v,s5,hs4,hA4,hv,hy4,he4,tail4⟩ := overflow_uncons tail3
  have h3 := growing_source_balance 7 6 c A3 u v
    (by decide) (by decide) hc hA3 hu hv hy3 he3 hy4
  rw [h3.2,h3.1] at he4
  rw [h3.1] at hy4
  rw [h3.2] at tail4
  obtain ⟨D,z,s6,hs5,hD,hz,hy5,he5,tail5⟩ := overflow_uncons tail4
  have h4 := growing_fifteen_after_six u A4 v z hu hA4 hv hz hy5 he4
  rw [h4.2.1,h4.1] at he5
  rw [h4.1] at hy5
  have hs6 : s6=[] := by cases tail5 <;> rfl
  have hterminal : ∃ n, n<2 ∧ SevenColumn.carry D n=z := by
    cases tail5 with
    | nil ht => exact ht
  have hs : s=[3+9*a,6+9*b,7+9*c,6+9*u,9+9*v,D] := by
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]
  exact ⟨a,b,c,u,v,D,z,ha,hb,hc,hu,hv,hz,hD,hs,h4.2.2,hy5,he5,hterminal⟩

private theorem twelve_sixteen_eighteen_nongrowing_impossible
    (D : Nat) (s : List Nat)
    (h : NoOverflow [12,12,6,16,15,18,D] s 0 0) : False := by
  obtain ⟨A0,z0,s1,_hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 := nongrowing_inverse_unique 12 A0 0 0 z0
    (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  have hc0 : SevenColumn.carry A0 0=0 := h0.2.2
  have hz0v : z0=0 := by simpa using h0.2.1
  rw [hc0,hz0v] at tail0
  obtain ⟨A1,z1,s2,_hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := nongrowing_inverse_unique 12 A1 0 0 z1
    (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  have hc1 : SevenColumn.carry A1 0=0 := h1.2.2
  have hz1v : z1=0 := by simpa using h1.2.1
  rw [hc1,hz1v] at tail1
  obtain ⟨A2,z2,s3,_hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := nongrowing_inverse_unique 6 A2 0 0 z2
    (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  have hc2 : SevenColumn.carry A2 0=0 := h2.2.2
  have hz2v : z2=0 := by simpa using h2.2.1
  rw [hc2,hz2v] at tail2
  obtain ⟨A3,z3,s4,_hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 := nongrowing_inverse_unique 16 A3 0 0 z3
    (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  have hc3 : SevenColumn.carry A3 0=0 := h3.2.2
  have hz3v : z3=0 := by simpa using h3.2.1
  rw [hc3,hz3v] at tail3
  obtain ⟨A4,z4,s5,_hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 := nongrowing_inverse_unique 15 A4 0 0 z4
    (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  have hc4 : SevenColumn.carry A4 0=0 := h4.2.2
  have hz4v : z4=1 := by simpa using h4.2.1
  rw [hc4,hz4v] at tail4
  obtain ⟨A5,z5,_s6,_hs5,hA5,hz5,hy5,he5,_tail5⟩ := nongrowing_uncons tail4
  have hbound := (fourthFamilySecondThree% nongrowing_reverse_one_upper)
    A5 z5 hA5 hz5 hy5
  omega

private theorem six_seven_thirteen_twelve_growing_bounds
    (B C : Nat) (s : List Nat)
    (h : OverflowTail [6,7,13,12,B,C] s 15 1 1) :
    B≤16 ∧ (B=14 → 7≤C) := by
  obtain ⟨A,u,s1,_hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨F,v,s2,_hs1,hF,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hthree : 3=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 12 u := by
    unfold SevenColumn.lowDigit at he0 ⊢
    omega
  have hfirst := (fourthFamilySecondTwelve% three_after_twelve_source)
    A u v hA hu hv hy1 hthree
  rw [hfirst.2.1,hfirst.1] at he1
  rw [hfirst.2.1] at tail1
  obtain ⟨G,w,s3,_hs2,hG,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hsecond := (fourthFamilySecondTwelve% three_seven_after_zero_nine_source)
    1 F u v w (by decide) hF hu hv hw hfirst.2.2 hy2 he1
  rw [hsecond.2,hsecond.1] at he2
  rw [hsecond.1] at hy2
  rw [hsecond.2] at tail2
  obtain ⟨E,n,s4,_hs3,hE,hn,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hthird := growing_source_balance 7 6 v G w n
    (by decide) (by decide) hv hG hw hn hy2 he2 hy3
  rw [hthird.2,hthird.1] at he3
  rw [hthird.1] at hy3
  rw [hthird.2] at tail3
  obtain ⟨F5,p,s5,_hs4,hF5,hp,hy4,he4,tail4⟩ := overflow_uncons tail3
  have hfourth := growing_source_balance 6 6 w E n p
    (by decide) (by decide) hw hE hn hp hy3 he3 hy4
  rw [hfourth.2,hfourth.1] at he4
  rw [hfourth.1] at hy4
  rw [hfourth.2] at tail4
  have hbound := growing_output_bounds 6 n B F5 p hn hp hy4 he4
  refine ⟨hbound.2,?_⟩
  intro hB14
  obtain ⟨F6,r,_s6,_hs5,_hF6,hr,hy5,he5,_tail5⟩ := overflow_uncons tail4
  have hem14 : 6+8=SevenColumn.lowDigit F5 n+
      SevenColumn.lowDigit (6+9*n) p := by simpa only [hB14] using he4
  have hfifth := growing_source_balance 6 8 n F5 p r
    (by decide) (by decide) hn hF5 hp hr hy4 hem14 hy5
  rw [hfifth.2,hfifth.1] at he5
  rw [hfifth.1] at hy5
  have hlast := growing_output_bounds 8 p C F6 r hp hr hy5 he5
  omega

private theorem nongrowing_nine_eighteen_one
    (e A z : Nat) (hebit : e<2) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 9+9*e=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=14+4*e ∧ z=e ∧ SevenColumn.carry A 1=1 := by
  have he01 : e=0 ∨ e=1 := by omega
  rcases he01 with rfl|rfl
  · exact (fourthFamilySeventh% nongrowing_nine_one_one) A z hA hz hy he
  · have hc : A+z<20 ∧ 10≤A+z := by
      unfold SevenColumn.carry at hy
      omega
    have hA18 : A=18 := by
      unfold SevenColumn.lowDigit at he
      omega
    have hz1 : z=1 := by
      unfold SevenColumn.lowDigit at he
      omega
    exact ⟨hA18,hz1,by rw [hA18]; all_goals decide +kernel⟩

private theorem twelve_fifteen_nongrowing_source
    (e D : Nat) (hebit : e<2) (s : List Nat)
    (h : NoOverflow [12,12,15,7,6,9+9*e,D] s 0 0) :
    ∃ X z, s=[6,6,7,13,12,14+4*e,X] ∧ X<19 ∧ z<2 ∧
      SevenColumn.carry X z=e ∧
      D=SevenColumn.lowDigit X 1+SevenColumn.lowDigit X z := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=6 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 12 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=6 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 12 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=7 ∧ z2=1 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 15 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=13 ∧ z3=1 ∧ SevenColumn.carry A3 0=1 := by
    simpa using nongrowing_inverse_unique 7 A3 0 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=12 ∧ z4=1 ∧ SevenColumn.carry A4 1=1 := by
    simpa using nongrowing_inverse_unique 6 A4 1 1 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have h5 := nongrowing_nine_eighteen_one e A5 z5 hebit hA5 hz5 hy5 he5
  rw [h5.2.2,h5.2.1] at tail5
  obtain ⟨X,z,s7,hs6,hX,hz,hy6,he6,tail6⟩ := nongrowing_uncons tail5
  have hs7 : s7=[] := by cases tail6 <;> rfl
  refine ⟨X,z,?_,hX,hz,hy6,he6⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7,h0.1,h1.1,h2.1,h3.1,h4.1,h5.1]

private theorem actual_head_twelve_nongrowing_seven
    (t L b c d e f g : Nat) (digits : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 7=[12,b,c,d,e,f,g]) :
    ∃ previous K, Canonical (orbit 196 (t-1)) previous K ∧ K=L ∧
      DecimalDigits.carry (columnSum previous K) K=0 ∧
      (∀ i, i<L → nextColumns (columnSum previous K) K i=columnSum digits L i) ∧
      NoOverflow [12,b,c,d,e,f,g] (wordPrefix (columnSum previous K) 7) 0 0 ∧
      t-1<t := by
  have ht := actual_width_four_positive t L digits (by omega) hd
  obtain ⟨previous,K,hprevious,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L digits ht hd
  let q := columnSum previous K
  have ha : Admissible K q := canonical_admissible _ _ _ hprevious
  change nextWidth q K=L at hw
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  change columnSum digits L 0=12 at h0
  have hout : nextColumns q K 0=12 := (hcols 0 (by omega)).trans h0
  have ho : DecimalDigits.carry q K=0 :=
    forward_head_gt_ten_nongrowing q K ha
      (by rw [hout]; all_goals decide +kernel)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hip := ((fourthFamilySeventh% image_seven) q K L digits hL hcols).trans hp
  have hno := nongrowing_prefix q K 7 [12,b,c,d,e,f,g] ha (by omega) ho hip
  exact ⟨previous,K,hprevious,hKL,ho,hcols,hno,by omega⟩

private theorem six_six_growing_seven_tail
    (B C K : Nat) (q : Nat → Nat)
    (ha : Admissible K q) (hK : 7≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 7=[6,6,7,13,12,B,C]) :
    OverflowTail [6,7,13,12,B,C] (segment q 1 6) 15 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[6,6,7,13] at hp4
  have hzero := (growing_four_frame 6 6 7 13 (by decide) (by decide)
    q K ha (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 6 ha (by decide) hK ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 6) (segment q 1 6)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 6=[6,7,13,12,B,C] at hrest
  have hlow : SevenColumn.carry 15 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact htail

theorem actual_three_six_thirteen_fifteen_small_seventh_impossible
    (t L C : Nat) (digits : Nat → Nat) (hL : 9≤L) (hC : C≤12)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 7=[3,6,9,13,13,15,C]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum digits L) 4=[3,6,9,13] at hp4
  obtain ⟨source,K,hsource,_hK,hKL,_hw,hcols,ho,_hage⟩ :=
    (fourthFamilySeventh% actual_three_six_growing_predecessor)
      t L digits (by omega) hd hp4
  have hK8 : 8≤K := by omega
  let q := columnSum source K
  have ha : Admissible K q := canonical_admissible _ _ _ hsource
  have hip := ((fourthFamilySeventh% image_seven) q K L digits
    (by omega) hcols).trans hp
  have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip
  change wordPrefix (nextColumns q K) 4=[3,6,9,13] at hip4
  have hzero := (growing_four_frame 3 6 9 13 (by decide) (by decide)
    q K ha (by omega) ho hip4).1
  have htail := (fourthFamilySeventh% three_six_growing_seven_tail)
    13 15 C K q ha (by omega) ho hip
  obtain ⟨a,b,c,u,v,D,z,hab,hbb,hcb,hub,hvb,hzb,hD,hs,huv,hreverse,hem,hterminal⟩ :=
    thirteen_fifteen_growing_tail_source C (segment q 1 6) htail
  have hprefix : wordPrefix q 7=
      [12,3+9*a,6+9*b,7+9*c,6+9*u,9+9*v,D] := by
    change q 0::segment q 1 6=_
    rw [hzero,hs]
  have hp5 := congrArg (fun xs : List Nat => xs.take 5) hprefix
  change wordPrefix q 5=[12,3+9*a,6+9*b,7+9*c,6+9*u] at hp5
  have hDne : 6+9*u≠9 := by omega
  have ha1 : a=1 := by
    by_cases ha0 : a=0
    · have hp5a : wordPrefix (columnSum source K) 5=
          [12,3,6+9*b,7+9*c,6+9*u] := by
        simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hp5
      exact False.elim (actual_twelve_three_low_fifth_impossible
        (t-1) K b c (6+9*u) source (by omega) hbb hcb
        (by omega) hDne hsource hp5a)
    · omega
  have hpTwelve : wordPrefix (columnSum source K) 5=
      [12,12,6+9*b,7+9*c,6+9*u] := by
    simpa only [ha1,Nat.mul_one,Nat.reduceAdd] using hp5
  have hcases := actual_twelve_twelve_low_fifth_restriction
    (t-1) K b c (6+9*u) source (by omega) hbb hcb
    (by omega) hDne hsource hpTwelve
  rcases hcases with hhigh | hlow
  · obtain ⟨hb0,hc1,hbound⟩ := hhigh
    have hu1 : u=1 := by omega
    have hv1 : v=1 := by omega
    have hpBad : wordPrefix (columnSum source K) 7=[12,12,6,16,15,18,D] := by
      simpa only [ha1,hb0,hc1,hu1,hv1,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.reduceAdd] using hprefix
    obtain ⟨previous,T,_hprevious,_hTK,_hmode,_hmap,hno,_hpreviousAge⟩ :=
      actual_head_twelve_nongrowing_seven (t-1) K 12 6 16 15 18 D
        source (by omega) hsource hpBad
    exact twelve_sixteen_eighteen_nongrowing_impossible D
      (wordPrefix (columnSum previous T) 7) hno
  · obtain ⟨hb1,hc0,hbound⟩ := hlow
    have hu0 : u=0 := by omega
    have hpGood : wordPrefix (columnSum source K) 7=
        [12,12,15,7,6,9+9*v,D] := by
      simpa only [ha1,hb1,hc0,hu0,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.reduceAdd] using hprefix
    obtain ⟨previous,T,hprevious,hTK,_hmode,_hmap,hno,_hpreviousAge⟩ :=
      actual_head_twelve_nongrowing_seven (t-1) K 12 15 7 6 (9+9*v) D
        source (by omega) hsource hpGood
    obtain ⟨X,w,hprefixV,_hX,hw,hXreverse,hDX⟩ :=
      twelve_fifteen_nongrowing_source v D hvb
        (wordPrefix (columnSum previous T) 7) hno
    have hpV4 := congrArg (fun xs : List Nat => xs.take 4) hprefixV
    change wordPrefix (columnSum previous T) 4=[6,6,7,13] at hpV4
    have hpVSelected : wordPrefix (columnSum previous T) 4=
        [6,6,3+4*1,3+5*0+10*1] := hpV4
    obtain ⟨earlier,R,hearlier,_hR,hRT,_hwidth,hcolumns,hg,_hearlierAge⟩ :=
      actual_six_six_selected_growing_predecessor ((t-1)-1) T 1 0
        previous (by omega) (by decide) (by decide) hprevious hpVSelected
    let r := columnSum earlier R
    have hr : Admissible R r := canonical_admissible _ _ _ hearlier
    have hipV := ((fourthFamilySeventh% image_seven) r R T previous
      (by omega) hcolumns).trans hprefixV
    have htailV := six_six_growing_seven_tail (14+4*v) X R r
      hr (by omega) hg hipV
    have hbounds := six_seven_thirteen_twelve_growing_bounds
      (14+4*v) X (segment r 1 6) htailV
    have hv0 : v=0 := by omega
    have hX7 : 7≤X := hbounds.2 (by omega)
    have hz0 : z=0 := by
      have hcarry : SevenColumn.carry 9 z=0 := by
        simpa only [hv0,Nat.mul_zero,Nat.add_zero] using hreverse
      unfold SevenColumn.carry at hcarry
      omega
    obtain ⟨n,_hn,hDn⟩ := hterminal
    have hD9 : D≤9 := by
      rw [hz0] at hDn
      unfold SevenColumn.carry at hDn
      omega
    have hem' := hem
    rw [hv0,hz0] at hem'
    change C=SevenColumn.lowDigit D 0+9 at hem'
    have hDlow : SevenColumn.lowDigit D 0=D :=
      Nat.mod_eq_of_lt (by omega)
    rw [hDlow] at hem'
    have hD3 : D≤3 := by omega
    have hXzero : SevenColumn.carry X w=0 := by
      simpa only [hv0] using hXreverse
    have hX1 := (fourthFamilySecondThree% nongrowing_lower_one_source_bound)
      D X w 1 hXzero hDX (by omega) (by omega)
    omega

private theorem nongrowing_small_reverse_one_upper
    (v C z : Nat) (hC : C<19)
    (hy : SevenColumn.carry C z=1)
    (he : v=SevenColumn.lowDigit C 1+SevenColumn.lowDigit C z)
    (hv : v≤5) : C≤12 := by
  have hbal1 := (fourthFamilySecondTwelve% low_carry_sum) C 1
  have hbalz := (fourthFamilySecondTwelve% low_carry_sum) C z
  have hcarry := (fourthFamilySecondTwelve% small_carry_upper_one)
    C 1 hC (by decide)
  rw [hy] at hbalz
  omega

private theorem eight_twelve_small_nongrowing_tail
    (v : Nat) (hv : v≤5) (s : List Nat)
    (h : NoOverflow [8,12,v] s 1 1) :
    ∃ C, s=[13,15,C] ∧ C≤12 := by
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=13 ∧ z0=1 ∧ SevenColumn.carry A 1=1 := by
    simpa using nongrowing_inverse_unique 8 A 1 1 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=15 ∧ z1=1 ∧ SevenColumn.carry B 1=1 := by
    simpa using nongrowing_inverse_unique 12 B 1 1 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,hC,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hC12 := nongrowing_small_reverse_one_upper v C z2 hC hy2 he2 hv
  have hs3 : s3=[] := by cases tail2 <;> rfl
  refine ⟨C,?_,hC12⟩
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1]

theorem actual_six_thirteen_eight_twelve_small_seventh_impossible
    (t L v : Nat) (digits : Nat → Nat) (hL : 9≤L) (hv : v≤5)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 7=[6,13,9,7,8,12,v]) : False := by
  obtain ⟨previous,K,hprevious,hKL,_ho,_hcols,hno,hp4,_hage⟩ :=
    (fourthFamilySeventh% actual_low_fifth_nongrowing_seven)
      t L 8 12 v digits (by omega) (by decide) hd hp
  obtain ⟨rest,hrest,htail⟩ :=
    (fourthFamilySeventh% selected_nongrowing_tail)
      (columnSum previous K) [8,12,v] hno hp4
  obtain ⟨C,hCsource,hC12⟩ := eight_twelve_small_nongrowing_tail v hv rest htail
  have hprefix : wordPrefix (columnSum previous K) 7=
      [3,6,9,13,13,15,C] := by
    rw [hCsource] at hrest
    exact hrest
  exact actual_three_six_thirteen_fifteen_small_seventh_impossible
    (t-1) K C previous (by omega) hC12 hprevious hprefix

end Actual196SixThirteenEightTwelveSmallSeventhObstruction

#print axioms Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_three_six_thirteen_fifteen_small_seventh_impossible
#print axioms Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_six_thirteen_eight_twelve_small_seventh_impossible
