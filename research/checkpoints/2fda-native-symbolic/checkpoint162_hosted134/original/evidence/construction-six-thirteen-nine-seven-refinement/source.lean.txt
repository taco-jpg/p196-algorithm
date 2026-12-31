import Lean
import P196.Actual196SixThirteenFourSevenObstruction
import P196.Actual196NineOneThirteenTwelveFourSixObstruction

/-!
A same-predecessor refinement and two actual obstructions for the retained
six-thirteen-nine-seven arm. The emitted-nine split is retained explicitly.
The three-six head argument and the six-column image identities are referenced
from their original sources; their proofs are not copied here.
The separate growing predecessor and the remaining small-sixth cases stay open.
-/
namespace Actual196SixThirteenNineSevenRefinement

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196SixThirteenFourSevenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sixThirteenGuard%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenFourSevenObstruction
    (`Actual196SixThirteenFourSevenObstruction ++ n.getId)))

macro "nineOneGuard%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NineOneThirteenTwelveFourSixObstruction
    (`Actual196NineOneThirteenTwelveFourSixObstruction ++ n.getId)))

private theorem nine_low_zero_high_one
    (a z : Nat) (_ha : a<19) (hz : z<2)
    (hr : SevenColumn.carry a z=1)
    (he : 9=SevenColumn.lowDigit a 0+SevenColumn.lowDigit a z) :
    (a=14 ∧ z=1 ∧ SevenColumn.carry a 0=1) ∨
      (a=9 ∧ z=1 ∧ SevenColumn.carry a 0=0) := by
  have hz1 : z=1 := by
    by_cases hz0 : z=0
    · have he0 : 9=a%10+a%10 := by
        simpa only [hz0,SevenColumn.lowDigit,Nat.add_zero] using he
      omega
    · omega
  by_cases ha9 : a=9
  · have hlow : SevenColumn.carry 9 0=0 := by decide
    exact Or.inr ⟨ha9,hz1,by simpa only [ha9] using hlow⟩
  · have hr' := hr
    simp only [SevenColumn.carry,hz1] at hr'
    have ha10 : 10≤a := by omega
    have he' := he
    simp only [SevenColumn.lowDigit,hz1,Nat.add_zero] at he'
    have ha14 : a=14 := by omega
    have hlow : SevenColumn.carry 14 0=1 := by decide
    exact Or.inl ⟨ha14,hz1,by simpa only [ha14] using hlow⟩

private theorem six_thirteen_nine_seven_nongrowing_head
    (p s : List Nat) (h : NoOverflow (6::13::9::7::p) s 0 0) :
    (∃ rest, s=3::6::14::rest) ∨
      (∃ rest, s=3::6::9::13::rest ∧ NoOverflow p rest 1 1) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 6 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha03 : a0=3 := by simpa using hfirst
  have hz00 : z0=0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 13 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha16 : a1=6 := by simpa using hsecond
  have hz11 : z1=1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  rcases nine_low_zero_high_one a2 z2 ha2 hz2 hy2 he2 with hlarge | hnine
  · obtain ⟨ha214,_hz21,_hlow2⟩ := hlarge
    exact Or.inl ⟨s3,by rw [hs0,hs1,hs2,ha03,ha16,ha214]⟩
  · obtain ⟨ha29,hz21,hlow2⟩ := hnine
    rw [hlow2,hz21] at tail2
    obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hfourth,hport3,hlow3⟩ :=
      nongrowing_inverse_unique 7 a3 0 1 z3
        (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
    have ha313 : a3=13 := by simpa using hfourth
    have hz31 : z3=1 := by simpa using hport3
    rw [hlow3,hz31] at tail3
    exact Or.inr ⟨s4,by rw [hs0,hs1,hs2,hs3,ha03,ha16,ha29,ha313],tail3⟩

private theorem actual_nongrowing_source_prefix
    (t K : Nat) (e : Nat → Nat) (hK : 5≤K)
    (he : Canonical (orbit 196 t) e K)
    (hn : DecimalDigits.carry (columnSum e K) K=0)
    (hp : wordPrefix (nextColumns (columnSum e K) K) 4=[6,13,9,7]) :
    wordPrefix (columnSum e K) 4=[3,6,9,13] := by
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hno := nongrowing_prefix q K 4 [6,13,9,7] ha (by omega) hn hp
  rcases six_thirteen_nine_seven_nongrowing_head [] _ hno with hlarge | hnine
  · obtain ⟨rest,hs⟩ := hlarge
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
    change q 0=3 at h0
    change q 1=6 at h1
    change q 2=14 at h2
    have hsource : wordPrefix q 4=[3,6,14,q 3] := by
      rw [prefix_four,h0,h1,h2]
    exact False.elim
      (actual_three_six_large_impossible t K 14 (q 3) e hK (by decide) he hsource)
  · obtain ⟨_rest,hs,_htail⟩ := hnine
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
    change q 0=3 at h0
    change q 1=6 at h1
    change q 2=9 at h2
    change q 3=13 at h3
    change wordPrefix q 4=[3,6,9,13]
    rw [prefix_four,h0,h1,h2,h3]

theorem actual_six_thirteen_nine_seven_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,13,9,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      (DecimalDigits.carry (columnSum e K) K=0 →
        K=L ∧ wordPrefix (columnSum e K) 4=[3,6,9,13]) := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  refine ⟨e,K,he,hw,hcols,?_⟩
  intro hn
  have hKL : K=L := by
    simpa only [nextWidth,hn,if_true] using hw
  have hsource := (image_four (columnSum e K) K L d (by omega) hcols).trans hp
  exact ⟨hKL,actual_nongrowing_source_prefix (t-1) K e (by omega) he hn hsource⟩

private theorem three_six_nine_thirteen_thirteen_growing_bound
    (v : Nat) (s : List Nat)
    (h : OverflowTail [6,9,13,13,v] s 12 1 1) : v≤16 := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,hb,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,u,_s4,_hs3,hd,hu,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨e,vv,_s5,_hs4,_he,hvv,hy4,he4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨haeq,halow⟩ := growing_source_balance 3 3 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  obtain ⟨hbeq,hblow⟩ := growing_source_balance 3 6 p b q r
    (by decide) (by decide) hp hb hq hr hy1 he1 hy2
  rw [halow,hblow,hbeq] at he2
  rw [hbeq] at hy2
  obtain ⟨hceq,hclow⟩ := growing_source_balance 6 7 q c r u
    (by decide) (by decide) hq hc hr hu hy2 he2 hy3
  rw [halow,hblow,hclow,hceq] at he3
  rw [hceq] at hy3
  obtain ⟨hdeq,hdlow⟩ := growing_source_balance 7 6 r d u vv
    (by decide) (by decide) hr hd hu hvv hy3 he3 hy4
  rw [halow,hblow,hclow,hdlow,hdeq] at he4
  rw [hdeq] at hy4
  exact (growing_output_bounds 6 u v e vv hu hvv hy4 he4).2

theorem actual_three_six_nine_thirteen_thirteen_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 7≤L) (hv : 17≤v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[3,6,9,13,13,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hip := ((nineOneGuard% image_six) q K L d (by omega) hcols).trans hp
  have hdead : ∀ s, OverflowTail [6,9,13,13,v] s 12 1 1 → False := by
    intro s hs
    have hb := three_six_nine_thirteen_thirteen_growing_bound v s hs
    omega
  have hn := short_forward_nongrowing 3 [6,9,13,13,v]
    (by decide) (by decide) hdead q K ha (by change 6≤K; omega) hip
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hip
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hip
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hip
  change nextColumns q K 0=3 at h0
  change nextColumns q K 1=6 at h1
  change nextColumns q K 2=9 at h2
  change nextColumns q K 3=13 at h3
  have hip4 : wordPrefix (nextColumns q K) 4=[3,6,9,13] := by
    rw [prefix_four,h0,h1,h2,h3]
  have hno := nongrowing_prefix q K 4 [3,6,9,13] ha (by omega) hn hip4
  obtain ⟨_rest,hs⟩ := (sixThirteenGuard% three_six_nongrowing_one_thirteen) 9 13 _ hno
  have hq0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have hq1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  change columnSum e K 0=1 at hq0
  change columnSum e K 1=13 at hq1
  have htime := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e htime (by omega) he hq0 (by omega)

private theorem six_thirteen_nine_seven_eight_growing_bound
    (v : Nat) (s : List Nat)
    (h : OverflowTail [13,9,7,8,v] s 15 1 1) : v≤13 := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,hb,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,u,_s4,_hs3,hd,hu,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨e,vv,_s5,_hs4,_he,hvv,hy4,he4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨haeq,halow⟩ := growing_source_balance 6 7 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  obtain ⟨hbeq,hblow⟩ := growing_source_balance 7 2 p b q r
    (by decide) (by decide) hp hb hq hr hy1 he1 hy2
  rw [halow,hblow,hbeq] at he2
  rw [hbeq] at hy2
  obtain ⟨hceq,hclow⟩ := growing_source_balance 2 5 q c r u
    (by decide) (by decide) hq hc hr hu hy2 he2 hy3
  rw [halow,hblow,hclow,hceq] at he3
  rw [hceq] at hy3
  obtain ⟨hdeq,hdlow⟩ := growing_source_balance 5 3 r d u vv
    (by decide) (by decide) hr hd hu hvv hy3 he3 hy4
  rw [halow,hblow,hclow,hdlow,hdeq] at he4
  rw [hdeq] at hy4
  exact (growing_output_bounds 3 u v e vv hu hvv hy4 he4).2

private theorem large_nongrowing_sixth
    (v a z : Nat) (hv : 15≤v) (_ha : a<19) (hz : z<2)
    (hr : SevenColumn.carry a z=1)
    (he : v=SevenColumn.lowDigit a 1+SevenColumn.lowDigit a z) :
    17≤a := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

theorem actual_six_thirteen_nine_seven_eight_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 7≤L) (hv : 15≤v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,13,9,7,8,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hip := ((nineOneGuard% image_six) q K L d (by omega) hcols).trans hp
  have hdead : ∀ s, OverflowTail [13,9,7,8,v] s 15 1 1 → False := by
    intro s hs
    have hb := six_thirteen_nine_seven_eight_growing_bound v s hs
    omega
  have hn := short_forward_nongrowing 6 [13,9,7,8,v]
    (by decide) (by decide) hdead q K ha (by change 6≤K; omega) hip
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 6 [6,13,9,7,8,v] ha (by omega) hn hip
  rcases six_thirteen_nine_seven_nongrowing_head [8,v] _ hno with hlarge | hnine
  · obtain ⟨_rest,hs⟩ := hlarge
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
    change q 0=3 at h0
    change q 1=6 at h1
    change q 2=14 at h2
    have hsource : wordPrefix q 4=[3,6,14,q 3] := by
      rw [prefix_four,h0,h1,h2]
    exact actual_three_six_large_impossible (t-1) K 14 (q 3) e
      (by omega) (by decide) he hsource
  · obtain ⟨rest,hs,htail⟩ := hnine
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons htail
    obtain ⟨hfourth,hport4,hlow4⟩ :=
      nongrowing_inverse_unique 8 a4 1 1 z4
        (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 he4
    have ha413 : a4=13 := by simpa using hfourth
    have hz41 : z4=1 := by simpa using hport4
    rw [hlow4,hz41] at tail4
    obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,_tail5⟩ := nongrowing_uncons tail4
    have hlarge5 := large_nongrowing_sixth v a5 z5 hv ha5 hz5 hy5 he5
    rw [hs4,hs5,ha413] at hs
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
    have h4 := congrArg (fun s : List Nat => s.getD 4 0) hs
    have h5 := congrArg (fun s : List Nat => s.getD 5 0) hs
    change q 0=3 at h0
    change q 1=6 at h1
    change q 2=9 at h2
    change q 3=13 at h3
    change q 4=13 at h4
    change q 5=a5 at h5
    have hsource : wordPrefix q 6=[3,6,9,13,13,a5] := by
      rw [(nineOneGuard% prefix_six),h0,h1,h2,h3,h4,h5]
    exact actual_three_six_nine_thirteen_thirteen_large_impossible
      (t-1) K a5 e (by omega) hlarge5 he hsource

#print axioms actual_six_thirteen_nine_seven_predecessor
#print axioms actual_three_six_nine_thirteen_thirteen_large_impossible
#print axioms actual_six_thirteen_nine_seven_eight_large_impossible
end Actual196SixThirteenNineSevenRefinement
