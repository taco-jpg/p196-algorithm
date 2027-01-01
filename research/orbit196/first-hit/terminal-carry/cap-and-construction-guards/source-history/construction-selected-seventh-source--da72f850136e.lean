import Lean
import P196.Actual196TwelveTwelveLowFifthRestriction
import P196.Actual196SixThirteenNineSevenRefinement
import P196.Actual196SixThirteenNineSevenLowFifthGrowingObstruction

/-!
Two selected seven-column actual-ancestor obstructions.
Every predecessor is the SAME canonical actual word supplied by the existing
mode interfaces. The source-nine case is kept until its explicit port and
coefficient bounds exclude it. The remaining ancestor cases stay open.
Private helpers from the named earlier modules are referenced, not copied.
-/
namespace Actual196SixThirteenNineSevenSelectedSeventh

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196SixThirteenNineSevenLowFifthGrowingObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "selectedSeventhSecondTwelve%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

macro "selectedSeventhSixThirteen%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenRefinement
    (`Actual196SixThirteenNineSevenRefinement ++ n.getId)))

private theorem prefix_seven (q : Nat → Nat) :
    wordPrefix q 7=[q 0,q 1,q 2,q 3,q 4,q 5,q 6] := by
  rw [wordPrefix_eq_range_map]
  all_goals rfl

private theorem image_seven (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 7≤L)
    (hc : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 7=wordPrefix (columnSum d L) 7 := by
  rw [prefix_seven,prefix_seven,hc 0 (by omega),hc 1 (by omega),
    hc 2 (by omega),hc 3 (by omega),hc 4 (by omega),
    hc 5 (by omega),hc 6 (by omega)]

private theorem three_six_nongrowing_source
    (p s : List Nat) (h : NoOverflow (3::6::p) s 0 0) :
    ∃ r, s=1::13::r := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  have h1 : B=13 ∧ w=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 6 B 0 1 w
      (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  exact ⟨s2,by rw [hs0,hs1,h0.1,h1.1]⟩

private theorem actual_three_six_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,6,9,13]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ t-1<t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := ((selectedSeventhSecondTwelve% image_four)
    q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hn := nongrowing_prefix q K 4 [3,6,9,13] ha hK ho hip
    obtain ⟨rest,hs⟩ := three_six_nongrowing_source [9,13] (wordPrefix q 4) hn
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
    change q 0=1 at h0
    change q 1=13 at h1
    have hsource : wordPrefix q 4=[1,13,q 2,q 3] := by
      rw [(selectedSeventhSecondTwelve% prefix_four),h0,h1]
    exact False.elim ((selectedSeventhSecondTwelve% actual_one_large_second_impossible)
      (t-1) K 13 (q 2) (q 3) e (by omega) (by decide) he hsource)
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,ho1] using hw
    exact ⟨e,K,he,hK,hKL,hw,hcols,ho1,by omega⟩

private theorem three_six_growing_seven_tail
    (A B C K : Nat) (q : Nat → Nat)
    (ha : Admissible K q) (hK : 7≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 7=[3,6,9,13,A,B,C]) :
    OverflowTail [6,9,13,A,B,C] (segment q 1 6) 12 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[3,6,9,13] at hp4
  have hzero := (growing_four_frame 3 6 9 13 (by decide) (by decide)
    q K ha (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 6 ha (by decide) hK ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 6) (segment q 1 6)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 6=[6,9,13,A,B,C] at hrest
  have hlow : SevenColumn.carry 12 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact htail

private theorem growing_initial_tail
    (a B C : Nat) (ha1 : 1≤a) (ha8 : a≤8) (s : List Nat)
    (h : OverflowTail [6,9,13,7+a,B,C] s 12 1 1) :
    ∃ u rest, u<2 ∧ OverflowTail [B,C] rest (a+9*u) u u := by
  obtain ⟨A0,p,_s1,_hs0,hA0,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨A1,q,_s2,_hs1,hA1,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 3 3 1 A0 p q
    (by decide) (by decide) (by decide) hA0 hp hq hy0 he0 hy1
  rw [h0.2,h0.1] at he1
  rw [h0.1] at hy1
  rw [h0.2] at tail1
  obtain ⟨A2,r,_s3,_hs2,hA2,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 3 6 p A1 q r
    (by decide) (by decide) hp hA1 hq hr hy1 he1 hy2
  rw [h1.2,h1.1] at he2
  rw [h1.1] at hy2
  rw [h1.2] at tail2
  obtain ⟨A3,u,s4,_hs3,hA3,hu,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 6 7 q A2 r u
    (by decide) (by decide) hq hA2 hr hu hy2 he2 hy3
  rw [h2.2,h2.1] at he3
  rw [h2.1] at hy3
  rw [h2.2] at tail3
  obtain ⟨_A4,v,_s5,_hs4,_hA4,hv,hy4,_he4,_tail4⟩ := overflow_uncons tail3
  have h3 := growing_source_balance 7 a r A3 u v
    ha1 ha8 hr hA3 hu hv hy3 he3 hy4
  rw [h3.2,h3.1] at tail3
  exact ⟨u,s4,hu,tail3⟩

private theorem growing_six_following_upper
    (u C : Nat) (hu : u<2) (s : List Nat)
    (h : OverflowTail [6,C] s (3+9*u) u u) : C≤13 := by
  obtain ⟨A,v,_s1,_hs0,hA,hv,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,_hs1,_hB,hw,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hsource := growing_source_balance 3 3 u A v w
    (by decide) (by decide) hu hA hv hw hy0 he0 hy1
  rw [hsource.2,hsource.1] at he1
  rw [hsource.1] at hy1
  exact (growing_output_bounds 3 v C B w hv hw hy1 he1).2

private theorem growing_fourteen_source
    (u A v w : Nat) (hu : u<2) (hA : A<19) (hv : v<2) (hw : w<2)
    (hy : SevenColumn.carry A w=v)
    (he : 14=SevenColumn.lowDigit A u+SevenColumn.lowDigit (5+9*u) v) :
    A=9+9*v ∧ SevenColumn.carry A u=v := by
  have _bounds_preserved : u<2 ∧ A<19 ∧ v<2 ∧ w<2 := ⟨hu,hA,hv,hw⟩
  have huc : u=0 ∨ u=1 := by omega
  have hvc : v=0 ∨ v=1 := by omega
  have hwc : w=0 ∨ w=1 := by omega
  rcases huc with rfl|rfl <;> rcases hvc with rfl|rfl <;>
    rcases hwc with rfl|rfl <;>
    simp_all [SevenColumn.carry,SevenColumn.lowDigit] <;> omega

private theorem growing_fourteen_following_lower
    (u C : Nat) (hu : u<2) (s : List Nat)
    (h : OverflowTail [14,C] s (5+9*u) u u) : 8≤C := by
  obtain ⟨A,v,_s1,_hs0,hA,hv,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,_hs1,_hB,hw,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hsource := growing_fourteen_source u A v w hu hA hv hw hy1 he0
  rw [hsource.2,hsource.1] at he1
  rw [hsource.1] at hy1
  have hbound := (growing_output_bounds 9 v C B w hv hw hy1 he1).1
  omega

theorem actual_three_six_ten_six_large_seventh_impossible
    (t L C : Nat) (d : Nat → Nat) (hL : 8≤L) (hC : 14≤C)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[3,6,9,13,10,6,C]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[3,6,9,13] at hp4
  obtain ⟨e,K,he,_hK,hKL,_hw,hcols,ho,_hage⟩ :=
    actual_three_six_growing_predecessor t L d (by omega) hd hp4
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_seven q K L d (by omega) hcols).trans hp
  have htail := three_six_growing_seven_tail 10 6 C K q ha (by omega) ho hip
  obtain ⟨u,s,hu,hs⟩ := growing_initial_tail 3 6 C
    (by decide) (by decide) (segment q 1 6) htail
  have hbound := growing_six_following_upper u C hu s hs
  omega

theorem actual_three_six_twelve_fourteen_small_seventh_impossible
    (t L C : Nat) (d : Nat → Nat) (hL : 8≤L) (hC : C≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[3,6,9,13,12,14,C]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[3,6,9,13] at hp4
  obtain ⟨e,K,he,_hK,hKL,_hw,hcols,ho,_hage⟩ :=
    actual_three_six_growing_predecessor t L d (by omega) hd hp4
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_seven q K L d (by omega) hcols).trans hp
  have htail := three_six_growing_seven_tail 12 14 C K q ha (by omega) ho hip
  obtain ⟨u,s,hu,hs⟩ := growing_initial_tail 5 14 C
    (by decide) (by decide) (segment q 1 6) htail
  have hbound := growing_fourteen_following_lower u C hu s hs
  omega

private theorem actual_low_fifth_nongrowing_seven
    (t L a b c : Nat) (d : Nat → Nat) (hL : 8≤L) (ha : a≤10)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,a,b,c]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      NoOverflow [6,13,9,7,a,b,c] (wordPrefix (columnSum e K) 7) 0 0 ∧
      wordPrefix (columnSum e K) 4=[3,6,9,13] ∧ t-1<t := by
  have hp5 := congrArg (fun xs : List Nat => xs.take 5) hp
  change wordPrefix (columnSum d L) 5=[6,13,9,7,a] at hp5
  obtain ⟨e,K,he,hKL,ho,hcols,_hfive,hage⟩ :=
    actual_six_thirteen_nine_seven_low_fifth_nongrowing_predecessor
      t L a d (by omega) ha hd hp5
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_seven q K L d (by omega) hcols).trans hp
  have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip
  change wordPrefix (nextColumns q K) 4=[6,13,9,7] at hip4
  have hsource := (selectedSeventhSixThirteen% actual_nongrowing_source_prefix)
    (t-1) K e (by omega) he ho hip4
  have hno := nongrowing_prefix q K 7 [6,13,9,7,a,b,c]
    hq (by omega) ho hip
  exact ⟨e,K,he,hKL,ho,hcols,hno,hsource,hage⟩

private theorem selected_nongrowing_tail
    (q : Nat → Nat) (p : List Nat)
    (hn : NoOverflow (6::13::9::7::p) (wordPrefix q 7) 0 0)
    (hp : wordPrefix q 4=[3,6,9,13]) :
    ∃ rest, wordPrefix q 7=3::6::9::13::rest ∧
      NoOverflow p rest 1 1 := by
  rcases (selectedSeventhSixThirteen% six_thirteen_nine_seven_nongrowing_head)
    p (wordPrefix q 7) hn with hlarge | hnine
  · obtain ⟨_rest,hs⟩ := hlarge
    have h9 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
    have h14 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
    change q 2=9 at h9
    change q 2=14 at h14
    have hfalse : False := by omega
    exact False.elim hfalse
  · exact hnine

private theorem nongrowing_twelve_thirteen_source
    (v C z : Nat) (hv12 : 12≤v) (hv13 : v≤13)
    (hC : C<19) (hz : z<2)
    (hy : SevenColumn.carry C z=1)
    (he : v=SevenColumn.lowDigit C 0+SevenColumn.lowDigit C z) :
    C=16 := by
  have hs := nongrowing_inverse_unique v C 0 1 z
    (by omega) (by omega) (by omega) hC (by decide) hz hy he
  have hvalue := hs.1
  omega

private theorem nongrowing_nine_one_one
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 9=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A=14 ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
  have _bounds_preserved : A<19 ∧ z<2 := ⟨hA,hz⟩
  have hzc : z=0 ∨ z=1 := by omega
  rcases hzc with rfl|rfl <;>
    simp_all [SevenColumn.carry,SevenColumn.lowDigit] <;> omega

private theorem nongrowing_small_lower_one
    (v C z : Nat) (hv : v≤8) (_hC : C<19) (hz : z<2)
    (hy : SevenColumn.carry C z=0)
    (he : v=SevenColumn.lowDigit C 1+SevenColumn.lowDigit C z) :
    C≤3 := by
  have _hz_preserved := hz
  have hsum : C+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hcz : SevenColumn.lowDigit C z=C+z := Nat.mod_eq_of_lt hsum
  rw [hcz] at he
  by_cases hc9 : C=9
  · rw [hc9] at he
    have hm : SevenColumn.lowDigit 9 1=0 := by decide
    rw [hm] at he
    omega
  · have hc8 : C≤8 := by omega
    have hm : SevenColumn.lowDigit C 1=C+1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at he
    omega

theorem actual_six_thirteen_one_fourteen_selected_seventh_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hv12 : 12≤v) (hv13 : v≤13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,1,14,v]) : False := by
  obtain ⟨e,K,he,hKL,_ho,_hcols,hn,hsource,_hage⟩ :=
    actual_low_fifth_nongrowing_seven t L 1 14 v d hL (by decide) hd hp
  let q := columnSum e K
  obtain ⟨rest,hs,htail⟩ := selected_nongrowing_tail q [1,14,v] hn hsource
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons htail
  have h0 : A=10 ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
    simpa using nongrowing_inverse_unique 1 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ w=1 ∧ SevenColumn.carry B 1=0 := by
    simpa using nongrowing_inverse_unique 14 B 1 0 w
      (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,n,_s3,hs2,hC,hnbit,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hc16 := nongrowing_twelve_thirteen_source v C n hv12 hv13 hC hnbit hy2 he2
  cases tail2
  have hprefix : wordPrefix q 7=[3,6,9,13,10,6,16] := by
    rw [hs,hs0,hs1,hs2,h0.1,h1.1,hc16]
  exact actual_three_six_ten_six_large_seventh_impossible
    (t-1) K 16 e (by omega) (by decide) he hprefix

theorem actual_six_thirteen_six_nine_small_seventh_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 8≤L) (hv : v≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,6,9,v]) : False := by
  obtain ⟨e,K,he,hKL,_ho,_hcols,hn,hsource,_hage⟩ :=
    actual_low_fifth_nongrowing_seven t L 6 9 v d hL (by decide) hd hp
  let q := columnSum e K
  obtain ⟨rest,hs,htail⟩ := selected_nongrowing_tail q [6,9,v] hn hsource
  obtain ⟨A,z,s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons htail
  have h0 : A=12 ∧ z=1 ∧ SevenColumn.carry A 1=1 := by
    simpa using nongrowing_inverse_unique 6 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := nongrowing_nine_one_one B w hB hw hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,n,_s3,hs2,hC,hnbit,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hcsmall := nongrowing_small_lower_one v C n hv hC hnbit hy2 he2
  cases tail2
  have hprefix : wordPrefix q 7=[3,6,9,13,12,14,C] := by
    rw [hs,hs0,hs1,hs2,h0.1,h1.1]
  exact actual_three_six_twelve_fourteen_small_seventh_impossible
    (t-1) K C e (by omega) (by omega) he hprefix

end Actual196SixThirteenNineSevenSelectedSeventh

#print axioms Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_ten_six_large_seventh_impossible
#print axioms Actual196SixThirteenNineSevenSelectedSeventh.actual_three_six_twelve_fourteen_small_seventh_impossible
#print axioms Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_one_fourteen_selected_seventh_impossible
#print axioms Actual196SixThirteenNineSevenSelectedSeventh.actual_six_thirteen_six_nine_small_seventh_impossible
