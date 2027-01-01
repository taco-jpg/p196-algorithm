import Lean
import P196.Actual196HeadEighteenZeroZeroFifthOneObstruction
import P196.Actual196SixThirteenNineSevenSelectedSeventh
import P196.Actual196SixThirteenFourSevenObstruction
import P196.Actual196SixThirteenOneNineFirstFamily

/-!
The remaining actual head18 zero-zero family has four SAME earlier
canonical words. The first two steps are nongrowing, the third is growing,
and the fourth is nongrowing. Its two last free source bits are forced to1,
giving the actual [6,13,9,7,7,15] predecessor.

Every original word, full map, exact width and strict age is retained.
Accepted prefix transport, inverse-cell balances and the [6,13,4,7]
obstruction are reused without independent arithmetic credit. The
source-nine branch is retained until that actual obstruction applies.
No FirstHit transfer, whole-family contradiction or descent is asserted.
-/
namespace Actual196HeadEighteenZeroZeroTenEarlierHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196NineOneThirteenTwelveFourSixObstruction
open Actual196HeadEighteenZeroZeroFourteenObstruction
open Actual196HeadEighteenZeroZeroLastOneObstruction
open Actual196HeadEighteenZeroZeroFifthOneObstruction
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196SixThirteenFourSevenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "headTenSelected%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenNineSevenSelectedSeventh
    (`Actual196SixThirteenNineSevenSelectedSeventh ++ n.getId)))

macro "headTenLast%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196HeadEighteenZeroZeroLastOneObstruction
    (`Actual196HeadEighteenZeroZeroLastOneObstruction ++ n.getId)))

macro "headTenFirst%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenOneNineFirstFamily
    (`Actual196SixThirteenOneNineFirstFamily ++ n.getId)))

private theorem extend_six
    (q : Nat → Nat) (A B C D E F : Nat)
    (hp : wordPrefix q 6=[A,B,C,D,E,F]) :
    wordPrefix q 7=[A,B,C,D,E,F,q 6] := by
  have h0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : q 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : q 3=D := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : q 4=E := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 : q 5=F := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  rw [(headTenSelected% prefix_seven),h0,h1,h2,h3,h4,h5]

private theorem actual_three_six_fifth_gap_impossible
    (t L a B C : Nat) (d : Nat → Nat)
    (hL : 8≤L) (ha1 : 1≤a) (ha8 : a≤8) (hgap : B+1<a)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[3,6,9,13,7+a,B,C]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[3,6,9,13] at hp4
  obtain ⟨e,K,he,_hK,hKL,_hw,hcols,ho,_hage⟩ :=
    (headTenSelected% actual_three_six_growing_predecessor)
      t L d (by omega) hd hp4
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hip := ((headTenSelected% image_seven) q K L d (by omega) hcols).trans hp
  have htail := (headTenSelected% three_six_growing_seven_tail)
    (7+a) B C K q hq (by omega) ho hip
  obtain ⟨u,rest,hu,ht⟩ :=
    (headTenSelected% growing_initial_tail) a B C ha1 ha8 _ htail
  obtain ⟨A,z,_s,_hs,_hA,hz,hy,hemit,_tail⟩ := overflow_uncons ht
  have hbound := growing_output_bounds a u B A z hu hz hy hemit
  omega

private theorem actual_six_thirteen_last_bits
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 8≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,13,9,7,3+4*a,10*a+5*b]) :
    a=1 ∧ b=1 := by
  have hp7 := extend_six (columnSum d L) 6 13 9 7
    (3+4*a) (10*a+5*b) hp
  obtain ⟨e,K,he,hKL,_ho,_hcols,hno,hfour,_hage⟩ :=
    (headTenSelected% actual_low_fifth_nongrowing_seven)
      t L (3+4*a) (10*a+5*b) (columnSum d L 6) d hL (by omega) hd hp7
  obtain ⟨_rest,hs,htail⟩ :=
    (headTenSelected% selected_nongrowing_tail)
      (columnSum e K) [3+4*a,10*a+5*b,columnSum d L 6] hno hfour
  obtain ⟨A,z,s1,hs0,hA,hz,hy,hemit,tail0⟩ := nongrowing_uncons htail
  have hAports : A=11+2*a ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
    have hacases : a=0 ∨ a=1 := by omega
    rcases hacases with rfl | rfl
    · simpa using nongrowing_inverse_unique 3 A 1 1 z
        (by decide) (by decide) (by decide) hA (by decide) hz hy hemit
    · simpa using nongrowing_inverse_unique 7 A 1 1 z
        (by decide) (by decide) (by decide) hA (by decide) hz hy hemit
  rw [hAports.2.2,hAports.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hyB,heB,_tailB⟩ := nongrowing_uncons tail0
  have hsource6 : wordPrefix (columnSum e K) 6=[3,6,9,13,A,B] := by
    have hh := congrArg (fun xs : List Nat => xs.take 6) hs
    rw [hs0,hs1] at hh
    change wordPrefix (columnSum e K) 6=[3,6,9,13,A,B] at hh
    exact hh
  have hacases : a=0 ∨ a=1 := by omega
  have hbcases : b=0 ∨ b=1 := by omega
  rcases hacases with rfl | rfl
  · rcases hbcases with rfl | rfl
    · have hzero : 0=SevenColumn.lowDigit B 1+SevenColumn.lowDigit B w := by
        simpa only [Nat.mul_zero,Nat.add_zero] using heB
      exact False.elim ((headFifthLow% nongrowing_zero_lower_one_impossible)
        B w hyB hzero)
    · have hBports : B=2 ∧ w=0 ∧ SevenColumn.carry B 1=0 := by
        have he5 : 5=SevenColumn.lowDigit B 1+SevenColumn.lowDigit B w := by
          simpa only [Nat.mul_zero,Nat.mul_one,Nat.zero_add] using heB
        simpa using nongrowing_inverse_unique 5 B 1 0 w
          (by decide) (by decide) (by decide) hB (by decide) hw hyB he5
      have hA11 : A=11 := by simpa using hAports.1
      rw [hA11,hBports.1] at hsource6
      have hsource7 := extend_six (columnSum e K) 3 6 9 13 11 2 hsource6
      exact False.elim (actual_three_six_fifth_gap_impossible
        (t-1) K 4 2 (columnSum e K 6) e (by omega)
        (by decide) (by decide) (by decide) he hsource7)
  · rcases hbcases with rfl | rfl
    · have hBports : B=4 ∧ w=1 ∧ SevenColumn.carry B 1=0 := by
        have he10 : 10=SevenColumn.lowDigit B 1+SevenColumn.lowDigit B w := by
          simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] using heB
        simpa using nongrowing_inverse_unique 10 B 1 0 w
          (by decide) (by decide) (by decide) hB (by decide) hw hyB he10
      have hA13 : A=13 := by simpa using hAports.1
      rw [hA13,hBports.1] at hsource6
      have hsource7 := extend_six (columnSum e K) 3 6 9 13 13 4 hsource6
      exact False.elim (actual_three_six_fifth_gap_impossible
        (t-1) K 6 4 (columnSum e K 6) e (by omega)
        (by decide) (by decide) (by decide) he hsource7)
    · exact ⟨rfl,rfl⟩

private theorem eighteen_three_seven_five_ten_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [18,3,7,5,10,10] s 0 0) :
    s=[9,1,13,12,4,15] := by
  obtain ⟨a0,z0,_s1,hs0,_ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨houter,hlow0⟩ :=
    (headTenOnePrior% nongrowing_outer_balance) 18 a0 z0 hy0 he0
  have ha0eq : a0=9 := by omega
  have hz0eq : z0=0 := by omega
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsource1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 3 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha1eq : a1=1 := by simpa using hsource1
  have hz1eq : z1=1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hsource2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 7 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha2eq : a2=13 := by simpa using hsource2
  have hz2eq : z2=1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hsource3,hport3,hlow3⟩ :=
    nongrowing_inverse_unique 5 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha3eq : a3=12 := by simpa using hsource3
  have hz3eq : z3=0 := by simpa using hport3
  rw [hlow3,hz3eq] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨hsource4,hport4,hlow4⟩ :=
    nongrowing_inverse_unique 10 a4 1 0 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 he4
  have ha4eq : a4=4 := by simpa using hsource4
  have hz4eq : z4=1 := by simpa using hport4
  rw [hlow4,hz4eq] at tail4
  obtain ⟨a5,z5,s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨hsource5,_hport5,_hlow5⟩ :=
    nongrowing_inverse_unique 10 a5 0 1 z5
      (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 he5
  have ha5eq : a5=15 := by simpa using hsource5
  have hnil : s6=[] := by
    cases tail5
    rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,ha0eq,ha1eq,ha2eq,ha3eq,ha4eq,ha5eq,hnil]
  all_goals rfl

private theorem nine_one_thirteen_twelve_four_fifteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [9,1,13,12,4,15] s 0 0) :
    s=[4,10,16,5,12,7] := by
  obtain ⟨a0,z0,_s1,hs0,_ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨houter,hlow0⟩ :=
    (headTenOnePrior% nongrowing_outer_balance) 9 a0 z0 hy0 he0
  have ha0eq : a0=4 := by omega
  have hz0eq : z0=1 := by omega
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsource1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 1 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha1eq : a1=10 := by simpa using hsource1
  have hz1eq : z1=1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hsource2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 13 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha2eq : a2=16 := by simpa using hsource2
  have hz2eq : z2=0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hsource3,hport3,hlow3⟩ :=
    nongrowing_inverse_unique 12 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha3eq : a3=5 := by simpa using hsource3
  have hz3eq : z3=1 := by simpa using hport3
  rw [hlow3,hz3eq] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨hsource4,hport4,hlow4⟩ :=
    nongrowing_inverse_unique 4 a4 0 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 he4
  have ha4eq : a4=12 := by simpa using hsource4
  have hz4eq : z4=0 := by simpa using hport4
  rw [hlow4,hz4eq] at tail4
  obtain ⟨a5,z5,s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨hsource5,_hport5,_hlow5⟩ :=
    nongrowing_inverse_unique 15 a5 1 0 z5
      (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 he5
  have ha5eq : a5=7 := by simpa using hsource5
  have hnil : s6=[] := by
    cases tail5
    rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,ha0eq,ha1eq,ha2eq,ha3eq,ha4eq,ha5eq,hnil]
  all_goals rfl

private theorem actual_nongrowing_six_predecessor
    (t L : Nat) (p : List Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=p)
    (hmode : ∀ q K, Admissible K q → 6≤K →
      wordPrefix (nextColumns q K) 6=p → DecimalDigits.carry q K=0) :
    ∃ e, Canonical (orbit 196 (t-1)) e L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      NoOverflow p (wordPrefix (columnSum e L) 6) 0 0 ∧ t-1<t := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((headTenOnePrior% image_six) q K L d (by omega) hcols).trans hp
  have hn := hmode q K hq (by omega) hip
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos hn] at hw
    exact hw
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 p hq (by omega) hn hip
  refine ⟨e,?_,?_,?_,?_,?_,by omega⟩
  · simpa only [hKL] using he
  · change nextWidth (columnSum e K) K=L at hw
    simpa only [hKL] using hw
  · simpa only [hKL] using hcols
  · change DecimalDigits.carry (columnSum e K) K=0 at hn
    simpa only [hKL] using hn
  · change NoOverflow p (wordPrefix (columnSum e K) 6) 0 0 at hno
    simpa only [hKL] using hno

private theorem growing_four_ten_sixteen_seven_tail
    (C K : Nat) (q : Nat → Nat)
    (hq : Admissible K q) (hK : 7≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 7=[4,10,16,5,12,7,C]) :
    q 0=13 ∧
      OverflowTail [10,16,5,12,7,C] (segment q 1 6) 13 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[4,10,16,5] at hp4
  have hzero := (growing_four_frame 4 10 16 5 (by decide) (by decide)
    q K hq (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 6 hq (by decide) hK ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 6) (segment q 1 6)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 6=[10,16,5,12,7,C] at hrest
  have hlow : SevenColumn.carry 13 0=1 := by decide
  rw [hrest,hzero,hlow] at htail
  exact ⟨hzero,htail⟩

private theorem growing_four_ten_sixteen_seven_source
    (C : Nat) (s : List Nat)
    (h : OverflowTail [10,16,5,12,7,C] s 13 1 1) :
    ∃ a b rest, a<2 ∧ b<2 ∧
      s=[6,9,15,6+9*a,1+9*b]++rest ∧
      OverflowTail [C] rest (1+9*b) b b := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,s2,hs1,hB,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨D,r,s3,hs2,hD,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨E,a,s4,hs3,hE,ha,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨F,b,s5,hs4,hF,hb,hy4,he4,tail4⟩ := overflow_uncons tail3
  obtain ⟨_G,z,_s6,_hs5,_hG,hz,hy5,_he5,_tail5⟩ := overflow_uncons tail4
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 4 6 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 he0 hy1
  rw [hAlow,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hp0,hB9,_hq1,hr1⟩ :=
    (headTenOneB3% growing_six_sixteen) p B q r hp hB hq hr hy1 he1 hy2
  have hA6 : A=6 := by simpa only [hp0,Nat.mul_zero,Nat.add_zero] using hAeq
  have hAlow0 : SevenColumn.carry A 1=0 := hAlow.trans hp0
  have hBlow0 : SevenColumn.carry B (SevenColumn.carry A 1)=0 := by
    rw [hAlow0,hB9]
    all_goals decide +kernel
  have heD : 5=SevenColumn.lowDigit D 0+SevenColumn.lowDigit 9 1 := by
    rw [hBlow0,hB9,hr1] at he2
    exact he2
  have hDreverse : SevenColumn.carry D a=1 := hy3.trans hr1
  obtain ⟨hD15,hDlow1⟩ :=
    (headTenOneB3% nine_to_five) D a hD ha hDreverse heD
  have hDlow : SevenColumn.carry D
      (SevenColumn.carry B (SevenColumn.carry A 1))=1 := by
    rw [hBlow0]
    exact hDlow1
  have heE : 12=SevenColumn.lowDigit E 1+SevenColumn.lowDigit 15 a := by
    rw [hDlow,hD15] at he3
    exact he3
  have hyE : SevenColumn.carry 15 a=1 := by
    simpa only [hD15] using hDreverse
  obtain ⟨hEeq,hElow⟩ := growing_source_balance 6 6 1 E a b
    (by decide) (by decide) (by decide) hE ha hb hyE heE hy4
  have hElowNested : SevenColumn.carry E
      (SevenColumn.carry D (SevenColumn.carry B (SevenColumn.carry A 1)))=a := by
    rw [hDlow]
    exact hElow
  rw [hElowNested,hEeq] at he4
  rw [hEeq] at hy4
  obtain ⟨hFeq,hFlow⟩ := growing_source_balance 6 1 a F b z
    (by decide) (by decide) ha hF hb hz hy4 he4 hy5
  have hFlowNested : SevenColumn.carry F
      (SevenColumn.carry E
        (SevenColumn.carry D (SevenColumn.carry B (SevenColumn.carry A 1))))=b := by
    rw [hElowNested]
    exact hFlow
  rw [hFlowNested,hFeq] at tail4
  refine ⟨a,b,s5,ha,hb,?_,tail4⟩
  rw [hs0,hs1,hs2,hs3,hs4,hA6,hB9,hD15,hEeq,hFeq]
  all_goals rfl

private theorem thirteen_six_nine_fifteen_nongrowing_source
    (a b : Nat) (ha : a<2) (hb : b<2)
    (s : List Nat)
    (h : NoOverflow [13,6,9,15,6+9*a,1+9*b] s 0 0) :
    (∃ rest, s=[6,13,4,7]++rest) ∨
      s=[6,13,9,7,3+4*a,10*a+5*b] := by
  obtain ⟨A0,z0,s1,hs0,_hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨houter,hlow0⟩ :=
    (headTenOnePrior% nongrowing_outer_balance) 13 A0 z0 hy0 he0
  have hA0 : A0=6 := by omega
  have hz01 : z0=1 := by omega
  rw [hlow0,hz01] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=13 ∧ z1=0 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 6 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  rcases (headTenFirst% nine_lower_one_zero_reverse_source)
    A2 z2 hA2 hz2 hy2 he2 with hfour | hnine
  · rw [hfour.2.2,hfour.2.1] at tail2
    obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
    have h3 : A3=7 ∧ z3=1 ∧ SevenColumn.carry A3 0=0 := by
      simpa using nongrowing_inverse_unique 15 A3 0 0 z3
        (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
    left
    refine ⟨s4,?_⟩
    rw [hs0,hs1,hs2,hs3,hA0,h1.1,hfour.1,h3.1]
    all_goals rfl
  · rw [hnine.2.2,hnine.2.1] at tail2
    obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
    have h3 : A3=7 ∧ z3=0 ∧ SevenColumn.carry A3 1=0 := by
      simpa using nongrowing_inverse_unique 15 A3 1 0 z3
        (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
    rw [h3.2.2,h3.2.1] at tail3
    obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
    have h4 : A4=3+4*a ∧ z4=a ∧ SevenColumn.carry A4 0=0 := by
      have hacases : a=0 ∨ a=1 := by omega
      rcases hacases with rfl | rfl
      · simpa using nongrowing_inverse_unique 6 A4 0 0 z4
          (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
      · simpa using nongrowing_inverse_unique 15 A4 0 0 z4
          (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
    rw [h4.2.2,h4.2.1] at tail4
    obtain ⟨A5,z5,s6,hs5,hA5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
    have h5 : A5=10*a+5*b := by
      have hacases : a=0 ∨ a=1 := by omega
      have hbcases : b=0 ∨ b=1 := by omega
      rcases hacases with rfl | rfl
      · rcases hbcases with rfl | rfl
        · have hh := nongrowing_inverse_unique 1 A5 0 0 z5
            (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
          simpa using hh.1
        · have hh := nongrowing_inverse_unique 10 A5 0 0 z5
            (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
          simpa using hh.1
      · rcases hbcases with rfl | rfl
        · have hh := nongrowing_inverse_unique 1 A5 0 1 z5
            (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
          simpa using hh.1
        · have hh := nongrowing_inverse_unique 10 A5 0 1 z5
            (by decide) (by decide) (by decide) hA5 (by decide) hz5 hy5 he5
          simpa using hh.1
    have hnil : s6=[] := by
      cases tail5
      rfl
    right
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hA0,h1.1,hnine.1,h3.1,h4.1,h5,hnil]
    all_goals rfl

private theorem actual_four_ten_sixteen_seven_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 10≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,10,16,5,12,7]) :
    ∃ e K a b, Canonical (orbit 196 (t-1)) e K ∧ 9≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      a<2 ∧ b<2 ∧
      wordPrefix (columnSum e K) 6=[13,6,9,15,6+9*a,1+9*b] ∧
      OverflowTail [10,16,5,12,7,columnSum d L 6]
        (segment (columnSum e K) 1 6) 13 1 1 ∧ t-1<t := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((headTenOnePrior% image_six) q K L d (by omega) hcols).trans hp
  by_cases hn : DecimalDigits.carry q K=0
  · have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 6 [4,10,16,5,12,7] hq (by omega) hn hip
    obtain ⟨_rest,hs⟩ := (headTenLast% four_ten_sixteen_five_nongrowing_source)
      7 (wordPrefix q 6) hno
    have hp4 := congrArg (fun xs : List Nat => xs.take 4) hs
    change wordPrefix q 4=[2,5,8,2] at hp4
    exact False.elim (actual_two_five_eight_two_impossible
      (t-1) K e (by omega) he hp4)
  · have hbit := DecimalDigits.carry_bounded q K hq.2.2.1 K (Nat.le_refl K)
    have ho : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_neg hn] at hw
      exact hw
    have hp7 := extend_six (columnSum d L) 4 10 16 5 12 7 hp
    have hip7 := ((headTenSelected% image_seven) q K L d (by omega) hcols).trans hp7
    obtain ⟨hzero,htail⟩ := growing_four_ten_sixteen_seven_tail
      (columnSum d L 6) K q hq (by omega) ho hip7
    obtain ⟨a,b,_rest,ha,hb,hs,_hrest⟩ :=
      growing_four_ten_sixteen_seven_source (columnSum d L 6) _ htail
    have h1 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have h2 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
    have h3 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
    have h4 := congrArg (fun xs : List Nat => xs.getD 3 0) hs
    have h5 := congrArg (fun xs : List Nat => xs.getD 4 0) hs
    change q 1=6 at h1
    change q 2=9 at h2
    change q 3=15 at h3
    change q 4=6+9*a at h4
    change q 5=1+9*b at h5
    have hsource : wordPrefix q 6=[13,6,9,15,6+9*a,1+9*b] := by
      change [q 0,q 1,q 2,q 3,q 4,q 5]=[13,6,9,15,6+9*a,1+9*b]
      rw [hzero,h1,h2,h3,h4,h5]
    exact ⟨e,K,a,b,he,by omega,hKL,hw,hcols,ho,ha,hb,hsource,htail,by omega⟩

structure HeadEighteenTenEarlierHistory
    (t L : Nat) (r : Nat → Nat) : Prop where
  original_actual : Canonical (orbit 196 t) r L
  source_prefix : wordPrefix (columnSum r L) 6=[18,3,7,5,10,10]
  source_width : 10≤L
  source_age : 4≤t
  earlier : ∃ u v w x K,
    Canonical (orbit 196 (t-1)) u L ∧
    Canonical (orbit 196 (t-2)) v L ∧
    Canonical (orbit 196 (t-3)) w K ∧
    Canonical (orbit 196 (t-4)) x K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum u L) L=L ∧
    nextWidth (columnSum v L) L=L ∧
    nextWidth (columnSum w K) K=L ∧
    nextWidth (columnSum x K) K=K ∧
    (∀ i, i<L → nextColumns (columnSum u L) L i=columnSum r L i) ∧
    (∀ i, i<L → nextColumns (columnSum v L) L i=columnSum u L i) ∧
    (∀ i, i<L → nextColumns (columnSum w K) K i=columnSum v L i) ∧
    (∀ i, i<K → nextColumns (columnSum x K) K i=columnSum w K i) ∧
    DecimalDigits.carry (columnSum u L) L=0 ∧
    DecimalDigits.carry (columnSum v L) L=0 ∧
    DecimalDigits.carry (columnSum w K) K=1 ∧
    DecimalDigits.carry (columnSum x K) K=0 ∧
    wordPrefix (columnSum u L) 6=[9,1,13,12,4,15] ∧
    wordPrefix (columnSum v L) 6=[4,10,16,5,12,7] ∧
    wordPrefix (columnSum w K) 6=[13,6,9,15,15,10] ∧
    wordPrefix (columnSum x K) 6=[6,13,9,7,7,15] ∧
    NoOverflow [18,3,7,5,10,10] (wordPrefix (columnSum u L) 6) 0 0 ∧
    NoOverflow [9,1,13,12,4,15] (wordPrefix (columnSum v L) 6) 0 0 ∧
    OverflowTail [10,16,5,12,7,columnSum v L 6]
      (segment (columnSum w K) 1 6) 13 1 1 ∧
    NoOverflow [13,6,9,15,15,10] (wordPrefix (columnSum x K) 6) 0 0 ∧
    t-1<t ∧ t-2<t-1 ∧ t-3<t-2 ∧ t-4<t-3

theorem actual_head_eighteen_ten_earlier_history
    (t L : Nat) (r : Nat → Nat) (hL : 6≤L)
    (hr : Canonical (orbit 196 t) r L)
    (hp : wordPrefix (columnSum r L) 6=[18,3,7,5,10,10]) :
    HeadEighteenTenEarlierHistory t L r := by
  have ha : Admissible L (columnSum r L) := canonical_admissible _ _ _ hr
  have h0 : columnSum r L 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum r L 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : columnSum r L 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : columnSum r L 3=5 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h5 : columnSum r L 5=10 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL10 : 10≤L := by
    apply Classical.byContradiction
    intro hsmall
    have hcases : L=6 ∨ L=7 ∨ L=8 ∨ L=9 := by omega
    rcases hcases with h6 | h7 | h8 | h9
    · have hidx : L-1-0=5 := by omega
      have href := ha.2.2.2.1 0 (by omega)
      rw [hidx,h0,h5] at href
      omega
    · have hidx : L-1-1=5 := by omega
      have href := ha.2.2.2.1 1 (by omega)
      rw [hidx,h1,h5] at href
      omega
    · have hidx : L-1-2=5 := by omega
      have href := ha.2.2.2.1 2 (by omega)
      rw [hidx,h2,h5] at href
      omega
    · have hidx : L-1-3=5 := by omega
      have href := ha.2.2.2.1 3 (by omega)
      rw [hidx,h3,h5] at href
      omega
  have hmodeR : ∀ q K, Admissible K q → 6≤K →
      wordPrefix (nextColumns q K) 6=[18,3,7,5,10,10] →
      DecimalDigits.carry q K=0 := by
    intro q K hq _hK hip
    have hh := congrArg (fun xs : List Nat => xs.getD 0 0) hip
    change nextColumns q K 0=18 at hh
    exact forward_head_gt_ten_nongrowing q K hq (by omega)
  obtain ⟨u,hu,hwu,hmapUR,hu0,hrelUR,hageU⟩ :=
    actual_nongrowing_six_predecessor t L [18,3,7,5,10,10] r
      (by omega) hr hp hmodeR
  have hpu := eighteen_three_seven_five_ten_ten_nongrowing_source _ hrelUR
  have hmodeU : ∀ q K, Admissible K q → 6≤K →
      wordPrefix (nextColumns q K) 6=[9,1,13,12,4,15] →
      DecimalDigits.carry q K=0 := by
    intro q K hq hK hip
    have hfalse : ∀ s, OverflowTail [1,13,12,4,15] s 18 1 1 → False := by
      intro s h
      obtain ⟨A,z,_rest,_hs,_hA,hz,hy,hemit,_tail⟩ := overflow_uncons h
      have hbound := growing_output_bounds 9 1 1 A z (by decide) hz hy hemit
      omega
    exact short_forward_nongrowing 9 [1,13,12,4,15]
      (by decide) (by decide) hfalse q K hq hK hip
  obtain ⟨v,hv,hwv,hmapVU,hv0,hrelVU,hageV⟩ :=
    actual_nongrowing_six_predecessor (t-1) L [9,1,13,12,4,15] u
      (by omega) hu hpu hmodeU
  have ht2 : (t-1)-1=t-2 := by omega
  have hvActual : Canonical (orbit 196 (t-2)) v L := by
    simpa only [ht2] using hv
  have hpv := nine_one_thirteen_twelve_four_fifteen_nongrowing_source _ hrelVU
  obtain ⟨w,K,a,b,hw,hK,hKL,hww,hmapWV,hw1,haBit,hbBit,hpw,hrelWV,hageW⟩ :=
    actual_four_ten_sixteen_seven_growing_predecessor
      (t-2) L v hL10 hvActual hpv
  have ht3 : (t-2)-1=t-3 := by omega
  have hwActual : Canonical (orbit 196 (t-3)) w K := by
    simpa only [ht3] using hw
  have hmodeW : ∀ q J, Admissible J q → 6≤J →
      wordPrefix (nextColumns q J) 6=[13,6,9,15,6+9*a,1+9*b] →
      DecimalDigits.carry q J=0 := by
    intro q J hq _hJ hip
    have hh := congrArg (fun xs : List Nat => xs.getD 0 0) hip
    change nextColumns q J 0=13 at hh
    exact forward_head_gt_ten_nongrowing q J hq (by omega)
  obtain ⟨x,hx,hwx,hmapXW,hx0,hrelXW,hageX⟩ :=
    actual_nongrowing_six_predecessor (t-3) K
      [13,6,9,15,6+9*a,1+9*b] w (by omega) hwActual hpw hmodeW
  have ht4 : (t-3)-1=t-4 := by omega
  have hxActual : Canonical (orbit 196 (t-4)) x K := by
    simpa only [ht4] using hx
  rcases thirteen_six_nine_fifteen_nongrowing_source
    a b haBit hbBit _ hrelXW with hdead | hpx
  · obtain ⟨_rest,hs⟩ := hdead
    have hp4 := congrArg (fun xs : List Nat => xs.take 4) hs
    change wordPrefix (columnSum x K) 4=[6,13,4,7] at hp4
    exact False.elim (actual_six_thirteen_four_seven_impossible
      (t-4) K x (by omega) hxActual hp4)
  · obtain ⟨ha1,hb1⟩ := actual_six_thirteen_last_bits
      (t-4) K a b x (by omega) haBit hbBit hxActual hpx
    have hpwExact : wordPrefix (columnSum w K) 6=[13,6,9,15,15,10] := by
      simpa only [ha1,hb1,Nat.mul_one,Nat.reduceAdd] using hpw
    have hpxExact : wordPrefix (columnSum x K) 6=[6,13,9,7,7,15] := by
      simpa only [ha1,hb1,Nat.mul_one,Nat.reduceAdd] using hpx
    have hrelXWExact : NoOverflow [13,6,9,15,15,10]
        (wordPrefix (columnSum x K) 6) 0 0 := by
      simpa only [ha1,hb1,Nat.mul_one,Nat.reduceAdd] using hrelXW
    refine
      { original_actual := hr
        source_prefix := hp
        source_width := hL10
        source_age := by omega
        earlier := ?_ }
    exact ⟨u,v,w,x,K,hu,hvActual,hwActual,hxActual,hK,hKL,
      hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
      hu0,hv0,hw1,hx0,hpu,hpv,hpwExact,hpxExact,
      hrelUR,hrelVU,hrelWV,hrelXWExact,
      hageU,by omega,by omega,by omega⟩

theorem refine_actual_head_eighteen_zero_zero_ten_history
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenEarlierHistory t R r) := by
  refine ⟨old,?_⟩
  intro hc hd hx hy
  obtain ⟨hz0,hv1,hw1⟩ :=
    (refine_actual_head_eighteen_zero_zero_fifth_bit
      t R K c d x y z v w n r q hr old).2 hc hd hx hy
  refine ⟨hz0,hv1,hw1,?_⟩
  rcases old.alternatives with h00 | h01 | h10
  · have hp : wordPrefix (columnSum r R) 6=[18,3,7,5,10,10] := by
      simpa only [hx,hy,hz0,hv1,hw1,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.reduceAdd] using h00.2.2.1
    exact actual_head_eighteen_ten_earlier_history t R r old.source_width hr hp
  · have hd1 := h01.2.1
    omega
  · have hc1 := h10.1
    omega

end Actual196HeadEighteenZeroZeroTenEarlierHistory

#print axioms Actual196HeadEighteenZeroZeroTenEarlierHistory.actual_head_eighteen_ten_earlier_history
#print axioms Actual196HeadEighteenZeroZeroTenEarlierHistory.refine_actual_head_eighteen_zero_zero_ten_history
