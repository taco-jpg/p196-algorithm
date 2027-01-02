import Lean
import P196.Actual196ThreeLargeSecondObstruction
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness

/-!
The SAME actual [6,12,14,9] ancestor has two retained incoming modes.
Its nongrowing predecessor is [3,6,7,4].
Its growing predecessor is forced to [15,6,17,10], whose SAME
nongrowing predecessor is [7,13,8,5]. No remaining branch is excluded.
All scalar inversions and growing balances use accepted public APIs.
-/
namespace Actual196SixTwelveFourteenNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196ThreeLargeSecondObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem seven_large_nongrowing_head
    (V U W : Nat) (hV : 13≤V) (hV17 : V≤17) (s : List Nat)
    (h : NoOverflow [7,V,U,W] s 0 0) :
    s.getD 0 0=3 ∧ 13≤s.getD 1 0 := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz1,hAc⟩ := nongrowing_inverse_unique 7 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=3 at hAeq
  change z=1 at hz1
  rw [hAc,hz1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,_hwbit,_hBc⟩ := nongrowing_inverse_unique V B 0 1 w
    (by omega) hV17 (by omega) hB (by decide) hw hy1 he1
  have hBlarge : 13≤B := by omega
  rw [hs0,hs1,hAeq]
  exact ⟨rfl,hBlarge⟩

private theorem actual_seven_large_growing_frame
    (t L V U W : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hV : 13≤V) (hV17 : V≤17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,V,U,W]) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      columnSum e K 0=16 ∧
      OverflowTail [V,U,W] (segment (columnSum e K) 1 3) 16 1 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hm⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hm).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [7,V,U,W] ha hK ho hip
    obtain ⟨h0,h1⟩ := seven_large_nongrowing_head V U W hV hV17 _ hno
    change q 0=3 at h0
    change 13≤q 1 at h1
    have hp2 : wordPrefix (columnSum e K) 2=[3,q 1] := by
      change [q 0,q 1]=_
      rw [h0]
    exact False.elim (actual_three_large_second_impossible
      (t-1) K (q 1) e (by omega) h1 he hp2)
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,ho] using hw
    obtain ⟨h0,htail⟩ := growing_four_frame 7 V U W
      (by decide) (by decide) q K ha hK ho1 hip
    exact ⟨e,K,he,hK,hKL,hw,hm,ho1,h0,htail⟩

private theorem actual_seven_seventeen_impossible
    (t L U W : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,17,U,W]) : False := by
  obtain ⟨_e,_K,_he,_hK,_hKL,_hw,_hm,_ho,_h0,htail⟩ :=
    actual_seven_large_growing_frame t L 17 U W d hL
      (by decide) (by decide) hd hp
  obtain ⟨A,z,_s1,_hs0,_hA,hz,_hy0,he0,_tail0⟩ := overflow_uncons htail
  have hsmall : lowDigit A 1<10 := Nat.mod_lt _ (by decide)
  have hbase : lowDigit 16 z=6+z := by
    simp only [SevenColumn.lowDigit]
    omega
  rw [hbase] at he0
  omega

private theorem thirteen_small_growing_false
    (V U : Nat) (hsmall : V≤4 ∨ (V=8 ∧ U=0)) (s : List Nat)
    (h : OverflowTail [13,V,U] s 16 1 1) : False := by
  obtain ⟨A,z,_s1,_hs0,hA,hz,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,_hs1,hB,hw,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 7 6 1 A z w
    (by decide) (by decide) (by decide) hA hz hw hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  rcases hsmall with hV | ⟨hV,hU⟩
  · have hb := growing_output_bounds 6 z V B w hz hw hy1 he1
    omega
  · rw [hV] at he1
    obtain ⟨hBeq,hBc⟩ := growing_source_balance 6 2 z B w r
      (by decide) (by decide) hz hB hw hr hy1 he1 hy2
    rw [hAc,hBc,hBeq,hU] at he2
    rw [hBeq] at hy2
    have hb := growing_output_bounds 2 w 0 C r hw hr hy2 he2
    omega

private theorem actual_seven_thirteen_small_impossible
    (t L V U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hsmall : V≤4 ∨ (V=8 ∧ U=0))
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[7,13,V,U]) : False := by
  obtain ⟨_e,_K,_he,_hK,_hKL,_hw,_hm,_ho,_h0,htail⟩ :=
    actual_seven_large_growing_frame t L 13 V U d hL
      (by decide) (by decide) hd hp
  exact thirteen_small_growing_false V U hsmall _ htail

private theorem fifteen_fifteen_nongrowing_head
    (U W : Nat) (s : List Nat)
    (h : NoOverflow [15,15,U,W] s 0 0) :
    s.getD 0 0=7 ∧ s.getD 1 0=17 := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz1,hAc⟩ := nongrowing_inverse_unique 15 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=7 at hAeq
  change z=1 at hz1
  rw [hAc,hz1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,_hw1,_hBc⟩ := nongrowing_inverse_unique 15 B 0 1 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  change B=17 at hBeq
  rw [hs0,hs1,hAeq,hBeq]
  exact ⟨rfl,rfl⟩

private theorem fifteen_six_bit_nongrowing_source
    (b U : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [15,6,8+9*b,U] s 0 0) :
    ∃ D, s=[7,13,3+5*b,D] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz1,hAc⟩ := nongrowing_inverse_unique 15 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=7 at hAeq
  change z=1 at hz1
  rw [hAc,hz1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hw0,hBc⟩ := nongrowing_inverse_unique 6 B 0 1 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  change B=13 at hBeq
  change w=0 at hw0
  rw [hBc,hw0] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,_hrbit,_hCc⟩ := nongrowing_inverse_unique (8+9*b) C 1 0 r
    (by omega) (by omega) (by omega) hC (by decide) hr hy2 he2
  have hCvalue : C=3+5*b := by
    have hbit : b=0 ∨ b=1 := by omega
    rcases hbit with rfl | rfl <;> omega
  obtain ⟨D,_v,_s4,hs3,_hD,_hv,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  exact ⟨D,by rw [hs0,hs1,hs2,hs3,hAeq,hBeq,hCvalue]⟩

private theorem fifteen_six_seventeen_bit_nongrowing_source
    (c : Nat) (hc : c<2) (s : List Nat)
    (h : NoOverflow [15,6,17,1+9*c] s 0 0) :
    s=[7,13,8,5*c] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz1,hAc⟩ := nongrowing_inverse_unique 15 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=7 at hAeq
  change z=1 at hz1
  rw [hAc,hz1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hw0,hBc⟩ := nongrowing_inverse_unique 6 B 0 1 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  change B=13 at hBeq
  change w=0 at hw0
  rw [hBc,hw0] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,hr0,hCc⟩ := nongrowing_inverse_unique 17 C 1 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 he2
  change C=8 at hCeq
  change r=0 at hr0
  rw [hCc,hr0] at tail2
  obtain ⟨D,v,_s4,hs3,hD,hv,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDeq,_hvbit,_hDc⟩ := nongrowing_inverse_unique (1+9*c) D 0 0 v
    (by omega) (by omega) (by omega) hD (by decide) hv hy3 he3
  have hDvalue : D=5*c := by
    have hbit : c=0 ∨ c=1 := by omega
    rcases hbit with rfl | rfl <;> omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hAeq,hBeq,hCeq,hDvalue]

private theorem actual_fifteen_bit_family_restrict
    (t L a b c : Nat) (d : Nat → Nat) (hL : 5≤L)
    (ha : a<2) (hb : b<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[15,6+9*a,8+9*b,1+9*c]) :
    a=0 ∧ b=1 ∧ c=1 ∧ ∃ (e : Nat → Nat) (K : Nat),
      5≤K ∧ t-1<t ∧
      SameNongrowingFourStep t L d e K [15,6,17,10] [7,13,8,5] := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[15,6+9*a,8+9*b,1+9*c] →
      DecimalDigits.carry q K=0 := by
    intro q K hq _hK hprefix
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
    change nextColumns q K 0=15 at h0
    exact forward_head_gt_ten_nongrowing q K hq (by omega)
  obtain ⟨e,K,he,hKL,hw,hm,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 15 (6+9*a) (8+9*b) (1+9*c)
      d hL hd hp hmode
  have ha0 : a=0 := by
    by_cases hzero : a=0
    · exact hzero
    · have ha1 : a=1 := by omega
      have hbad : NoOverflow [15,15,8+9*b,1+9*c]
          (wordPrefix (columnSum e K) 4) 0 0 := by
        simpa only [ha1] using hno
      obtain ⟨h0,h1⟩ := fifteen_fifteen_nongrowing_head (8+9*b) (1+9*c) _ hbad
      change columnSum e K 0=7 at h0
      change columnSum e K 1=17 at h1
      have hprefix : wordPrefix (columnSum e K) 4=
          [7,17,columnSum e K 2,columnSum e K 3] := by
        change [columnSum e K 0,columnSum e K 1,columnSum e K 2,columnSum e K 3]=_
        rw [h0,h1]
      exact False.elim (actual_seven_seventeen_impossible
        (t-1) K (columnSum e K 2) (columnSum e K 3) e (by omega) he hprefix)
  have hno0 : NoOverflow [15,6,8+9*b,1+9*c]
      (wordPrefix (columnSum e K) 4) 0 0 := by
    simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hno
  obtain ⟨D,hsource⟩ := fifteen_six_bit_nongrowing_source b (1+9*c) hb _ hno0
  have hb1 : b=1 := by
    by_cases hb0 : b=0
    · have hbad : wordPrefix (columnSum e K) 4=[7,13,3,D] := by
        simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hsource
      exact False.elim (actual_seven_thirteen_small_impossible
        (t-1) K 3 D e (by omega) (Or.inl (by decide)) he hbad)
    · omega
  have hno1 : NoOverflow [15,6,17,1+9*c]
      (wordPrefix (columnSum e K) 4) 0 0 := by
    simpa only [hb1] using hno0
  have hsource1 := fifteen_six_seventeen_bit_nongrowing_source c hc _ hno1
  have hc1 : c=1 := by
    by_cases hc0 : c=0
    · have hbad : wordPrefix (columnSum e K) 4=[7,13,8,0] := by
        simpa only [hc0,Nat.mul_zero] using hsource1
      exact False.elim (actual_seven_thirteen_small_impossible
        (t-1) K 8 0 e (by omega) (Or.inr ⟨rfl,rfl⟩) he hbad)
    · omega
  have hpfix : wordPrefix (columnSum d L) 4=[15,6,17,10] := by
    simpa only [ha0,hb1,hc1,Nat.mul_zero,Nat.add_zero] using hp
  have hsfix : wordPrefix (columnSum e K) 4=[7,13,8,5] := by
    simpa only [hc1] using hsource1
  have hnofix : NoOverflow [15,6,17,10] (wordPrefix (columnSum e K) 4) 0 0 := by
    simpa only [hc1] using hno1
  exact ⟨ha0,hb1,hc1,e,K,by omega,by omega,he,hKL,hw,hm,ho,hpfix,hsfix,hnofix⟩

private theorem six_twelve_fourteen_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,12,14,9] s 0 0) :
    s=[3,6,7,4] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz0,hAc⟩ := nongrowing_inverse_unique 6 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=3 at hAeq
  change z=0 at hz0
  rw [hAc,hz0] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hw0,hBc⟩ := nongrowing_inverse_unique 12 B 0 0 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  change B=6 at hBeq
  change w=0 at hw0
  rw [hBc,hw0] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,hr0,hCc⟩ := nongrowing_inverse_unique 14 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 he2
  change C=7 at hCeq
  change r=0 at hr0
  rw [hCc,hr0] at tail2
  obtain ⟨D,v,_s4,hs3,hD,hv,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDeq,_hv1,_hDc⟩ := nine_zero_ports D v hD hv hy3 he3
  cases tail3
  rw [hs0,hs1,hs2,hs3,hAeq,hBeq,hCeq,hDeq]

private theorem six_twelve_fourteen_nine_growing_source
    (s : List Nat) (h : OverflowTail [12,14,9] s 15 1 1) :
    ∃ a b c n, a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧
      s=[6+9*a,8+9*b,1+9*c] ∧
      SevenColumn.carry (6+9*a) 1=a ∧
      SevenColumn.carry (8+9*b) a=b ∧
      SevenColumn.carry (1+9*c) b=c ∧
      SevenColumn.carry (1+9*c) n=c := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 6 6 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBc⟩ := growing_source_balance 6 8 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [hAc,hBc,hBeq] at he2
  rw [hBeq] at hy2
  obtain ⟨hCeq,hCc⟩ := growing_source_balance 8 1 b C c n
    (by decide) (by decide) hb hC hc hn hy2 he2 hy3
  rw [hAeq] at hAc
  rw [hBeq] at hBc
  rw [hCeq] at hCc hy3
  cases tail2
  exact ⟨a,b,c,n,ha,hb,hc,hn,
    by rw [hs0,hs1,hs2,hAeq,hBeq,hCeq],hAc,hBc,hCc,hy3⟩

private theorem six_twelve_fourteen_nine_width
    (L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hp : wordPrefix (columnSum d L) 4=[6,12,14,9]) : 7≤L := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change columnSum d L 1=12 at h1
  change columnSum d L 2=14 at h2
  change columnSum d L 3=9 at h3
  have hnot5 : L≠5 := by
    intro h
    subst L
    have hs := columnSum_symmetric d 5 1 (by decide)
    change columnSum d 5 1=columnSum d 5 3 at hs
    omega
  have hnot6 : L≠6 := by
    intro h
    subst L
    have hs := columnSum_symmetric d 6 2 (by decide)
    change columnSum d 6 2=columnSum d 6 3 at hs
    omega
  omega

def SixTwelveFourteenNineHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  0<t ∧ 7≤L ∧ wordPrefix (columnSum d L) 4=[6,12,14,9] ∧
    ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[3,6,7,4] ∧
      NoOverflow [6,12,14,9] (wordPrefix (columnSum e K) 4) 0 0) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[15,6,17,10] ∧
      OverflowTail [12,14,9] (segment (columnSum e K) 1 3) 15 1 1 ∧
      ∃ (n : Nat) (f : Nat → Nat) (J : Nat),
        n<2 ∧ SevenColumn.carry 6 1=0 ∧ SevenColumn.carry 17 0=1 ∧
        SevenColumn.carry 10 1=1 ∧ SevenColumn.carry 10 n=1 ∧
        6≤J ∧ (t-1)-1<t-1 ∧
        SameNongrowingFourStep (t-1) K e f J [15,6,17,10] [7,13,8,5]))

theorem actual_six_twelve_fourteen_nine_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,12,14,9]) :
    SixTwelveFourteenNineHistory t L d := by
  have hL7 := six_twelve_fourteen_nine_width L d hL hp
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hm⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip := (image_four q K L d (by omega) hm).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [6,12,14,9] ha (by omega) ho hip
    have hs := six_twelve_fourteen_nine_nongrowing_source _ hno
    exact ⟨ht,hL7,hp,e,K,he,hK,by omega,hw,hm,Or.inl ⟨ho,hKL,hs,hno⟩⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,ho] using hw
    obtain ⟨h0,htail⟩ := growing_four_frame 6 12 14 9
      (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨a,b,c,n,hab,hbb,hcb,hn,hshape,hcarryA,hcarryB,hcarryC,hterminal⟩ :=
      six_twelve_fourteen_nine_growing_source _ htail
    have hsource : wordPrefix q 4=[15,6+9*a,8+9*b,1+9*c] := by
      change q 0 :: segment q 1 3=_
      rw [h0,hshape]
    obtain ⟨ha0,hb1,hc1,f,J,_hJ,hage,hstep⟩ :=
      actual_fifteen_bit_family_restrict (t-1) K a b c e (by omega)
        hab hbb hcb he hsource
    have hsfix : wordPrefix q 4=[15,6,17,10] := by
      simpa only [ha0,hb1,hc1,Nat.mul_zero,Nat.add_zero] using hsource
    have hJ6 : 6≤J := by
      have hJK := hstep.2.1
      omega
    have hca : SevenColumn.carry 6 1=0 := by
      simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hcarryA
    have hcb : SevenColumn.carry 17 0=1 := by
      simpa only [ha0,hb1] using hcarryB
    have hcc : SevenColumn.carry 10 1=1 := by
      simpa only [hb1,hc1] using hcarryC
    have hct : SevenColumn.carry 10 n=1 := by
      simpa only [hc1] using hterminal
    exact ⟨ht,hL7,hp,e,K,he,hK,by omega,hw,hm,Or.inr
      ⟨ho1,hKL,hsfix,htail,n,f,J,hn,hca,hcb,hcc,hct,hJ6,hage,hstep⟩⟩

end Actual196SixTwelveFourteenNineHistory

#print axioms Actual196SixTwelveFourteenNineHistory.actual_six_twelve_fourteen_nine_history
