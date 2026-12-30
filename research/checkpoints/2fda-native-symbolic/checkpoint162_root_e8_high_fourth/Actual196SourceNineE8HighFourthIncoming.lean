import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196OneGrowthFirstHitSeventeenLowFixedObstructions

/-!
The high-fourth E8 arm retains three genuine nongrowing predecessors
and forces the following predecessor to grow. Every row remains an actual
196 canonical row, with its original complete transition map.
The proposed chain was also present as an unformalized Construction note.
Private image/uncons/balance helpers are reused with attribution and carry
no separate novelty claim. This statement does not eliminate the whole arm.
-/
namespace Actual196SourceNineE8HighFourthIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196OneGrowthFirstHitSeventeenLowFixedObstructions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000



private theorem image_six
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]

private theorem nine_one_growing_false
    (s : List Nat) (h : OverflowTail [1] s 18 1 1) : False := by
  obtain ⟨a,z,_s,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 9 1 1 a z (by decide) hz hy he
  omega

private theorem four_ten_ten_eight_width
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [4,10,10,8,16,14]) :
    11 ≤ L := by
  by_cases hlarge : 11 ≤ L
  · exact hlarge
  · have ha := canonical_admissible _ _ _ hd
    have hmirror := ha.2.2.2.1 5 (by omega)
    have h0 : columnSum d L 0=4 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 : columnSum d L 1=10 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : columnSum d L 2=10 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : columnSum d L 3=8 := congrArg (fun s : List Nat => s.getD 3 0) hp
    have h4 : columnSum d L 4=16 := congrArg (fun s : List Nat => s.getD 4 0) hp
    have h5 : columnSum d L 5=14 := congrArg (fun s : List Nat => s.getD 5 0) hp
    have hcases : L=6 ∨ L=7 ∨ L=8 ∨ L=9 ∨ L=10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,h0,h1,h2,h3,h4,h5] at hmirror <;> omega

private theorem four_ten_ten_eight_sixteen_growing_false
    (xs : List Nat) (h : OverflowTail [10,10,8,16] xs 13 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨u0,hu0,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,haLow⟩ := growing_source_balance 4 6 1 a p u0
    (by decide) (by decide) (by decide) ha hp hu0 hy0 he0 hr0
  rw [haLow,haEq] at tail0
  obtain ⟨b,q,_s2,_hs1,hb,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨u1,hu1,hr1⟩ := tail1.outer_carry
  obtain ⟨hbEq,hbLow⟩ := growing_source_balance 6 4 p b q u1
    (by decide) (by decide) hp hb hq hu1 hy1 he1 hr1
  rw [hbLow,hbEq] at tail1
  obtain ⟨c,r,_s3,_hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hr2⟩ := tail2.outer_carry
  obtain ⟨hcEq,hcLow⟩ := growing_source_balance 4 4 q c r u2
    (by decide) (by decide) hq hc hr hu2 hy2 he2 hr2
  rw [hcLow,hcEq] at tail2
  obtain ⟨d,z,_s4,_hs3,_hd,hz,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hbound := growing_output_bounds 4 r 16 d z hr hz hy3 he3
  omega


private theorem eighteen_two_three_high_nongrowing_source
    (xs : List Nat) (h : NoOverflow [18,2,3,17,8,0] xs 0 0) :
    xs = [9,1,1,18,13,9] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=9 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=1 ∧ z1=0 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=1 ∧ z2=1 ∧ SevenColumn.carry a2 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=18 ∧ z3=1 ∧ SevenColumn.carry a3 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  rw [hf3.2.2,hf3.2.1] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hf4 : a4=13 ∧ z4=1 ∧ SevenColumn.carry a4 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 he4 ⊢
    omega
  rw [hf4.2.2,hf4.2.1] at tail4
  obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hf5 : a5=9 ∧ z5=1 ∧ SevenColumn.carry a5 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5 ⊢
    omega
  cases tail5
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hf0.1,hf1.1,hf2.1,hf3.1,hf4.1,hf5.1]


private theorem nine_one_one_high_nongrowing_source
    (xs : List Nat) (h : NoOverflow [9,1,1,18,13,9] xs 0 0) :
    xs = [4,10,10,8,16,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=4 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=10 ∧ z1=1 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=10 ∧ z2=0 ∧ SevenColumn.carry a2 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=8 ∧ z3=1 ∧ SevenColumn.carry a3 1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  rw [hf3.2.2,hf3.2.1] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hf4 : a4=16 ∧ z4=1 ∧ SevenColumn.carry a4 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 he4 ⊢
    omega
  rw [hf4.2.2,hf4.2.1] at tail4
  obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hf5 : a5=14 ∧ z5=0 ∧ SevenColumn.carry a5 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5 ⊢
    omega
  cases tail5
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hf0.1,hf1.1,hf2.1,hf3.1,hf4.1,hf5.1]


private theorem four_ten_ten_eight_nongrowing_source
    (xs : List Nat) (h : NoOverflow [4,10,10,8,16,14] xs 0 0) :
    xs = [2,5,5,4,8,7] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=2 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=5 ∧ z1=0 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=5 ∧ z2=0 ∧ SevenColumn.carry a2 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=4 ∧ z3=0 ∧ SevenColumn.carry a3 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  rw [hf3.2.2,hf3.2.1] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hf4 : a4=8 ∧ z4=0 ∧ SevenColumn.carry a4 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 he4 ⊢
    omega
  rw [hf4.2.2,hf4.2.1] at tail4
  obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hf5 : a5=7 ∧ z5=0 ∧ SevenColumn.carry a5 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5 ⊢
    omega
  cases tail5
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hf0.1,hf1.1,hf2.1,hf3.1,hf4.1,hf5.1]


private theorem two_five_five_nongrowing_source
    (xs : List Nat) (h : NoOverflow [2,5,5] xs 0 0) :
    xs = [1,2,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=1 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=2 ∧ z1=1 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=12 ∧ z2=0 ∧ SevenColumn.carry a2 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  cases tail2
  rw [hs0,hs1,hs2,hf0.1,hf1.1,hf2.1]


private theorem two_five_five_four_eight_seven_growing_source
    (xs : List Nat) (h : OverflowTail [5,5,4,8,7] xs 11 1 1) :
    ∃ p q r s n, p<2 ∧ q<2 ∧ r<2 ∧ s<2 ∧ n<2 ∧
      xs=[3+9*p,2+9*q,2+9*r,6+9*s,1+9*n] := by
  obtain ⟨a,p,_s1,heq0,ha,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨u0,hu0,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,haLow⟩ := growing_source_balance 2 3 1 a p u0
    (by decide) (by decide) (by decide) ha hp hu0 hy0 hv0 hr0
  rw [haLow,haEq] at tail0
  obtain ⟨b,q,_s2,heq1,hb,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨u1,hu1,hr1⟩ := tail1.outer_carry
  obtain ⟨hbEq,hbLow⟩ := growing_source_balance 3 2 p b q u1
    (by decide) (by decide) hp hb hq hu1 hy1 hv1 hr1
  rw [hbLow,hbEq] at tail1
  obtain ⟨c,r,_s3,heq2,hc,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hr2⟩ := tail2.outer_carry
  obtain ⟨hcEq,hcLow⟩ := growing_source_balance 2 2 q c r u2
    (by decide) (by decide) hq hc hr hu2 hy2 hv2 hr2
  rw [hcLow,hcEq] at tail2
  obtain ⟨d,s,_s4,heq3,hd,hs,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hr3⟩ := tail3.outer_carry
  obtain ⟨hdEq,hdLow⟩ := growing_source_balance 2 6 r d s u3
    (by decide) (by decide) hr hd hs hu3 hy3 hv3 hr3
  rw [hdLow,hdEq] at tail3
  obtain ⟨e,n,_s5,heq4,he,hn,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨u4,hu4,hr4⟩ := tail4.outer_carry
  obtain ⟨heEq,heLow⟩ := growing_source_balance 6 1 s e n u4
    (by decide) (by decide) hs he hn hu4 hy4 hv4 hr4
  cases tail4
  refine ⟨p,q,r,s,n,hp,hq,hr,hs,hn,?_⟩
  rw [heq0,heq1,heq2,heq3,heq4,haEq,hbEq,hcEq,hdEq,heEq]


def HighFourthGrowingSource (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ G K p q r s n,
    Canonical (orbit 196 (t-1)) G K ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum G K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum G K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum G K) K=1 ∧
    p<2 ∧ q<2 ∧ r<2 ∧ s<2 ∧ n<2 ∧
    wordPrefix (columnSum G K) 6=[11,3+9*p,2+9*q,2+9*r,6+9*s,1+9*n] ∧
    OverflowTail [5,5,4,8,7] (segment (columnSum G K) 1 5) 11 1 1

theorem actual_two_five_five_four_eight_seven_growing_source
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,5,5,4,8,7]) :
    HighFourthGrowingSource t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨G,K,hG,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let g := columnSum G K
  have hgAdm : Admissible K g := canonical_admissible _ _ _ hG
  change nextWidth g K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_six g K L d (by omega) hcols).trans hp
  have hg : DecimalDigits.carry g K=1 := by
    have hbit := DecimalDigits.carry_bounded g K hgAdm.2.2.1 K (by omega)
    by_cases hn : DecimalDigits.carry g K=0
    · have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
      have hip3 : wordPrefix (nextColumns g K) 3=[2,5,5] := by
        exact congrArg (List.take 3) hip
      have hno := nongrowing_prefix g K 3 [2,5,5] hgAdm (by omega) hn hip3
      have hs := two_five_five_nongrowing_source _ hno
      exact False.elim (actual_one_two_large_impossible
        (t-1) K 12 G (by omega) (by decide) hG hs)
    · omega
  have hKL : K+1=L := by simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hw
  obtain ⟨hfirst,htail⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      2 [5,5,4,8,7] g K hgAdm (by change 6≤K; omega) hg hip
  change g 0=11 at hfirst
  change OverflowTail [5,5,4,8,7] (segment g 1 5) 11 1 1 at htail
  obtain ⟨p,q,r,s,n,hpBit,hq,hr,hs,hn,hvals⟩ :=
    two_five_five_four_eight_seven_growing_source _ htail
  have hpre : wordPrefix g 6=[11,3+9*p,2+9*q,2+9*r,6+9*s,1+9*n] := by
    change [g 1,g 2,g 3,g 4,g 5]=[3+9*p,2+9*q,2+9*r,6+9*s,1+9*n] at hvals
    change g 0 :: [g 1,g 2,g 3,g 4,g 5]=[11,3+9*p,2+9*q,2+9*r,6+9*s,1+9*n]
    rw [hfirst]
    exact congrArg (List.cons 11) hvals
  exact ⟨G,K,p,q,r,s,n,hG,by omega,hKL,hw,hcols,hg,
    hpBit,hq,hr,hs,hn,hpre,htail⟩


def E8HighFourthIncomingAncestry (t L : Nat) (B : Nat → Nat) : Prop :=
  11≤L ∧
  ∃ C K, Canonical (orbit 196 (t-1)) C K ∧ K=L ∧
    nextWidth (columnSum C K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum C K) K i=columnSum B L i) ∧
    DecimalDigits.carry (columnSum C K) K=0 ∧
    wordPrefix (columnSum C K) 6=[9,1,1,18,13,9] ∧
    NoOverflow [18,2,3,17,8,0] (wordPrefix (columnSum C K) 6) 0 0 ∧
    ∃ D J, Canonical (orbit 196 (t-2)) D J ∧ J=K ∧
      nextWidth (columnSum D J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum D J) J i=columnSum C K i) ∧
      DecimalDigits.carry (columnSum D J) J=0 ∧
      wordPrefix (columnSum D J) 6=[4,10,10,8,16,14] ∧
      NoOverflow [9,1,1,18,13,9] (wordPrefix (columnSum D J) 6) 0 0 ∧
      ∃ E V, Canonical (orbit 196 (t-3)) E V ∧ V=J ∧
        nextWidth (columnSum E V) V=J ∧
        (∀ i, i<J → nextColumns (columnSum E V) V i=columnSum D J i) ∧
        DecimalDigits.carry (columnSum E V) V=0 ∧
        wordPrefix (columnSum E V) 6=[2,5,5,4,8,7] ∧
        NoOverflow [4,10,10,8,16,14] (wordPrefix (columnSum E V) 6) 0 0 ∧
        HighFourthGrowingSource (t-3) V E

theorem actual_eighteen_two_three_high_incoming
    (t L : Nat) (B : Nat → Nat) (hL : 6≤L)
    (hB : Canonical (orbit 196 t) B L)
    (hpB : wordPrefix (columnSum B L) 6=[18,2,3,17,8,0]) :
    E8HighFourthIncomingAncestry t L B := by
  have ht := actual_width_four_positive t L B (by omega) hB
  obtain ⟨C,K,hC,hwC,hmapC⟩ := ZeroGapASecondActual.previous_columns t L B ht hB
  let c := columnSum C K
  have hc : Admissible K c := canonical_admissible _ _ _ hC
  change nextWidth c K=L at hwC
  have hCimage := (image_six c K L B hL hmapC).trans hpB
  have hChead : nextColumns c K 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) hCimage
  have hoC := forward_head_gt_ten_nongrowing c K hc (by omega)
  have hKL : K=L := by simpa only [nextWidth,hoC,if_true] using hwC
  have hCtail := nongrowing_prefix c K 6 [18,2,3,17,8,0] hc (by omega) hoC hCimage
  have hpC := eighteen_two_three_high_nongrowing_source _ hCtail
  have hprev := actual_width_four_positive (t-1) K C (by omega) hC
  obtain ⟨D,J,hD,hwD,hmapD⟩ := ZeroGapASecondActual.previous_columns (t-1) K C hprev hC
  have hD' : Canonical (orbit 196 (t-2)) D J := by simpa only [Nat.sub_sub] using hD
  let d := columnSum D J
  have hd : Admissible J d := canonical_admissible _ _ _ hD'
  change nextWidth d J=K at hwD
  have hmaxD : K≤J+1 := by rw [← hwD]; unfold nextWidth; split <;> omega
  have hDimage := (image_six d J K C (by omega) hmapD).trans hpC
  have hDtwo : wordPrefix (nextColumns d J) 2=[9,1] := by
    exact congrArg (List.take 2) hDimage
  have hoD := short_forward_nongrowing 9 [1] (by decide) (by decide)
    nine_one_growing_false d J hd (by change 2≤J; omega) hDtwo
  have hJK : J=K := by simpa only [nextWidth,hoD,if_true] using hwD
  have hDtail := nongrowing_prefix d J 6 [9,1,1,18,13,9] hd (by omega) hoD hDimage
  have hpD := nine_one_one_high_nongrowing_source _ hDtail
  have hJ11 := four_ten_ten_eight_width (t-2) J D (by omega) hD' hpD
  have hDtime := actual_width_four_positive (t-2) J D (by omega) hD'
  obtain ⟨E,V,hE,hwE,hmapE⟩ := ZeroGapASecondActual.previous_columns (t-2) J D hDtime hD'
  have hE' : Canonical (orbit 196 (t-3)) E V := by simpa only [Nat.sub_sub] using hE
  let e := columnSum E V
  have he : Admissible V e := canonical_admissible _ _ _ hE'
  change nextWidth e V=J at hwE
  have hmaxE : J≤V+1 := by rw [← hwE]; unfold nextWidth; split <;> omega
  have hEimage := (image_six e V J D (by omega) hmapE).trans hpD
  have hEfive : wordPrefix (nextColumns e V) 5=[4,10,10,8,16] := by
    exact congrArg (List.take 5) hEimage
  have hoE := short_forward_nongrowing 4 [10,10,8,16] (by decide) (by decide)
    four_ten_ten_eight_sixteen_growing_false e V he (by change 5≤V; omega) hEfive
  have hVJ : V=J := by simpa only [nextWidth,hoE,if_true] using hwE
  have hEtail := nongrowing_prefix e V 6 [4,10,10,8,16,14] he (by omega) hoE hEimage
  have hpE := four_ten_ten_eight_nongrowing_source _ hEtail
  have hGrowing := actual_two_five_five_four_eight_seven_growing_source
    (t-3) V E (by omega) hE' hpE
  have hwidth : 11≤L := by omega
  exact ⟨hwidth,C,K,hC,hKL,hwC,hmapC,hoC,hpC,hCtail,
    D,J,hD',hJK,hwD,hmapD,hoD,hpD,hDtail,
    E,V,hE',hVJ,hwE,hmapE,hoE,hpE,hEtail,hGrowing⟩

#print axioms actual_two_five_five_four_eight_seven_growing_source
#print axioms actual_eighteen_two_three_high_incoming

end Actual196SourceNineE8HighFourthIncoming
