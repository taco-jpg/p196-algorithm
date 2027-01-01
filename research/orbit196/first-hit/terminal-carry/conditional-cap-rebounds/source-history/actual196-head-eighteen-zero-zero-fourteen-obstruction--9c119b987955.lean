import Lean
import P196.CapActualFourTenSixteenSevenGrowingRestriction
import P196.Actual196CommonSourceHeadEighteenGrowingFrame

/-!
An actual obstruction for the c=d=0, first-two-bits-zero,
third-bit-one head18 family. Two SAME nongrowing predecessors produce
[4,10,16,7,15+2*v,B] with B<=1+5*v. The accepted actual growing
predecessor [13,6,9,17] then makes that sixth column too large.

All predecessor witnesses, widths and maps are obtained from the original
canonical orbit words. The source-nine alternatives are retained until
their exact reverse-carry or even-output equations exclude them.
The final refinement retains the complete original HeadEighteenGrowingFrame.
No earlier FirstHit, LowGrowthWord transfer or global descent is asserted.
Accepted predecessor, inverse-cell and growing-balance interfaces are reused;
their proof bodies and the standard prefix-extraction layout receive no
independent arithmetic credit. Native validation belongs to Root.
-/
namespace Actual196HeadEighteenZeroZeroFourteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open CapActualFourTenSixteenSevenGrowingRestriction
open Actual196CommonSourceHeadEighteenGrowingFrame

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem image_six
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 6≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
  rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
    hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]

private theorem nongrowing_outer_balance
    (V A z : Nat)
    (hy : SevenColumn.carry A z=0)
    (he : V=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    V=2*A+z ∧ SevenColumn.carry A 0=0 := by
  have hsmall : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hA : A<10 := by omega
  have hlinear : V=A+(A+z) := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hA,Nat.mod_eq_of_lt hsmall] using he
  refine ⟨by omega,?_⟩
  change (A+0)/10=0
  omega

private theorem eighteen_three_seven_fourteen_nongrowing_source
    (v w : Nat) (hv : v<2) (hw : w<2)
    (s : List Nat)
    (h : NoOverflow [18,3,7,14,1+9*v,1+9*w] s 0 0) :
    s=[9,1,13,16,10+4*v,10*v+4*w] := by
  obtain ⟨a0,z0,_s1,hs0,_ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨houter,hlow0⟩ := nongrowing_outer_balance 18 a0 z0 hy0 he0
  have ha09 : a0=9 := by omega
  have hz00 : z0=0 := by omega
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsource1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 3 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha11 : a1=1 := by simpa using hsource1
  have hz11 : z1=1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hsource2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 7 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha213 : a2=13 := by simpa using hsource2
  have hz21 : z2=1 := by simpa using hport2
  rw [hlow2,hz21] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hsource3,hport3,hlow3⟩ :=
    nongrowing_inverse_unique 14 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha316 : a3=16 := by simpa using hsource3
  have hz31 : z3=1 := by simpa using hport3
  rw [hlow3,hz31] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨hsource4,hport4,hlow4⟩ :=
    nongrowing_inverse_unique (1+9*v) a4 1 1 z4
      (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 he4
  have hv01 : v=0 ∨ v=1 := by omega
  have ha4shape : a4=10+4*v := by
    rcases hv01 with rfl | rfl <;>
      simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv]
        using hsource4
  have hz4v : z4=v := by
    rcases hv01 with rfl | rfl <;>
      simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod]
        using hport4
  rw [hlow4,hz4v] at tail4
  obtain ⟨a5,z5,s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨hsource5,_hport5,_hlow5⟩ :=
    nongrowing_inverse_unique (1+9*w) a5 1 v z5
      (by omega) (by omega) (by omega) ha5 (by decide) hz5 hy5 he5
  have hw01 : w=0 ∨ w=1 := by omega
  have ha5shape : a5=10*v+4*w := by
    rcases hw01 with rfl | rfl <;>
      simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv,
        Nat.add_zero] using hsource5
  have hnil : s6=[] := by
    cases tail5
    rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,ha09,ha11,ha213,ha316,ha4shape,ha5shape]

private theorem small_even_nongrowing_source
    (v w A z : Nat) (hw : w<2)
    (hy : SevenColumn.carry A z=0)
    (he : 10*v+4*w=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    A≤1+5*v := by
  have hsmall : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  have hA : A≤9 := by omega
  have hne : A≠9 := by
    intro hA9
    have hz0 : z=0 := by omega
    rw [hA9,hz0] at he
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hAone : A+1<10 := by omega
  have hlinear : 10*v+4*w=(A+1)+(A+z) := by
    simpa only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hAone,
      Nat.mod_eq_of_lt hsmall] using he
  omega

private theorem nine_one_thirteen_sixteen_nongrowing_source
    (v w : Nat) (hv : v<2) (hw : w<2)
    (s : List Nat)
    (h : NoOverflow [9,1,13,16,10+4*v,10*v+4*w] s 0 0) :
    ∃ B, B≤1+5*v ∧ s=[4,10,16,7,15+2*v,B] := by
  obtain ⟨a0,z0,_s1,hs0,_ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨houter,hlow0⟩ := nongrowing_outer_balance 9 a0 z0 hy0 he0
  have ha04 : a0=4 := by omega
  have hz01 : z0=1 := by omega
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsource1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 1 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha110 : a1=10 := by simpa using hsource1
  have hz11 : z1=1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hsource2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 13 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha216 : a2=16 := by simpa using hsource2
  have hz20 : z2=0 := by simpa using hport2
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hsource3,hport3,hlow3⟩ :=
    nongrowing_inverse_unique 16 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha37 : a3=7 := by simpa using hsource3
  have hz31 : z3=1 := by simpa using hport3
  rw [hlow3,hz31] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨hsource4,hport4,hlow4⟩ :=
    nongrowing_inverse_unique (10+4*v) a4 0 1 z4
      (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 he4
  have hv01 : v=0 ∨ v=1 := by omega
  have ha4shape : a4=15+2*v := by
    rcases hv01 with rfl | rfl <;>
      simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.reduceDiv]
        using hsource4
  have hz40 : z4=0 := by
    rcases hv01 with rfl | rfl <;>
      simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod]
        using hport4
  rw [hlow4,hz40] at tail4
  obtain ⟨a5,z5,s6,hs5,_ha5,_hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hbound := small_even_nongrowing_source v w a5 z5 hw hy5 he5
  have hnil : s6=[] := by
    cases tail5
    rfl
  refine ⟨a5,hbound,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,ha04,ha110,ha216,ha37,ha4shape]

private theorem seventeen_after_seventeen_source
    (A r s : Nat) (hA : A<19) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry A s=r)
    (he : 17=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 17 r) :
    A=18 ∧ SevenColumn.carry A 1=1 := by
  have hprev : SevenColumn.lowDigit 17 r=7+r := by
    have hr01 : r=0 ∨ r=1 := by omega
    rcases hr01 with rfl | rfl <;> decide +kernel
  have hlow : SevenColumn.lowDigit A 1<10 := Nat.mod_lt _ (by decide)
  rw [hprev] at he
  have hr1 : r=1 := by omega
  have hlarge : 9≤A := by
    rw [hr1] at hreverse
    unfold SevenColumn.carry at hreverse
    omega
  have hrest : A-9<10 := by omega
  have hdigit : SevenColumn.lowDigit A 1=A-9 := by
    change (A+1)%10=A-9
    have hsub : A+1-10=A-9 := by omega
    rw [Nat.mod_eq_sub_mod (show 10≤A+1 by omega),hsub,
      Nat.mod_eq_of_lt hrest]
  have hA18 : A=18 := by
    rw [hdigit] at he
    omega
  refine ⟨hA18,?_⟩
  simpa only [hA18,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]

private theorem small_sixth_after_seventeen_false
    (v B A C r s : Nat) (hv : v<2) (hB : B≤1+5*v)
    (hA : A<19) (hr : r<2) (hs : s<2)
    (hreverse : SevenColumn.carry A s=r)
    (he4 : 15+2*v=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 17 r)
    (he5 : B=SevenColumn.lowDigit C (SevenColumn.carry A 1)+
      SevenColumn.lowDigit A s) : False := by
  have hv01 : v=0 ∨ v=1 := by omega
  rcases hv01 with hv0 | hv1
  · have hprevious : SevenColumn.carry (8+9*1) r=1 := by
      unfold SevenColumn.carry
      omega
    have hcell : 8+7=SevenColumn.lowDigit A 1+
        SevenColumn.lowDigit (8+9*1) r := by
      simpa only [hv0,Nat.reduceMul,Nat.reduceAdd] using he4
    obtain ⟨hshape,hlower⟩ := growing_source_balance 8 7 1 A r s
      (by decide) (by decide) (by decide) hA hr hs hprevious hcell hreverse
    rw [hlower,hshape] at he5
    have hrev : SevenColumn.carry (7+9*r) s=r := by
      simpa only [hshape] using hreverse
    have hbound := growing_output_bounds 7 r B C s hr hs hrev he5
    rw [hv0] at hB
    omega
  · have hcell : 17=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 17 r := by
      simpa only [hv1,Nat.reduceMul,Nat.reduceAdd] using he4
    obtain ⟨hshape,hlower⟩ := seventeen_after_seventeen_source A r s hA hr hs hreverse hcell
    rw [hlower,hshape] at he5
    have hrev : SevenColumn.carry (9+9*1) s=1 := by
      unfold SevenColumn.carry
      omega
    have hcell5 : B=SevenColumn.lowDigit C 1+
        SevenColumn.lowDigit (9+9*1) s := by
      simpa only [Nat.reduceMul,Nat.reduceAdd] using he5
    have hbound := growing_output_bounds 9 1 B C s
      (by decide) hs hrev hcell5
    rw [hv1] at hB
    omega

private theorem actual_four_ten_sixteen_seven_small_sixth_impossible
    (t L v B : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2) (hB : B≤1+5*v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,10,16,7,15+2*v,B]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[4,10,16,7] at hp4
  obtain ⟨e,K,he,_hK5,hKL,_hw,hcols,ho,hprefix⟩ :=
    actual_four_ten_sixteen_seven_growing_predecessor t L d (by omega) hd hp4
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 6≤K := by omega
  change DecimalDigits.carry q K=1 at ho
  have hq0 : q 0=13 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have hq1 : q 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have hq2 : q 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have hq3 : q 3=17 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  have hlower : DecimalDigits.carry q 4=1 := by
    simp only [DecimalDigits.carry,hq0,hq1,hq2,hq3,Nat.reduceAdd,Nat.reduceDiv]
  have hp4value : columnSum d L 4=15+2*v :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hp5value : columnSum d L 5=B :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hd4 := folded_delay_update q K 3 (by omega) ha.2.2.2.1
  have hindex4 : K-1-3=K-4 := by omega
  have hdelay4 : extended q K (K-4)=
      SevenColumn.lowDigit (q 3) (DecimalDigits.carry q (K-4)) := by
    simpa only [Nat.reduceAdd,hindex4,SevenColumn.lowDigit] using hd4
  have he4 := folded_emission_overflow q K 4 (by omega) ho
  rw [hdelay4,hcols 4 (by omega),hp4value,hlower,hq3] at he4
  change 15+2*v=SevenColumn.lowDigit (q 4) 1+
    SevenColumn.lowDigit 17 (DecimalDigits.carry q (K-4)) at he4
  have hd5 := folded_delay_update q K 4 (by omega) ha.2.2.2.1
  have hindex5 : K-1-4=K-5 := by omega
  have hdelay5 : extended q K (K-5)=
      SevenColumn.lowDigit (q 4) (DecimalDigits.carry q (K-5)) := by
    simpa only [Nat.reduceAdd,hindex5,SevenColumn.lowDigit] using hd5
  have he5 := folded_emission_overflow q K 5 (by omega) ho
  rw [hdelay5,hcols 5 (by omega),hp5value] at he5
  have hlower5 : DecimalDigits.carry q 5=SevenColumn.carry (q 4) 1 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=_
    rw [hlower]
  rw [hlower5] at he5
  change B=SevenColumn.lowDigit (q 5) (SevenColumn.carry (q 4) 1)+
    SevenColumn.lowDigit (q 4) (DecimalDigits.carry q (K-5)) at he5
  have htransition := folded_carry_transition q K 4 (by omega) ha.2.2.2.1
  have hreverse : SevenColumn.carry (q 4) (DecimalDigits.carry q (K-5))=
      DecimalDigits.carry q (K-4) := by
    simpa only [hindex5,SevenColumn.carry] using htransition.2.symm
  have hA := ha.2.2.1 4 (by omega)
  have hr := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (Nat.sub_le K 4)
  have hs := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (Nat.sub_le K 5)
  exact small_sixth_after_seventeen_false v B (q 4) (q 5)
    (DecimalDigits.carry q (K-4)) (DecimalDigits.carry q (K-5))
    hv hB (by omega) (by omega) (by omega) hreverse he4 he5

theorem actual_eighteen_three_seven_fourteen_small_tail_impossible
    (t L v w : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,3,7,14,1+9*v,1+9*w]) :
    False := by
  have ha : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have h0 : columnSum d L 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h5 : columnSum d L 5=1+9*w := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL7 : 7≤L := by
    by_cases hh : 7≤L
    · exact hh
    · have hidx : L-1-0=5 := by omega
      have href := ha.2.2.2.1 0 (by omega)
      rw [hidx,h0,h5] at href
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwS,hRS⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let S := columnSum e K
  have hS : Admissible K S := canonical_admissible _ _ _ he
  have hmodeS : DecimalDigits.carry S K=0 := by
    have hhead : 10<nextColumns S K 0 := by
      have hm := hRS 0 (by omega)
      change nextColumns S K 0=columnSum d L 0 at hm
      omega
    exact forward_head_gt_ten_nongrowing S K hS hhead
  have hKL : K=L := by
    change (if DecimalDigits.carry S K=0 then K else K+1)=L at hwS
    rw [if_pos hmodeS] at hwS
    exact hwS
  have hprefixR := (image_six S K L d (by omega) hRS).trans hp
  have hnoR := nongrowing_prefix S K 6 [18,3,7,14,1+9*v,1+9*w]
    hS (by omega) hmodeS hprefixR
  have hprefixS := eighteen_three_seven_fourteen_nongrowing_source v w hv hw
    (wordPrefix S 6) hnoR
  have htimeS := actual_width_four_positive (t-1) K e (by omega) he
  obtain ⟨f,N,hf,hwT,hST⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) K e htimeS he
  let T := columnSum f N
  have hT : Admissible N T := canonical_admissible _ _ _ hf
  have hmaxT : K≤N+1 := by
    rw [←hwT]
    unfold nextWidth
    split <;> omega
  have hpS4 := congrArg (fun xs : List Nat => xs.take 4) hprefixS
  change wordPrefix S 4=[9,1,13,16] at hpS4
  have hmodeT : DecimalDigits.carry T N=0 := by
    by_cases hz : DecimalDigits.carry T N=0
    · exact hz
    · have hb := DecimalDigits.carry_bounded T N hT.2.2.1 N (Nat.le_refl N)
      have ho : DecimalDigits.carry T N=1 := by omega
      have hip := (image_four T N K e (by omega) hST).trans hpS4
      have hframe := growing_four_frame 9 1 13 16 (by decide) (by decide)
        T N hT (by omega) ho hip
      obtain ⟨A,z,_rest,_hshape,_hA,hzbit,hy,hemit,_tail⟩ := overflow_uncons hframe.2
      have hbound := growing_output_bounds 9 1 1 A z (by decide) hzbit hy hemit
      omega
  have hNK : N=K := by
    change (if DecimalDigits.carry T N=0 then N else N+1)=K at hwT
    rw [if_pos hmodeT] at hwT
    exact hwT
  have hprefixST := (image_six T N K e (by omega) hST).trans hprefixS
  have hnoS := nongrowing_prefix T N 6 [9,1,13,16,10+4*v,10*v+4*w]
    hT (by omega) hmodeT hprefixST
  obtain ⟨B,hB,hprefixT⟩ :=
    nine_one_thirteen_sixteen_nongrowing_source v w hv hw (wordPrefix T 6) hnoS
  exact actual_four_ten_sixteen_seven_small_sixth_impossible
    ((t-1)-1) N v B f (by omega) hv hB hf hprefixT

theorem refine_actual_head_eighteen_zero_zero_third_bit
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 → z=0) := by
  refine ⟨old,?_⟩
  intro hc hd hx hy
  by_cases hz : z=0
  · exact hz
  · have hz1 : z=1 := by
      have hb := old.z_bit
      omega
    rcases old.alternatives with h00 | h01 | h10
    · have hp : wordPrefix (columnSum r R) 6=
          [18,3,7,14,1+9*v,1+9*w] := by
        simpa only [hx,hy,hz1,Nat.reduceMul,Nat.reduceAdd] using h00.2.2.1
      exact False.elim (actual_eighteen_three_seven_fourteen_small_tail_impossible
        t R v w r old.source_width old.v_bit old.w_bit hr hp)
    · have hd1 := h01.2.1
      omega
    · have hc1 := h10.1
      omega

end Actual196HeadEighteenZeroZeroFourteenObstruction

#print axioms Actual196HeadEighteenZeroZeroFourteenObstruction.actual_eighteen_three_seven_fourteen_small_tail_impossible
#print axioms Actual196HeadEighteenZeroZeroFourteenObstruction.refine_actual_head_eighteen_zero_zero_third_bit
