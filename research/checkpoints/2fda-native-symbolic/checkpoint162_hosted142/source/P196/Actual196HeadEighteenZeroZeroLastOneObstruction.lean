import Lean
import P196.Actual196NineOneThirteenTwelveFourSixObstruction
import P196.Actual196HeadEighteenZeroZeroFourteenObstruction
import P196.Actual196CommonHeadEighteenObstruction

/-!
The actual head18 first-two-bits-zero, last-one arm is impossible.
Two SAME nongrowing predecessors take [18,3,7,5,10,1] to
[9,1,13,12,4,10] and then [4,10,16,5,12,4].
The latter growing source requires a sixth output at least5; its
nongrowing source reaches the accepted [2,5,8,2] obstruction.

The accepted correlated-port guard and the current third-bit guard then
exclude the complete last-one family. The final theorem retains every
field of the SAME canonical HeadEighteenGrowingFrame. Other bit families
remain open. No FirstHit, LowGrowthWord transfer or global descent is used.

Accepted b3 private scalars and current head14 prefix/outer helpers are
reused by their exact private identifiers. The b3 extraction and growing
proof layout receive zero independent credit; only its final value2
is generalized to B<=4. Native validation belongs to Root.
-/
namespace Actual196HeadEighteenZeroZeroLastOneObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196NineOneThirteenTwelveFourSixObstruction
open Actual196HeadEighteenZeroZeroFourteenObstruction
open Actual196CommonHeadEighteenObstruction
open Actual196CommonSourceHeadEighteenGrowingFrame

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "headTenOneB3%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NineOneThirteenTwelveFourSixObstruction
    (`Actual196NineOneThirteenTwelveFourSixObstruction ++ n.getId)))

macro "headTenOnePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196HeadEighteenZeroZeroFourteenObstruction
    (`Actual196HeadEighteenZeroZeroFourteenObstruction ++ n.getId)))


private theorem four_ten_sixteen_five_twelve_small_growing_false
    (B : Nat) (hB : B≤4)
    (s : List Nat)
    (h : OverflowTail [10,16,5,12,B] s 13 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,hb,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,u,_s4,_hs3,hd,hu,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨e,v,_s5,_hs4,_he,hv,hy4,he4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨haeq,halow⟩ := growing_source_balance 4 6 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  obtain ⟨hp0,hb9,_hq1,hr1⟩ :=
    (headTenOneB3% growing_six_sixteen) p b q r hp hb hq hr hy1 he1 hy2
  have halow0 : SevenColumn.carry a 1 = 0 := halow.trans hp0
  have hblow0 : SevenColumn.carry b (SevenColumn.carry a 1) = 0 := by
    rw [halow0,hb9]
    all_goals decide +kernel
  have hc5 : 5 = SevenColumn.lowDigit c 0 + SevenColumn.lowDigit 9 1 := by
    rw [hblow0,hb9,hr1] at he2
    exact he2
  have hc_reverse : SevenColumn.carry c u = 1 := hy3.trans hr1
  obtain ⟨hc15,hclow⟩ := (headTenOneB3% nine_to_five) c u hc hu hc_reverse hc5
  have hclow_nested :
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 1)) = 1 := by
    rw [hblow0]
    exact hclow
  have hde : 12 = SevenColumn.lowDigit d 1 + SevenColumn.lowDigit 15 u := by
    rw [hclow_nested,hc15] at he3
    exact he3
  have hcr : SevenColumn.carry 15 u = 1 := by
    simpa only [hc15] using hc_reverse
  obtain ⟨hdeq,hdlow⟩ := growing_source_balance 6 6 1 d u v
    (by decide) (by decide) (by decide) hd hu hv hcr hde hy4
  have hdlow_nested :
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 1))) = u := by
    rw [hclow_nested]
    exact hdlow
  have hee : B = SevenColumn.lowDigit e u + SevenColumn.lowDigit (6+9*u) v := by
    rw [hdlow_nested,hdeq] at he4
    exact he4
  have hdr : SevenColumn.carry (6+9*u) v = u := by
    simpa only [hdeq] using hy4
  have hbound := growing_output_bounds 6 u B e v hu hv hdr hee
  omega

private theorem four_ten_sixteen_five_nongrowing_source
    (B : Nat) (s : List Nat) (h : NoOverflow [4,10,16,5,12,B] s 0 0) :
    ∃ rest, s = 2 :: 5 :: 8 :: 2 :: rest := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 4 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha02 : a0 = 2 := by simpa using hfirst
  have hz00 : z0 = 0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 10 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha15 : a1 = 5 := by simpa using hsecond
  have hz10 : z1 = 0 := by simpa using hport1
  rw [hlow1,hz10] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hthird,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 16 a2 0 0 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha28 : a2 = 8 := by simpa using hthird
  have hz20 : z2 = 0 := by simpa using hport2
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hfourth,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique 5 a3 0 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha32 : a3 = 2 := by simpa using hfourth
  exact ⟨s4,by rw [hs0,hs1,hs2,hs3,ha02,ha15,ha28,ha32]⟩

theorem actual_four_ten_sixteen_five_twelve_small_sixth_impossible
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L) (hB : B≤4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,10,16,5,12,B]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((headTenOnePrior% image_six) q K L d (by omega) hcols).trans hp
  have hn := short_forward_nongrowing 4 [10,16,5,12,B]
    (by decide) (by decide) (four_ten_sixteen_five_twelve_small_growing_false B hB)
    q K ha (by change 6≤K; omega) hip
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos hn] at hw
    exact hw
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [4,10,16,5,12,B] ha (by omega) hn hip
  obtain ⟨_rest,hs⟩ := four_ten_sixteen_five_nongrowing_source B _ hno
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hs
  change columnSum e K 0=2 at h0
  change columnSum e K 1=5 at h1
  change columnSum e K 2=8 at h2
  change columnSum e K 3=2 at h3
  have hsource : wordPrefix (columnSum e K) 4=[2,5,8,2] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact actual_two_five_eight_two_impossible (t-1) K e (by omega) he hsource


private theorem nine_one_thirteen_twelve_four_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [9,1,13,12,4,10] s 0 0) :
    s=[4,10,16,5,12,4] := by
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
    nongrowing_inverse_unique 10 a5 1 0 z5
      (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 he5
  have ha5eq : a5=4 := by simpa using hsource5
  have hnil : s6=[] := by
    cases tail5
    rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,ha0eq,ha1eq,ha2eq,ha3eq,ha4eq,ha5eq,hnil]
  all_goals rfl


private theorem actual_nine_one_thirteen_twelve_four_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,1,13,12,4,10]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((headTenOnePrior% image_six) q K L d (by omega) hcols).trans hp
  have hfalse : ∀ s, OverflowTail [1,13,12,4,10] s 18 1 1 → False := by
    intro s h
    obtain ⟨A,z,_rest,_hs,_hA,hz,hy,hemit,_tail⟩ := overflow_uncons h
    have hbound := growing_output_bounds 9 1 1 A z (by decide) hz hy hemit
    omega
  have hn := short_forward_nongrowing 9 [1,13,12,4,10]
    (by decide) (by decide) hfalse q K ha (by change 6≤K; omega) hip
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos hn] at hw
    exact hw
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [9,1,13,12,4,10] ha (by omega) hn hip
  have hs := nine_one_thirteen_twelve_four_ten_nongrowing_source _ hno
  exact actual_four_ten_sixteen_five_twelve_small_sixth_impossible
    (t-1) K 4 e (by omega) (by decide) he hs


private theorem eighteen_three_seven_five_ten_one_nongrowing_source
    (s : List Nat) (h : NoOverflow [18,3,7,5,10,1] s 0 0) :
    s=[9,1,13,12,4,10] := by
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
    nongrowing_inverse_unique 1 a5 0 1 z5
      (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 he5
  have ha5eq : a5=10 := by simpa using hsource5
  have hnil : s6=[] := by
    cases tail5
    rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,ha0eq,ha1eq,ha2eq,ha3eq,ha4eq,ha5eq,hnil]
  all_goals rfl


theorem actual_eighteen_three_seven_five_ten_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,3,7,5,10,1]) : False := by
  have ha : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have h0 : columnSum d L 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h5 : columnSum d L 5=1 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL7 : 7≤L := by
    by_cases hh : 7≤L
    · exact hh
    · have hidx : L-1-0=5 := by omega
      have href := ha.2.2.2.1 0 (by omega)
      rw [hidx,h0,h5] at href
      omega
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hn : DecimalDigits.carry q K=0 := by
    have hhead : 10<nextColumns q K 0 := by
      have hm := hmap 0 (by omega)
      change nextColumns q K 0=columnSum d L 0 at hm
      omega
    exact forward_head_gt_ten_nongrowing q K hq hhead
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos hn] at hw
    exact hw
  have hip := ((headTenOnePrior% image_six) q K L d (by omega) hmap).trans hp
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [18,3,7,5,10,1] hq (by omega) hn hip
  have hs := eighteen_three_seven_five_ten_one_nongrowing_source _ hno
  exact actual_nine_one_thirteen_twelve_four_ten_impossible
    (t-1) K e (by omega) he hs

theorem actual_head_eighteen_zero_zero_last_one_impossible
    (t L z v : Nat) (digits : Nat → Nat)
    (hL : 6≤L) (hz : z<2) (hv : v<2)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 6=[18,3,7,5+9*z,1+9*v,1]) :
    False := by
  have hports := actual_first_branch_ports t L 0 0 z v 0 digits
    (by decide) (by decide) hz hv (by decide) hL hd
    (by simpa only [Nat.mul_zero,Nat.add_zero] using hp) (by rfl)
  have hv1 : v=1 := by omega
  by_cases hz0 : z=0
  · have hp' : wordPrefix (columnSum digits L) 6=[18,3,7,5,10,1] := by
      simpa only [hz0,hv1,Nat.reduceMul,Nat.reduceAdd] using hp
    exact actual_eighteen_three_seven_five_ten_one_impossible t L digits hL hd hp'
  · have hz1 : z=1 := by omega
    have hp' : wordPrefix (columnSum digits L) 6=[18,3,7,14,1+9*v,1+9*0] := by
      simpa only [hz1,Nat.reduceMul,Nat.reduceAdd] using hp
    exact actual_eighteen_three_seven_fourteen_small_tail_impossible
      t L v 0 digits hL hv (by decide) hd hp'

theorem refine_actual_head_eighteen_zero_zero_last_bit
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 → z=0 ∧ w=1) := by
  refine ⟨old,?_⟩
  intro hc hd hx hy
  have hz0 := (refine_actual_head_eighteen_zero_zero_third_bit
    t R K c d x y z v w n r q hr old).2 hc hd hx hy
  have hw1 : w=1 := by
    by_cases hw0 : w=0
    · rcases old.alternatives with h00 | h01 | h10
      · have hp : wordPrefix (columnSum r R) 6=[18,3,7,5+9*z,1+9*v,1] := by
          simpa only [hx,hy,hw0,Nat.mul_zero,Nat.add_zero] using h00.2.2.1
        exact False.elim (actual_head_eighteen_zero_zero_last_one_impossible
          t R z v r old.source_width old.z_bit old.v_bit hr hp)
      · have hd1 := h01.2.1
        omega
      · have hc1 := h10.1
        omega
    · have hb := old.w_bit
      omega
  exact ⟨hz0,hw1⟩

end Actual196HeadEighteenZeroZeroLastOneObstruction

#print axioms Actual196HeadEighteenZeroZeroLastOneObstruction.actual_four_ten_sixteen_five_twelve_small_sixth_impossible
#print axioms Actual196HeadEighteenZeroZeroLastOneObstruction.actual_eighteen_three_seven_five_ten_one_impossible
#print axioms Actual196HeadEighteenZeroZeroLastOneObstruction.actual_head_eighteen_zero_zero_last_one_impossible
#print axioms Actual196HeadEighteenZeroZeroLastOneObstruction.refine_actual_head_eighteen_zero_zero_last_bit
