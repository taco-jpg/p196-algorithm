import P196.Actual196NineOneThirteenTwelveFourSixObstruction

/-!
A selected low-I18 ancestor has no actual orbit-196 occurrence.
The target is exactly [18,3,7,5,1,9]; the fourth14 alternative stays open.
Four prefix/carry utilities and the proof layout are attributed to source2537
and its b3b20 measured successor, with zero new credit.
Its public [2,5,8,2] result is used directly.
Every ancestor is the SAME canonical predecessor with its complete map.
No finite inverse evaluator or numerical trajectory is invoked.
-/
namespace CapI18LowOneEighteenThreeSevenAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196NineOneThirteenTwelveFourSixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_six (q : Nat → Nat) :
    wordPrefix q 6 = [q 0,q 1,q 2,q 3,q 4,q 5] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_six
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 6 = wordPrefix (columnSum d L) 6 := by
  rw [prefix_six,prefix_six,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega),
    hcols 5 (by omega)]

private theorem actual_nongrowing_six_relation
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p)
    (hmode : ∀ q K, Admissible K q → 6 ≤ K →
      wordPrefix (nextColumns q K) 6 = p →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      NoOverflow p (wordPrefix (columnSum e K) 6) 0 0 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : L ≤ K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 6 ≤ K := by omega
  have hip := (image_six q K L d (by omega) hcols).trans hp
  have hn := hmode q K ha hK hip
  have hKL : K = L := by
    simpa only [nextWidth,hn,if_true] using hw
  exact ⟨e,K,he,hKL,hcols,nongrowing_prefix q K 6 p ha hK hn hip⟩

private theorem growing_six_sixteen
    (p b q r : Nat) (hp : p < 2) (hb : b < 19)
    (hq : q < 2) (hr : r < 2)
    (_hprev : SevenColumn.carry (6+9*p) q = p)
    (he : 16 = SevenColumn.lowDigit b p + SevenColumn.lowDigit (6+9*p) q)
    (hnext : SevenColumn.carry b r = q) :
    p = 0 ∧ b = 9 ∧ q = 1 ∧ r = 1 := by
  have hlow (x : Nat) : SevenColumn.lowDigit b x≤9 := by
    exact Nat.le_of_lt_succ (Nat.mod_lt (b+x) (show 0<10 by decide))
  have hp0 : p=0 := by
    by_cases hpzero : p=0
    · exact hpzero
    · have hp1 : p=1 := by omega
      have he1 := he
      rw [hp1] at he1
      change 16=SevenColumn.lowDigit b 1+SevenColumn.lowDigit 15 q at he1
      have hdelay : SevenColumn.lowDigit 15 q=5+q := by
        unfold SevenColumn.lowDigit
        omega
      rw [hdelay] at he1
      have hb1 := hlow 1
      omega
  have hq1 : q=1 := by
    have he0 := he
    rw [hp0] at he0
    change 16=SevenColumn.lowDigit b 0+SevenColumn.lowDigit 6 q at he0
    have hdelay : SevenColumn.lowDigit 6 q=6+q := by
      unfold SevenColumn.lowDigit
      exact Nat.mod_eq_of_lt (by omega)
    rw [hdelay] at he0
    have hb0 := hlow 0
    omega
  have hb9 : b=9 := by
    have he01 := he
    rw [hp0,hq1] at he01
    simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] at he01
    omega
  have hr1 : r=1 := by
    rw [hb9,hq1] at hnext
    unfold SevenColumn.carry at hnext
    omega
  exact ⟨hp0,hb9,hq1,hr1⟩

private theorem nine_to_five
    (c u : Nat) (hc : c < 19) (hu : u < 2)
    (hreverse : SevenColumn.carry c u = 1)
    (he : 5 = SevenColumn.lowDigit c 0 + SevenColumn.lowDigit 9 1) :
    c = 15 ∧ SevenColumn.carry c 0 = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  constructor <;> omega

private theorem four_ten_sixteen_five_ten_one_growing_false
    (s : List Nat)
    (h : OverflowTail [10,16,5,10,1] s 13 1 1) : False := by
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
    growing_six_sixteen p b q r hp hb hq hr hy1 he1 hy2
  have halow0 : SevenColumn.carry a 1 = 0 := halow.trans hp0
  have hblow0 : SevenColumn.carry b (SevenColumn.carry a 1) = 0 := by
    rw [halow0,hb9]
    all_goals decide +kernel
  have hc5 : 5 = SevenColumn.lowDigit c 0 + SevenColumn.lowDigit 9 1 := by
    rw [hblow0,hb9,hr1] at he2
    exact he2
  have hc_reverse : SevenColumn.carry c u = 1 := hy3.trans hr1
  obtain ⟨hc15,hclow⟩ := nine_to_five c u hc hu hc_reverse hc5
  have hclow_nested :
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 1)) = 1 := by
    rw [hblow0]
    exact hclow
  have hde : 10 = SevenColumn.lowDigit d 1 + SevenColumn.lowDigit 15 u := by
    rw [hclow_nested,hc15] at he3
    exact he3
  have hcr : SevenColumn.carry 15 u = 1 := by
    simpa only [hc15] using hc_reverse
  obtain ⟨hdeq,hdlow⟩ := growing_source_balance 6 4 1 d u v
    (by decide) (by decide) (by decide) hd hu hv hcr hde hy4
  have hdlow_nested :
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 1))) = u := by
    rw [hclow_nested]
    exact hdlow
  have hee : 1 = SevenColumn.lowDigit e u + SevenColumn.lowDigit (4+9*u) v := by
    rw [hdlow_nested,hdeq] at he4
    exact he4
  have hdr : SevenColumn.carry (4+9*u) v = u := by
    simpa only [hdeq] using hy4
  have hbound := growing_output_bounds 4 u 1 e v hu hv hdr hee
  omega

private theorem four_ten_sixteen_five_ten_one_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,10,16,5,10,1] s 0 0) :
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

private theorem actual_four_ten_sixteen_five_ten_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [4,10,16,5,10,1]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 4 [10,16,5,10,1] (by decide) (by decide)
      four_ten_sixteen_five_ten_one_growing_false q K ha
      (by change 6 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hcols,hno⟩ :=
    actual_nongrowing_six_relation t L d [4,10,16,5,10,1] hL hd hp hmode
  obtain ⟨_rest,hs⟩ := four_ten_sixteen_five_ten_one_nongrowing_source _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change columnSum e K 0 = 2 at h0
  change columnSum e K 1 = 5 at h1
  change columnSum e K 2 = 8 at h2
  change columnSum e K 3 = 2 at h3
  have hsource : wordPrefix (columnSum e K) 4 = [2,5,8,2] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact actual_two_five_eight_two_impossible (t-1) K e (by omega) he hsource

private theorem nine_one_growing_false
    (s : List Nat) (h : OverflowTail [1,13,12,0,4] s 18 1 1) : False := by
  obtain ⟨_a,_z,_rest,_hs,_ha,hz,_hy,he,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at he
  omega

private theorem zero_at_ports_zero_one
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hc : SevenColumn.carry a z = 1)
    (he : 0 = SevenColumn.lowDigit a 0 + SevenColumn.lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hc he ⊢
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem nine_one_thirteen_twelve_zero_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [9,1,13,12,0,4] s 0 0) :
    s = [4,10,16,5,10,1] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hval0,hport0,hlow0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 he0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hfirst1,hp1,hlow1⟩ :=
    nongrowing_inverse_unique 1 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have hval1 : a1 = 10 := by simpa using hfirst1
  have hport1 : z1 = 1 := by simpa using hp1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hfirst2,hp2,hlow2⟩ :=
    nongrowing_inverse_unique 13 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have hval2 : a2 = 16 := by simpa using hfirst2
  have hport2 : z2 = 0 := by simpa using hp2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hfirst3,hp3,hlow3⟩ :=
    nongrowing_inverse_unique 12 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have hval3 : a3 = 5 := by simpa using hfirst3
  have hport3 : z3 = 1 := by simpa using hp3
  rw [hlow3,hport3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨hval4,hport4,hlow4⟩ := zero_at_ports_zero_one a4 z4 ha4 hz4 hy4 he4
  rw [hlow4,hport4] at tail4
  obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨hfirst5,_hp5,_hlow5⟩ :=
    nongrowing_inverse_unique 4 a5 1 0 z5
      (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 he5
  have hval5 : a5 = 1 := by simpa using hfirst5
  cases tail5
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hval0,hval1,hval2,hval3,hval4,hval5]
  all_goals rfl

private theorem actual_nine_one_thirteen_twelve_zero_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [9,1,13,12,0,4]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 9 [1,13,12,0,4] (by decide) (by decide)
      nine_one_growing_false q K ha (by change 6 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hcols,hno⟩ :=
    actual_nongrowing_six_relation t L d [9,1,13,12,0,4] hL hd hp hmode
  have hs := nine_one_thirteen_twelve_zero_four_nongrowing_source _ hno
  exact actual_four_ten_sixteen_five_ten_one_impossible (t-1) K e
    (by omega) he hs

private theorem eighteen_at_ports_zero_zero
    (a z : Nat) (_ha : a < 19) (_hz : z < 2)
    (hc : SevenColumn.carry a z = 0)
    (he : 18 = SevenColumn.lowDigit a 0 + SevenColumn.lowDigit a z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hc he ⊢
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem eighteen_three_seven_five_one_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [18,3,7,5,1,9] s 0 0) :
    s = [9,1,13,12,0,4] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hval0,hport0,hlow0⟩ := eighteen_at_ports_zero_zero a0 z0 ha0 hz0 hy0 he0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hfirst1,hp1,hlow1⟩ :=
    nongrowing_inverse_unique 3 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have hval1 : a1 = 1 := by simpa using hfirst1
  have hport1 : z1 = 1 := by simpa using hp1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hfirst2,hp2,hlow2⟩ :=
    nongrowing_inverse_unique 7 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have hval2 : a2 = 13 := by simpa using hfirst2
  have hport2 : z2 = 1 := by simpa using hp2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hfirst3,hp3,hlow3⟩ :=
    nongrowing_inverse_unique 5 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have hval3 : a3 = 12 := by simpa using hfirst3
  have hport3 : z3 = 0 := by simpa using hp3
  rw [hlow3,hport3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨hfirst4,hp4,hlow4⟩ :=
    nongrowing_inverse_unique 1 a4 1 0 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 he4
  have hval4 : a4 = 0 := by simpa using hfirst4
  have hport4 : z4 = 0 := by simpa using hp4
  rw [hlow4,hport4] at tail4
  obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  obtain ⟨hval5,_hport5,_hlow5⟩ := nine_zero_ports a5 z5 ha5 hz5 hy5 he5
  cases tail5
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hval0,hval1,hval2,hval3,hval4,hval5]
  all_goals rfl

theorem actual_eighteen_three_seven_five_one_nine_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [18,3,7,5,1,9]) : False := by
  have hL7 : 7 ≤ L := by
    by_cases hlarge : 7 ≤ L
    · exact hlarge
    · have ha := canonical_admissible _ _ _ hd
      have hs := ha.2.2.2.1 0 (by omega)
      have hidx : L-1-0 = 5 := by omega
      rw [hidx] at hs
      have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
      have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
      change columnSum d L 0 = 18 at h0
      change columnSum d L 5 = 9 at h5
      omega
  have hmode : ∀ q K, Admissible K q → 6 ≤ K →
      wordPrefix (nextColumns q K) 6 = [18,3,7,5,1,9] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hip
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
    change nextColumns q K 0 = 18 at h0
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hcols,hno⟩ :=
    actual_nongrowing_six_relation t L d [18,3,7,5,1,9] hL7 hd hp hmode
  have hs := eighteen_three_seven_five_one_nine_nongrowing_source _ hno
  exact actual_nine_one_thirteen_twelve_zero_four_impossible (t-1) K e
    (by omega) he hs

#print axioms actual_eighteen_three_seven_five_one_nine_impossible

end CapI18LowOneEighteenThreeSevenAncestor
