import P196.Actual196OneNineEightSevenGrowingRestriction

/-!
Fifth-column contradiction for the retained actual [1,9,8,7] histories.
The argument uses complete actual predecessor maps, including both
emitted-nine alternatives already retained by the incoming restriction.
No inverse table or enumeration is introduced.
-/
namespace Actual196OneNineEightSevenFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_previous_5_prefix (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (nextColumns (columnSum e K) K) 5=wordPrefix (columnSum d L) 5 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  refine ⟨e,K,he,by omega,by omega,hwidth,hcols,?_⟩
  change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
    nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
    nextColumns (columnSum e K) K 4]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
  rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
    hcols 3 (by omega),hcols 4 (by omega)]

private theorem five_eight_ten_seven_g_fifth_bound (B : Nat) (s : List Nat)
    (h : OverflowTail [8,10,7,B] s 14 1 1) : B≤10 := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,s3,_hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨d,z,_s4,_hs3,_hd,hz,hy3,hv3,_tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨haa,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 3 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  rw [haa] at hy1
  obtain ⟨hbb,hcb⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 7 p b q r (by decide) (by decide) hp
      hb hq hr hy1 hv1 hy2
  rw [hca,hcb,hbb] at hv2
  rw [hbb] at hy2
  obtain ⟨hcc,hcarry,_hrq⟩ := growing_equal_balance
    7 q c r z hq hc hr hz hy2 hv2 hy3
  rw [hca,hcb,hcarry,hcc] at hv3
  rw [hcc] at hy3
  have hy3' : SevenColumn.carry (0+9*r) z=r := by
    simpa only [Nat.zero_add] using hy3
  have hv3' : B=lowDigit d r+lowDigit (0+9*r) z := by
    simpa only [Nat.zero_add] using hv3
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      0 r B d z hr hz hy3' hv3'
  exact hbound.2

theorem actual_five_eight_ten_seven_fifth_bound
    (t L B : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[5,8,10,7,B]) : B≤10 := by
  have hp2 := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum d L) 2=[5,8] at hp2
  obtain ⟨e,K,he,_hK,_ht,hKL,_hwidth,hcols,hg⟩ :=
    Actual196OneNineEightSevenGrowingRestriction.actual_five_eight_growing_predecessor
      t L d (by omega) hd hp2
  have hip : wordPrefix (nextColumns (columnSum e K) K) 5=[5,8,10,7,B] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 5=wordPrefix (columnSum d L) 5 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
          nextColumns (columnSum e K) K 4]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      _ = [5,8,10,7,B] := hp
  have frame := growing_prefix_frame 5 [8,10,7,B] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 5≤K; omega) hg hip
  exact five_eight_ten_seven_g_fifth_bound B _ frame.2


private theorem ten_seventeen_zero_sixteen_ng_fifth
    (A : Nat) (s : List Nat) (hA : 2≤A) (hA9 : A≠9)
    (h : NoOverflow [10,17,0,16,A] s 0 0) :
    ∃ B, 11≤B ∧ s=[5,8,10,7,B] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [17,0,16,A] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [0,16,A] s2 0 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=10 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [16,A] s3 1 0 at tail2
  obtain ⟨d,u,s4,hs3,hd,hu,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdu : d=7 ∧ u=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases hdu with ⟨hdv,huv⟩
  rw [hdv,huv] at tail3
  change NoOverflow [A] s4 0 1 at tail3
  obtain ⟨B,v,s5,hs4,hB,hv,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hB11 : 11≤B := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  have hnil : s5=[] := by cases tail4; rfl
  refine ⟨B,hB11,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hnil,hav,hbv,hcv,hdv]

-- Exact private scalar body from the incoming restriction; zero new credit.
private theorem ten_seventeen_g_false (p s : List Nat)
    (h : OverflowTail (17::p) s 9 0 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hz1 : z=1 := by
    simp only [SevenColumn.carry] at hy
    omega
  rw [hz1] at hv
  simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hv
  omega

theorem actual_ten_seventeen_zero_sixteen_fifth_impossible
    (t L A : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hA : 2≤A) (hA9 : A≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[10,17,0,16,A]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_5_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 5=[10,17,0,16,A] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 5 [10,17,0,16,A] ha hK hzero hip'
    obtain ⟨B,hB,hpre⟩ := ten_seventeen_zero_sixteen_ng_fifth A _ hA hA9 rel
    have hbound := actual_five_eight_ten_seven_fifth_bound
      (t-1) K B e (by omega) he hpre
    omega
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 10 [17,0,16,A] q K ha
      (by change 5≤K; exact hK) hg hip'
    exact ten_seventeen_g_false [0,16,A] _ frame.2


private theorem one_nine_eight_seven_fifth_source_guards
    (w A : Nat) (hw : w<2)
    (h : OverflowTail [9,8,7,9+5*w] [17,0,16,A] 10 1 1) :
    2≤A ∧ A≠9 := by
  obtain ⟨a,p,s1,hs0,_ha,_hp,_hy0,_hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have ha17 : a=17 := (congrArg (fun xs : List Nat => xs.getD 0 0) hs0).symm
  have hs1 : s1=[0,16,A] := (congrArg List.tail hs0).symm
  rw [ha17,hs1] at tail0
  change OverflowTail [8,7,9+5*w] [0,16,A] 17 1 p at tail0
  obtain ⟨b,q,s2,hs2,_hb,_hq,_hy1,_hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  have hb0 : b=0 := (congrArg (fun xs : List Nat => xs.getD 0 0) hs2).symm
  have hs2' : s2=[16,A] := (congrArg List.tail hs2).symm
  rw [hb0,hs2'] at tail1
  change OverflowTail [7,9+5*w] [16,A] 0 0 q at tail1
  obtain ⟨c,r,s3,hs3,_hc,hr,_hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  have hc16 : c=16 := (congrArg (fun xs : List Nat => xs.getD 0 0) hs3).symm
  have hs3' : s3=[A] := (congrArg List.tail hs3).symm
  have hr1 : r=1 := by
    rw [hc16] at hv2
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add,Nat.reduceMod] at hv2
    omega
  rw [hc16,hr1,hs3'] at tail2
  change OverflowTail [9+5*w] [A] 16 1 1 at tail2
  obtain ⟨a4,m,_s4,hs4,ha4,hm,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  have ha4A : a4=A := (congrArg (fun xs : List Nat => xs.getD 0 0) hs4).symm
  rw [ha4A] at ha4 hv3 tail3
  obtain ⟨n,hn,hreverse⟩ := tail3.outer_carry
  have hv3' : 7+(2+5*w)=lowDigit A 1+lowDigit (7+9*1) m := by
    change 7+(2+5*w)=lowDigit A 1+lowDigit 16 m
    omega
  obtain ⟨hAeq,_hlower⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      7 (2+5*w) 1 A m n (by omega) (by omega) (by decide)
      ha4 hm hn hy3 hv3' hreverse
  constructor
  · omega
  · intro hA9
    omega

theorem actual_one_nine_eight_seven_nine_fourteen_impossible
    (t L w : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hw : w<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,7,9+5*w]) : False := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[1,9,8,7] at hp4
  obtain ⟨e,K,he,_hK,_ht,hKL,_hwidth,hcols,hg,hpre4⟩ :=
    Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source
      t L d (by omega) hd hp4
  have h0 : columnSum e K 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hpre4
  have h1 : columnSum e K 1=17 := congrArg (fun xs : List Nat => xs.getD 1 0) hpre4
  have h2 : columnSum e K 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hpre4
  have h3 : columnSum e K 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) hpre4
  have hpre5 : wordPrefix (columnSum e K) 5=[10,17,0,16,columnSum e K 4] := by
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2,columnSum e K 3,
      columnSum e K 4]=[10,17,0,16,columnSum e K 4]
    rw [h0,h1,h2,h3]
  have hip : wordPrefix (nextColumns (columnSum e K) K) 5=[1,9,8,7,9+5*w] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 5=wordPrefix (columnSum d L) 5 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
          nextColumns (columnSum e K) K 4]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      _ = [1,9,8,7,9+5*w] := hp
  have frame := growing_prefix_frame 1 [9,8,7,9+5*w] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 5≤K; omega) hg hip
  have hsegment : segment (columnSum e K) 1 4=[17,0,16,columnSum e K 4] := by
    change [columnSum e K 1,columnSum e K 2,columnSum e K 3,columnSum e K 4]=
      [17,0,16,columnSum e K 4]
    rw [h1,h2,h3]
  have rel := frame.2
  change OverflowTail [9,8,7,9+5*w] (segment (columnSum e K) 1 4)
    (overflowFirst 1) (SevenColumn.carry (overflowFirst 1) 0) 1 at rel
  rw [hsegment] at rel
  obtain ⟨hA,hA9⟩ := one_nine_eight_seven_fifth_source_guards w _ hw rel
  exact actual_ten_seventeen_zero_sixteen_fifth_impossible
    (t-1) K (columnSum e K 4) e (by omega) hA hA9 he hpre5

#print axioms actual_five_eight_ten_seven_fifth_bound
#print axioms actual_ten_seventeen_zero_sixteen_fifth_impossible
#print axioms actual_one_nine_eight_seven_nine_fourteen_impossible

end Actual196OneNineEightSevenFifthObstruction
