import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Source-only C2 b-zero entrance restriction.
The source-nine equality case at output [2,8,9,13] is retained until
the SAME fifth-column lower bound excludes it. No four-column exclusion
of [2,8,9,13] is asserted.
The three private frame utilities are exact attributed copies from accepted
Actual196C2BOneGrowingRestriction b3e6cdb7, with zero novelty.
All generic growing balances are reused from the accepted RootOne provider.
Native verification is reserved to the parent controller.
-/
namespace Actual196C2NineFourteenNineRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_four_frame
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4 = [a,b,c,d]) :
    q 2 = c ∧ q 3 = d ∧
    DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) ∧
    DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  have hc3 : DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10 = _
    rw [h0,h1,h2]
    rfl
  have hc4 : DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = _
    rw [h3,hc3]
  exact ⟨h2,h3,hc3,hc4⟩


private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm



private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he




private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5=[q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem growing_four_bounds
    (A B C v : Nat) (s : List Nat)
    (hB : 1≤B) (hB8 : B≤8) (hC : 1≤C) (hC8 : C≤8)
    (tail0 : OverflowTail [A+B,B+C,v] s (A+9) 1 1) :
    C≤v+1 ∧ v≤C+10 := by
  obtain ⟨a,p,s1,_hs1,ha,hp,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r,hr,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance A B 1 a p r
    hB hB8 (by decide) ha hp hr hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨b,q,s2,_hs2,hb,hq,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨z,hz,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance B C p b q z
    hC hC8 hp hb hq hz hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨c,n,_s3,_hs3,_hc,hn,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  exact growing_output_bounds C q v c n hq hn hy3 hv3

private theorem growing_maximum_balance (A p a z : Nat)
    (hp : p<2) (ha : a<19) (hz : z<2)
    (hy : SevenColumn.carry (A+9*p) z=p)
    (hv : A+10=lowDigit a p+lowDigit (A+9*p) z) :
    p=0 ∧ a=9 ∧ z=1 := by
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
  · rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    · change A/10=0 at hy
      change A+10=a%10+A%10 at hv
      have hAsmall : A<10 := by omega
      rw [Nat.mod_eq_of_lt hAsmall] at hv
      have haRem : a%10<10 := Nat.mod_lt a (by decide)
      omega
    · change (A+1)/10=0 at hy
      change A+10=a%10+(A+1)%10 at hv
      have hAsmall : A+1<10 := by omega
      rw [Nat.mod_eq_of_lt hAsmall] at hv
      have haNine : a=9 := by omega
      exact ⟨rfl,haNine,rfl⟩
  · rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    · change (A+9)/10=1 at hy
      change A+10=(a+1)%10+(A+9)%10 at hv
      have hAremainder : (A+9)%10+10=A+9 := by omega
      have haRem : (a+1)%10<10 := Nat.mod_lt (a+1) (by decide)
      omega
    · change (A+10)/10=1 at hy
      change A+10=(a+1)%10+(A+10)%10 at hv
      have hAremainder : (A+10)%10+10=A+10 := by omega
      have haRem : (a+1)%10<10 := Nat.mod_lt (a+1) (by decide)
      omega

private theorem four_seventeen_growing_impossible
    (a b : Nat) (s : List Nat)
    (tail0 : OverflowTail [17,a,b] s 13 1 1) : False := by
  obtain ⟨x,z,_s1,_hs1,_hx,hz,hy,hv,_tail1⟩ := overflow_uncons tail0
  have h := growing_output_bounds 4 1 17 x z (by decide) hz hy hv
  omega

private theorem two_eight_nine_thirteen_high_growing_impossible
    (v : Nat) (s : List Nat) (hv10 : 10≤v)
    (tail0 : OverflowTail [8,9,13,v] s 11 1 1) : False := by
  obtain ⟨a,p,s1,_hs1,ha,hp,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r,hr,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 6 1 a p r
    (by decide) (by decide) (by decide) ha hp hr hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨b,q,s2,_hs2,hb,hq,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨z,hz,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 3 p b q z
    (by decide) (by decide) hp hb hq hz hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨c,n,s3,_hs3,hc,hn,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hq0,hc9,hn1⟩ := growing_maximum_balance 3 q c n hq hc hn hy3 hv3
  rw [hq0,hc9,hn1] at tail3
  change OverflowTail [v] s3 9 0 1 at tail3
  obtain ⟨d,m,_s4,_hs4,_hd,hm,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hm1 : m=1 := by
    simp only [SevenColumn.carry] at hy4
    omega
  rw [hm1] at hv4
  simp only [SevenColumn.lowDigit] at hv4
  omega

private theorem actual_head_one_tail_impossible
    (t L a b c : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,a,b,c])
    (hdead : ∀ s, OverflowTail [a,b,c] s 10 1 1 → False) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 := by
    have h := congrArg (fun s : List Nat => s.getD 0 0) hp
    exact h
  obtain ⟨e,K,he,hw,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have ha : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hKL : K+1=L := by simpa [nextWidth,hg] using hw
  have himage := (image_four (columnSum e K) K L d (by omega) hcols).trans hp
  obtain ⟨_hfirst,htail⟩ := growing_four_frame 1 a b c
    (by decide) (by decide) (columnSum e K) K ha (by omega) hg himage
  exact hdead _ htail

theorem actual_one_four_six_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,6,1]) : False := by
  apply actual_head_one_tail_impossible t L 4 6 1 d hL hd hp
  intro s tail0
  have h := growing_four_bounds 1 3 3 1 s
    (by decide) (by decide) (by decide) (by decide) tail0
  omega

theorem actual_one_four_four_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,4,16]) : False := by
  apply actual_head_one_tail_impossible t L 4 4 16 d hL hd hp
  intro s tail0
  have h := growing_four_bounds 1 3 1 16 s
    (by decide) (by decide) (by decide) (by decide) tail0
  omega

private theorem two_eight_twelve_three_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,8,12,3] s 0 0) :
    s=[1,4,6,1] := by
  obtain ⟨a,b,c,d,p,q,r,z,hs,ha,hb,hc,hd,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 8 12 3 s h
  have h0 : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    constructor <;> omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : b=4 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    constructor <;> omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : c=6 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    constructor <;> omega
  rcases h2 with ⟨rfl,rfl⟩
  have h3 : d=1 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    constructor <;> omega
  rcases h3 with ⟨rfl,rfl⟩
  exact hs

private theorem two_eight_nine_thirteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,8,9,13] s 0 0) :
    s=[1,4,4,16] := by
  obtain ⟨a,b,c,d,p,q,r,z,hs,ha,hb,hc,hd,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 8 9 13 s h
  have h0 : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    constructor <;> omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : b=4 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    constructor <;> omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : c=4 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    constructor <;> omega
  rcases h2 with ⟨rfl,rfl⟩
  have h3 : d=16 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    constructor <;> omega
  rcases h3 with ⟨rfl,rfl⟩
  exact hs

private theorem four_seventeen_four_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,17,4,8] s 0 0) :
    s=[2,8,12,3] := by
  obtain ⟨a,b,c,d,p,q,r,z,hs,ha,hb,hc,hd,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 4 17 4 8 s h
  have h0 : a=2 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    constructor <;> omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : b=8 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    constructor <;> omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : c=12 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    constructor <;> omega
  rcases h2 with ⟨rfl,rfl⟩
  have h3 : d=3 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    constructor <;> omega
  rcases h3 with ⟨rfl,rfl⟩
  exact hs

private theorem nine_fourteen_nine_sixteen_nongrowing_sources
    (s : List Nat) (h : NoOverflow [9,14,9,16] s 0 0) :
    s=[4,17,4,8] ∨ s=[4,17,9,7] := by
  obtain ⟨a,b,c,d,p,q,r,z,hs,ha,hb,hc,hd,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 9 14 9 16 s h
  have h0 : a=4 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    constructor <;> omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : b=17 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    constructor <;> omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : (c=4 ∨ c=9) ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    constructor <;> omega
  rcases h2 with ⟨hcChoice,rfl⟩
  rcases hcChoice with rfl | rfl
  · have h3 : d=8 ∧ z=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      constructor <;> omega
    rcases h3 with ⟨rfl,rfl⟩
    exact Or.inl hs
  · have h3 : d=7 ∧ z=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      constructor <;> omega
    rcases h3 with ⟨rfl,rfl⟩
    exact Or.inr hs

private theorem four_seventeen_nine_seven_nongrowing_sources
    (s : List Nat) (h : NoOverflow [4,17,9,7] s 0 0) :
    s=[2,8,9,13] ∨ s=[2,8,14,13] := by
  obtain ⟨a,b,c,d,p,q,r,z,hs,ha,hb,hc,hd,hp,hq,hr,hz,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 4 17 9 7 s h
  have h0 : a=2 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    constructor <;> omega
  rcases h0 with ⟨rfl,rfl⟩
  have h1 : b=8 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    constructor <;> omega
  rcases h1 with ⟨rfl,rfl⟩
  have h2 : (c=9 ∨ c=14) ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    constructor <;> omega
  rcases h2 with ⟨hcChoice,rfl⟩
  rcases hcChoice with rfl | rfl
  · have h3 : d=13 ∧ z=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      constructor <;> omega
    rcases h3 with ⟨rfl,rfl⟩
    exact Or.inl hs
  · have h3 : d=13 ∧ z=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      constructor <;> omega
    rcases h3 with ⟨rfl,rfl⟩
    exact Or.inr hs

theorem actual_two_eight_twelve_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,8,12,3]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,8,12,3] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hprefix
    apply short_forward_nongrowing 2 [8,12,3] (by decide) (by decide)
      (fun s tail0 => ?_) q K ha hK hprefix
    have h := growing_four_bounds 2 6 6 3 s
      (by decide) (by decide) (by decide) (by decide) tail0
    omega
  obtain ⟨e,K,he,hKL,_hw,_hcols,_hn,hno⟩ :=
    actual_nongrowing_four_relation t L 2 8 12 3 d hL hd hp hmode
  have hs := two_eight_twelve_three_nongrowing_source _ hno
  exact actual_one_four_six_one_impossible (t-1) K e (by omega) he hs

theorem actual_two_eight_nine_thirteen_high_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 6≤L) (hv : 10≤v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,8,9,13,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have ha : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK5 : 5≤K := by omega
  have himage5 := (image_five (columnSum e K) K L d (by omega) hcols).trans hp
  have hn : DecimalDigits.carry (columnSum e K) K=0 :=
    short_forward_nongrowing 2 [8,9,13,v] (by decide) (by decide)
      (fun s tail0 => two_eight_nine_thirteen_high_growing_impossible v s hv tail0)
      (columnSum e K) K ha hK5 himage5
  have hKL : K=L := by simpa [nextWidth,hn] using hw
  have hp4 : wordPrefix (columnSum d L) 4=[2,8,9,13] := by
    have h := congrArg (fun s : List Nat => s.take 4) hp
    exact h
  have himage4 := (image_four (columnSum e K) K L d (by omega) hcols).trans hp4
  have hno := nongrowing_prefix (columnSum e K) K 4 [2,8,9,13]
    ha (by omega) hn himage4
  have hs := two_eight_nine_thirteen_nongrowing_source _ hno
  exact actual_one_four_four_sixteen_impossible (t-1) K e (by omega) he hs

theorem actual_four_seventeen_four_eight_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,17,4,8]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,17,4,8] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 4 [17,4,8] (by decide) (by decide)
      (four_seventeen_growing_impossible 4 8) q K ha hK hprefix
  obtain ⟨e,K,he,hKL,_hw,_hcols,_hn,hno⟩ :=
    actual_nongrowing_four_relation t L 4 17 4 8 d hL hd hp hmode
  have hs := four_seventeen_four_eight_nongrowing_source _ hno
  exact actual_two_eight_twelve_three_impossible (t-1) K e (by omega) he hs

private theorem prefix_four_extend
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4=[a,b,c,d]) :
    wordPrefix q 5=[a,b,c,d,q 4] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=d at h3
  rw [prefix_five,h0,h1,h2,h3]

private theorem upper_one_middle_fifth (x z v : Nat)
    (hx : x<19) (hz : z<2) (hlo : 4≤v) (hhi : v≤14) (hne : v≠9)
    (hy : SevenColumn.carry x z=1)
    (hv : v=lowDigit x 0+lowDigit x z) :
    12≤x ∧ x≤17 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  constructor <;> omega

private theorem upper_one_large_fifth (x z v : Nat)
    (hx : x<19) (hz : z<2) (hlo : 12≤v)
    (hy : SevenColumn.carry x z=1)
    (hv : v=lowDigit x 1+lowDigit x z) :
    15≤x := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

private theorem upper_zero_middle_fifth (x z v : Nat)
    (hx : x<19) (hz : z<2) (hlo : 12≤v) (hhi : v≤17)
    (hy : SevenColumn.carry x z=0)
    (hv : v=lowDigit x 1+lowDigit x z) :
    5≤x ∧ x≤8 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  constructor <;> omega

def NineFourteenNineEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ a b, Canonical (orbit 196 (t-1)) a L ∧
    Canonical (orbit 196 (t-2)) b L ∧
    nextWidth (columnSum a L) L=L ∧
    (∀ i, i<L → nextColumns (columnSum a L) L i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum a L) L=0 ∧
    wordPrefix (columnSum a L) 4=[4,17,9,7] ∧
    DecimalDigits.carry (columnSum a L) (L-4)=1 ∧
    12≤columnSum a L 4 ∧ columnSum a L 4≤17 ∧
    nextWidth (columnSum b L) L=L ∧
    (∀ i, i<L → nextColumns (columnSum b L) L i=columnSum a L i) ∧
    DecimalDigits.carry (columnSum b L) L=0 ∧
    wordPrefix (columnSum b L) 4=[2,8,14,13] ∧
    DecimalDigits.carry (columnSum b L) (L-4)=0 ∧
    5≤columnSum b L 4 ∧ columnSum b L 4≤8

theorem actual_nine_fourteen_nine_sixteen_earlier_history
    (t L v : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hvlo : 4≤v) (hvhi : v≤14) (hvne : v≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[9,14,9,16,v]) :
    NineFourteenNineEarlierHistory t L d := by
  have hp4 : wordPrefix (columnSum d L) 4=[9,14,9,16] := by
    have h := congrArg (fun s : List Nat => s.take 4) hp
    exact h
  have hmodeA : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[9,14,9,16] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hprefix
    apply short_forward_nongrowing 9 [14,9,16] (by decide) (by decide)
      (fun s tail0 => ?_) q K ha hK hprefix
    have h := growing_four_bounds 9 5 4 16 s
      (by decide) (by decide) (by decide) (by decide) tail0
    omega
  obtain ⟨a,K,ha,hKL,hwidthA,hcolsA,hnA,hnoA⟩ :=
    actual_nongrowing_four_relation t L 9 14 9 16 d (by omega) hd hp4 hmodeA
  subst K
  have hchoicesA := nine_fourteen_nine_sixteen_nongrowing_sources _ hnoA
  have hpA : wordPrefix (columnSum a L) 4=[4,17,9,7] := by
    rcases hchoicesA with hbad | hgood
    · exact False.elim
        (actual_four_seventeen_four_eight_impossible (t-1) L a (by omega) ha hbad)
    · exact hgood
  let qa := columnSum a L
  have haa : Admissible L qa := canonical_admissible _ _ _ ha
  have hfa := prefix_four_frame qa 4 17 9 7 hpA
  have ha3 : qa 3=7 := hfa.2.1
  have hal3 : DecimalDigits.carry qa 3=1 := hfa.2.2.1
  have hal4 : DecimalDigits.carry qa 4=0 := hfa.2.2.2
  have hd3 : columnSum d L 3=16 := by
    have h := congrArg (fun s : List Nat => s.getD 3 0) hp
    exact h
  have hd4 : columnSum d L 4=v := by
    have h := congrArg (fun s : List Nat => s.getD 4 0) hp
    exact h
  have hAcols : ∀ i, i<L → nextColumns qa L i=columnSum d L i := hcolsA
  have hAe3 := nongrowing_emission qa L 3 haa (by omega) hnA
  change nextColumns qa L 3=
    lowDigit (qa 3) (DecimalDigits.carry qa 3)+
      lowDigit (qa 3) (DecimalDigits.carry qa (L-4)) at hAe3
  rw [hAcols 3 (by omega),hd3,ha3,hal3] at hAe3
  have hAr4bit := DecimalDigits.carry_bounded qa L haa.2.2.1 (L-4) (by omega)
  have hAr4 : DecimalDigits.carry qa (L-4)=1 := by
    simp only [SevenColumn.lowDigit] at hAe3
    omega
  have hAr5bit := DecimalDigits.carry_bounded qa L haa.2.2.1 (L-5) (by omega)
  have hAtransition := reverse_frame qa L 4 haa (by omega)
  change SevenColumn.carry (qa 4) (DecimalDigits.carry qa (L-5))=
    DecimalDigits.carry qa (L-4) at hAtransition
  rw [hAr4] at hAtransition
  have hAe4 := nongrowing_emission qa L 4 haa (by omega) hnA
  change nextColumns qa L 4=
    lowDigit (qa 4) (DecimalDigits.carry qa 4)+
      lowDigit (qa 4) (DecimalDigits.carry qa (L-5)) at hAe4
  rw [hAcols 4 (by omega),hd4,hal4] at hAe4
  have ha4bound : qa 4<19 := by
    have h := haa.2.2.1 4 (by omega)
    omega
  have hAfifth := upper_one_middle_fifth (qa 4)
    (DecimalDigits.carry qa (L-5)) v ha4bound (by omega)
    hvlo hvhi hvne hAtransition hAe4
  have hmodeB : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,17,9,7] →
      DecimalDigits.carry q K=0 := by
    intro q K hq hK hprefix
    exact short_forward_nongrowing 4 [17,9,7] (by decide) (by decide)
      (four_seventeen_growing_impossible 9 7) q K hq hK hprefix
  obtain ⟨b,H,hb,hHL,hwidthB,hcolsB,hnB,hnoB⟩ :=
    actual_nongrowing_four_relation (t-1) L 4 17 9 7 a (by omega) ha hpA hmodeB
  subst H
  let qb := columnSum b L
  have hba : Admissible L qb := canonical_admissible _ _ _ hb
  have hBcols : ∀ i, i<L → nextColumns qb L i=qa i := hcolsB
  have hb4bound : qb 4<19 := by
    have h := hba.2.2.1 4 (by omega)
    omega
  have hBr4bit := DecimalDigits.carry_bounded qb L hba.2.2.1 (L-4) (by omega)
  have hBr5bit := DecimalDigits.carry_bounded qb L hba.2.2.1 (L-5) (by omega)
  have hchoicesB := four_seventeen_nine_seven_nongrowing_sources _ hnoB
  have hpB : wordPrefix qb 4=[2,8,14,13] := by
    rcases hchoicesB with hbad | hgood
    · have hfb := prefix_four_frame qb 2 8 9 13 hbad
      have hb3 : qb 3=13 := hfb.2.1
      have hbl3 : DecimalDigits.carry qb 3=0 := hfb.2.2.1
      have hbl4 : DecimalDigits.carry qb 4=1 := hfb.2.2.2
      have hBe3 := nongrowing_emission qb L 3 hba (by omega) hnB
      change nextColumns qb L 3=
        lowDigit (qb 3) (DecimalDigits.carry qb 3)+
          lowDigit (qb 3) (DecimalDigits.carry qb (L-4)) at hBe3
      rw [hBcols 3 (by omega),ha3,hb3,hbl3] at hBe3
      have hBr4 : DecimalDigits.carry qb (L-4)=1 := by
        simp only [SevenColumn.lowDigit] at hBe3
        omega
      have hBtransition := reverse_frame qb L 4 hba (by omega)
      change SevenColumn.carry (qb 4) (DecimalDigits.carry qb (L-5))=
        DecimalDigits.carry qb (L-4) at hBtransition
      rw [hBr4] at hBtransition
      have hBe4 := nongrowing_emission qb L 4 hba (by omega) hnB
      change nextColumns qb L 4=
        lowDigit (qb 4) (DecimalDigits.carry qb 4)+
          lowDigit (qb 4) (DecimalDigits.carry qb (L-5)) at hBe4
      rw [hBcols 4 (by omega),hbl4] at hBe4
      have hBlarge := upper_one_large_fifth (qb 4)
        (DecimalDigits.carry qb (L-5)) (qa 4)
        hb4bound (by omega) hAfifth.1 hBtransition hBe4
      have hbad5 := prefix_four_extend qb 2 8 9 13 hbad
      exact False.elim
        (actual_two_eight_nine_thirteen_high_impossible ((t-1)-1) L
          (qb 4) b hL (by omega) hb hbad5)
    · exact hgood
  have hfb := prefix_four_frame qb 2 8 14 13 hpB
  have hb3 : qb 3=13 := hfb.2.1
  have hbl3 : DecimalDigits.carry qb 3=1 := hfb.2.2.1
  have hbl4 : DecimalDigits.carry qb 4=1 := hfb.2.2.2
  have hBe3 := nongrowing_emission qb L 3 hba (by omega) hnB
  change nextColumns qb L 3=
    lowDigit (qb 3) (DecimalDigits.carry qb 3)+
      lowDigit (qb 3) (DecimalDigits.carry qb (L-4)) at hBe3
  rw [hBcols 3 (by omega),ha3,hb3,hbl3] at hBe3
  have hBr4 : DecimalDigits.carry qb (L-4)=0 := by
    simp only [SevenColumn.lowDigit] at hBe3
    omega
  have hBtransition := reverse_frame qb L 4 hba (by omega)
  change SevenColumn.carry (qb 4) (DecimalDigits.carry qb (L-5))=
    DecimalDigits.carry qb (L-4) at hBtransition
  rw [hBr4] at hBtransition
  have hBe4 := nongrowing_emission qb L 4 hba (by omega) hnB
  change nextColumns qb L 4=
    lowDigit (qb 4) (DecimalDigits.carry qb 4)+
      lowDigit (qb 4) (DecimalDigits.carry qb (L-5)) at hBe4
  rw [hBcols 4 (by omega),hbl4] at hBe4
  have hBfifth := upper_zero_middle_fifth (qb 4)
    (DecimalDigits.carry qb (L-5)) (qa 4)
    hb4bound (by omega) hAfifth.1 hAfifth.2 hBtransition hBe4
  have hbtime : Canonical (orbit 196 (t-2)) b L := by
    simpa only [show (t-1)-1=t-2 by omega] using hb
  exact ⟨a,b,ha,hbtime,hwidthA,hcolsA,hnA,hpA,hAr4,hAfifth.1,hAfifth.2,
    hwidthB,hcolsB,hnB,hpB,hBr4,hBfifth.1,hBfifth.2⟩

end Actual196C2NineFourteenNineRestriction

#print axioms Actual196C2NineFourteenNineRestriction.actual_one_four_six_one_impossible
#print axioms Actual196C2NineFourteenNineRestriction.actual_one_four_four_sixteen_impossible
#print axioms Actual196C2NineFourteenNineRestriction.actual_two_eight_twelve_three_impossible
#print axioms Actual196C2NineFourteenNineRestriction.actual_two_eight_nine_thirteen_high_impossible
#print axioms Actual196C2NineFourteenNineRestriction.actual_four_seventeen_four_eight_impossible
#print axioms Actual196C2NineFourteenNineRestriction.actual_nine_fourteen_nine_sixteen_earlier_history
