import P196.CapActualSixThirteenNineEightFifth
import P196.Actual196SixThirteenNineSevenModeGuards
import P196.Actual196EightThreeSmallThirdObstruction

/-!
Correlated actual ancestors of the selected fifteen-head family.
The three prefix/image/growing-frame helpers are exact attributed text from
CapActualSixThirteenNineEightFifth and receive zero new mathematical credit.
All full maps, true widths and original witnesses are retained.
The fifth binary choice and the later source-nine alternatives remain open.
-/
namespace CapActualFifteenSevenSelectedAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique)
open Actual196SixThirteenNineSevenModeGuards
open Actual196EightThreeSmallThirdObstruction
open CapActualSixThirteenNineEightFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5=[q 0,q 1,q 2,q 3,q 4] := by
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5≤L)
    (hcols : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem growing_five_frame
    (v a b c d : Nat) (hv1 : 1≤v) (hv9 : v≤9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5≤K)
    (ho : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 5=[v,a,b,c,d]) :
    q 0=v+9 ∧ OverflowTail [a,b,c,d] (segment q 1 4) (v+9) 1 1 := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (nextColumns q K) 4=[v,a,b,c] at hp4
  have hzero := (growing_four_frame v a b c hv1 hv9 q K ha
    (by omega) ho hp4).1
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4=[a,b,c,d] at hrest
  have hlow : SevenColumn.carry (v+9) 0=1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hrest,hzero,hlow] at htail
  exact ⟨hzero,htail⟩

private theorem fifteen_seven_nongrowing_source
    (q r z : Nat) (hq : q<2) (hr : r<2) (hz : z<2)
    (s : List Nat)
    (h : NoOverflow [15,7,2+9*q,6+9*r,2+9*z] s 0 0) :
    ∃ A, A<19 ∧ s=[7,13,10+5*q,12+5*r-10*q,A] ∧
      (q=0 → r=0 → A=10+5*z) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hf0,hp0,hl0⟩ :=
    nongrowing_inverse_unique 15 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have h0 : a0=7 := by simpa using hf0
  have hp01 : z0=1 := by simpa using hp0
  rw [hl0,hp01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hf1,hp1,hl1⟩ :=
    nongrowing_inverse_unique 7 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have h1 : a1=13 := by simpa using hf1
  have hp11 : z1=1 := by simpa using hp1
  rw [hl1,hp11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hf2,hp2,hl2⟩ :=
    nongrowing_inverse_unique (2+9*q) a2 1 1 z2
      (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 he2
  have hq01 : q=0 ∨ q=1 := by omega
  have h2 : a2=10+5*q := by
    rcases hq01 with rfl | rfl <;> simpa using hf2
  have hp2q : z2=1-q := by
    rcases hq01 with rfl | rfl <;> simpa using hp2
  rw [hl2,hp2q] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hf3,hp3,hl3⟩ :=
    nongrowing_inverse_unique (6+9*r) a3 1 (1-q) z3
      (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 he3
  have hr01 : r=0 ∨ r=1 := by omega
  have h3 : a3=12+5*r-10*q := by
    rcases hq01 with rfl | rfl <;>
      rcases hr01 with rfl | rfl <;> simpa using hf3
  have hp3r : z3=1-r := by
    rcases hr01 with rfl | rfl <;> simpa using hp3
  rw [hl3,hp3r] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨hf4,_hp4,_hl4⟩ :=
    nongrowing_inverse_unique (2+9*z) a4 (1-q) (1-r) z4
      (by omega) (by omega) (by omega) ha4 (by omega) hz4 hy4 he4
  cases tail4
  refine ⟨a4,ha4,?_,?_⟩
  · rw [hs0,hs1,hs2,hs3,hs4,h0,h1,h2,h3]
  · intro hq0 hr0
    have hz01 : z=0 ∨ z=1 := by omega
    rcases hz01 with rfl | rfl <;> simpa [hq0,hr0] using hf4

private theorem growing_fifteen_after_six
    (p a z w : Nat) (hp : p<2) (ha : a<19) (hz : z<2) (hw : w<2)
    (_hy : SevenColumn.carry (6+9*p) z=p)
    (he : 15=SevenColumn.lowDigit a p+SevenColumn.lowDigit (6+9*p) z)
    (hnext : SevenColumn.carry a w=z) :
    a=9+9*z ∧ SevenColumn.carry a p=z := by
  have hp01 : p=0 ∨ p=1 := by omega
  have hz01 : z=0 ∨ z=1 := by omega
  have hw01 : w=0 ∨ w=1 := by omega
  rcases hp01 with rfl | rfl <;>
    rcases hz01 with rfl | rfl <;>
    rcases hw01 with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceAdd,
      Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at * <;>
    constructor <;> omega

private theorem seven_thirteen_growing_source
    (q r z A : Nat) (hq : q<2) (hr : r<2) (hz : z<2)
    (hA : q=0 → r=0 → A=10+5*z)
    (s : List Nat)
    (h : OverflowTail [13,10+5*q,12+5*r-10*q,A] s 16 1 1) :
    q=0 ∧ r=0 ∧ ∃ u v w x,
      u<2 ∧ v<2 ∧ w<2 ∧ x<2 ∧
      s=[6+9*u,4+9*v,8+9*w,2+5*z+9*x] := by
  obtain ⟨a,u,_s1,hs0,ha,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,v,_s2,hs1,hb,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,w,_s3,hs2,hc,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,x,_s4,hs3,hD,hx,hy3,he3,tail3⟩ := overflow_uncons tail2
  cases tail3 with
  | nil terminal =>
    obtain ⟨n,hn,hnext⟩ := terminal
    obtain ⟨haeq,halow⟩ := growing_source_balance 7 6 1 a u v
      (by decide) (by decide) (by decide) ha hu hv hy0 he0 hy1
    have hy1' : SevenColumn.carry (6+9*u) v=u := by
      simpa only [haeq] using hy1
    have he1' :
        10+5*q=SevenColumn.lowDigit b u+SevenColumn.lowDigit (6+9*u) v := by
      rw [halow,haeq] at he1
      exact he1
    have hq01 : q=0 ∨ q=1 := by omega
    have hq0 : q=0 := by
      rcases hq01 with hq0 | hq1
      · exact hq0
      · have he15 :
            15=SevenColumn.lowDigit b u+SevenColumn.lowDigit (6+9*u) v := by
          simpa only [hq1,Nat.reduceMul,Nat.reduceAdd] using he1'
        obtain ⟨hbeq,hblow⟩ := growing_fifteen_after_six
          u b v w hu hb hv hw hy1' he15 hy2
        have hy2' : SevenColumn.carry (9+9*v) w=v := by
          simpa only [hbeq] using hy2
        have he2' :
            12+5*r-10=SevenColumn.lowDigit c v+SevenColumn.lowDigit (9+9*v) w := by
          have he2q := he2
          rw [halow,hblow,hbeq,hq1] at he2q
          simpa only [Nat.mul_one] using he2q
        have hbnd := growing_output_bounds 9 v (12+5*r-10) c w hv hw hy2' he2'
        omega
    have he10 :
        10=SevenColumn.lowDigit b u+SevenColumn.lowDigit (6+9*u) v := by
      simpa only [hq0,Nat.mul_zero,Nat.add_zero] using he1'
    obtain ⟨hbeq,hblow⟩ := growing_source_balance 6 4 u b v w
      (by decide) (by decide) hu hb hv hw hy1' he10 hy2
    have hy2' : SevenColumn.carry (4+9*v) w=v := by
      simpa only [hbeq] using hy2
    have he2' :
        12+5*r=SevenColumn.lowDigit c v+SevenColumn.lowDigit (4+9*v) w := by
      rw [halow,hblow,hbeq,hq0] at he2
      simpa only [Nat.mul_zero,Nat.sub_zero] using he2
    have hbnd := growing_output_bounds 4 v (12+5*r) c w hv hw hy2' he2'
    have hr0 : r=0 := by omega
    have he12 :
        12=SevenColumn.lowDigit c v+SevenColumn.lowDigit (4+9*v) w := by
      simpa only [hr0,Nat.mul_zero,Nat.add_zero] using he2'
    obtain ⟨hceq,hclow⟩ := growing_source_balance 4 8 v c w x
      (by decide) (by decide) hv hc hw hx hy2' he12 hy3
    have hy3' : SevenColumn.carry (8+9*w) x=w := by
      simpa only [hceq] using hy3
    have he3' :
        8+(2+5*z)=SevenColumn.lowDigit D w+SevenColumn.lowDigit (8+9*w) x := by
      have hAeq := hA hq0 hr0
      rw [halow,hblow,hclow,hceq,hAeq] at he3
      simpa only [← Nat.add_assoc,Nat.reduceAdd] using he3
    obtain ⟨hDeq,_hDlow⟩ := growing_source_balance 8 (2+5*z) w D x n
      (by omega) (by omega) hw hD hx hn hy3' he3' hnext
    refine ⟨hq0,hr0,u,v,w,x,hu,hv,hw,hx,?_⟩
    rw [hs0,hs1,hs2,hs3,haeq,hbeq,hceq,hDeq]

private theorem actual_sixteen_six_selected_impossible
    (t L b w : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,6,4+9*b,w]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[16,6,4+9*b,w] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hip
    change nextColumns q K 0=16 at h0
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 16 6 (4+9*b) w d hL hd hp hmode
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  obtain ⟨hf0,hp0,hl0⟩ :=
    nongrowing_inverse_unique 16 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha08 : a0=8 := by simpa using hf0
  have hz00 : z0=0 := by simpa using hp0
  rw [hl0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hf1,hp1,hl1⟩ :=
    nongrowing_inverse_unique 6 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha13 : a1=3 := by simpa using hf1
  have hz10 : z1=0 := by simpa using hp1
  rw [hl1,hz10] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hf2,_hp2,_hl2⟩ :=
    nongrowing_inverse_unique (4+9*b) a2 0 0 z2
      (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 he2
  have hb01 : b=0 ∨ b=1 := by omega
  have ha2eq : a2=2+4*b := by
    rcases hb01 with rfl | rfl <;> simpa using hf2
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs0
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs0
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hs0
  change columnSum e K 0=a0 at h0
  have h1' : columnSum e K 1=a1 := by simpa only [hs1] using h1
  have h2' : columnSum e K 2=a2 := by simpa only [hs1,hs2] using h2
  have hpE : wordPrefix (columnSum e K) 4=
      [8,3,2+4*b,columnSum e K 3] := by
    rw [prefix_four,h0,h1',h2',ha08,ha13,ha2eq]
  exact actual_eight_three_small_third_impossible
    (t-1) K (2+4*b) (columnSum e K 3) e (by omega) (by omega) he hpE

def SelectedFifteenAncestry
    (t L z : Nat) (d : Nat → Nat) : Prop :=
  6≤L ∧ ∃ e K f H a b c,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧ t-1<t ∧
    wordPrefix (columnSum e K) 5=[7,13,10,12,10+5*z] ∧
    NoOverflow [15,7,2,6,2+9*z] (wordPrefix (columnSum e K) 5) 0 0 ∧
    Canonical (orbit 196 ((t-1)-1)) f H ∧ 5≤H ∧ H+1=K ∧
    nextWidth (columnSum f H) H=K ∧
    (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f H) H=1 ∧ (t-1)-1<t-1 ∧
    a<2 ∧ b<2 ∧ c<2 ∧
    wordPrefix (columnSum f H) 5=[16,15,4+9*a,8+9*b,2+5*z+9*c] ∧
    OverflowTail [13,10,12,10+5*z] (segment (columnSum f H) 1 4) 16 1 1

theorem actual_fifteen_selected_ancestry
    (t L p q r z : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hp : p<2) (hq : q<2) (hr : r<2) (hz : z<2)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 5=
      [15,7+9*p,2+9*q,6+9*r,2+9*z]) :
    p=0 ∧ q=0 ∧ r=0 ∧ SelectedFifteenAncestry t L z d := by
  have hp0 : p=0 := by
    by_cases hp0 : p=0
    · exact hp0
    · have hp1 : p=1 := by omega
      have htwo := congrArg (fun xs : List Nat => xs.take 2) hprefix
      change wordPrefix (columnSum d L) 2=[15,7+9*p] at htwo
      have hbad : wordPrefix (columnSum d L) 2=[15,16] := by
        simpa only [hp1,Nat.reduceMul,Nat.reduceAdd] using htwo
      exact False.elim (actual_fifteen_sixteen_impossible
        t L d (by omega) hd hbad)
  have hprefix' : wordPrefix (columnSum d L) 5=
      [15,7,2+9*q,6+9*r,2+9*z] := by
    simpa only [hp0,Nat.mul_zero,Nat.add_zero] using hprefix
  have hL6 : 6≤L := by
    by_cases hsix : 6≤L
    · exact hsix
    · have hL5 : L=5 := by omega
      have ha := canonical_admissible _ _ _ hd
      have hs := ha.2.2.2.1 0 (by omega)
      have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix'
      have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hprefix'
      change columnSum d L 0=15 at h0
      change columnSum d L 4=2+9*z at h4
      have heq : columnSum d L 0=columnSum d L 4 := by
        simpa only [hL5,Nat.reduceSub] using hs
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwE,hcolsE⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let R := columnSum e K
  have haR : Admissible K R := canonical_admissible _ _ _ he
  change nextWidth R K=L at hwE
  have hmax : L≤K+1 := by
    rw [← hwE]
    unfold nextWidth
    split <;> omega
  have hK5 : 5≤K := by omega
  have hipE : wordPrefix (nextColumns R K) 5=
      [15,7,2+9*q,6+9*r,2+9*z] :=
    (image_five R K L d hL hcolsE).trans hprefix'
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hipE
  change nextColumns R K 0=15 at hhead
  have hoE : DecimalDigits.carry R K=0 :=
    forward_head_gt_ten_nongrowing R K haR (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry R K=0 then K else K+1)=L at hwE
    rw [if_pos hoE] at hwE
    exact hwE
  have hwE' : nextWidth R K=L := by
    simpa only [nextWidth,hoE,if_true] using hKL
  have hno := nongrowing_prefix R K 5
    [15,7,2+9*q,6+9*r,2+9*z] haR hK5 hoE hipE
  obtain ⟨A,_hA,hs,hAeq⟩ := fifteen_seven_nongrowing_source q r z hq hr hz _ hno
  have hRtwo := congrArg (fun xs : List Nat => xs.take 2) hs
  change wordPrefix R 2=[7,13] at hRtwo
  obtain ⟨f,H,hf,hHK,hoF,hcolsF⟩ :=
    actual_seven_thirteen_growing_predecessor (t-1) K e (by omega) he hRtwo
  let F := columnSum f H
  have haF : Admissible H F := canonical_admissible _ _ _ hf
  have hH5 : 5≤H := by omega
  have hwF : nextWidth F H=K := by
    change (if DecimalDigits.carry F H=0 then H else H+1)=K
    rw [if_neg (by omega : DecimalDigits.carry F H≠0)]
    exact hHK
  have hipF : wordPrefix (nextColumns F H) 5=
      [7,13,10+5*q,12+5*r-10*q,A] :=
    (image_five F H K e hK5 hcolsF).trans hs
  obtain ⟨hF0,htailF⟩ := growing_five_frame 7 13 (10+5*q)
    (12+5*r-10*q) A (by decide) (by decide) F H haF hH5 hoF hipF
  obtain ⟨hq0,hr0,u,v,w,x,hu,hv,hw,hx,hsF⟩ :=
    seven_thirteen_growing_source q r z A hq hr hz hAeq _ htailF
  have hAfinal : A=10+5*z := hAeq hq0 hr0
  have hRfive : wordPrefix R 5=[7,13,10,12,10+5*z] := by
    simpa only [hq0,hr0,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,hAfinal] using hs
  have hFfive : wordPrefix F 5=[16,6+9*u,4+9*v,8+9*w,2+5*z+9*x] := by
    change F 0::segment F 1 4=[16,6+9*u,4+9*v,8+9*w,2+5*z+9*x]
    rw [hF0,hsF]
  have hu1 : u=1 := by
    by_cases hu1 : u=1
    · exact hu1
    · have hu0 : u=0 := by omega
      have hp4 := congrArg (fun xs : List Nat => xs.take 4) hFfive
      change wordPrefix F 4=[16,6+9*u,4+9*v,8+9*w] at hp4
      have hbad : wordPrefix F 4=[16,6,4+9*v,8+9*w] := by
        simpa only [hu0,Nat.mul_zero,Nat.add_zero] using hp4
      exact False.elim (actual_sixteen_six_selected_impossible
        ((t-1)-1) H v (8+9*w) f hH5 hv hf hbad)
  have hFselected : wordPrefix F 5=[16,15,4+9*v,8+9*w,2+5*z+9*x] := by
    simpa only [hu1,Nat.reduceMul,Nat.reduceAdd] using hFfive
  have hno0 : NoOverflow [15,7,2,6,2+9*z] (wordPrefix R 5) 0 0 := by
    simpa only [hq0,hr0,Nat.mul_zero,Nat.add_zero] using hno
  have htail0 : OverflowTail [13,10,12,10+5*z] (segment F 1 4) 16 1 1 := by
    simpa only [hq0,hr0,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,hAfinal] using htailF
  have htE := actual_width_four_positive (t-1) K e (by omega) he
  exact ⟨hp0,hq0,hr0,hL6,e,K,f,H,v,w,x,he,hKL,hwE',hcolsE,hoE,
    by omega,hRfive,hno0,hf,hH5,hHK,hwF,hcolsF,hoF,by omega,
    hv,hw,hx,hFselected,htail0⟩

theorem actual_four_ten_sixteen_seven_fifteen_selected_ancestry
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,10,16,7,15]) :
    ∃ e K f H g J p q r z,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,6,9,17] ∧
      Canonical (orbit 196 ((t-1)-1)) f H ∧ 5≤H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 4=[6,13,9,8] ∧
      wordPrefix (columnSum e K) 5=[13,6,9,17,16] ∧
      wordPrefix (columnSum f H) 5=[6,13,9,8,8] ∧
      Canonical (orbit 196 (((t-1)-1)-1)) g J ∧ 5≤J ∧ J+1=H ∧
      nextWidth (columnSum g J) J=H ∧
      (∀ i, i<H → nextColumns (columnSum g J) J i=columnSum f H i) ∧
      DecimalDigits.carry (columnSum g J) J=1 ∧
      p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧
      wordPrefix (columnSum g J) 5=
        [15,7+9*p,2+9*q,6+9*r,2+9*z] ∧ p=0 ∧ q=0 ∧ r=0 ∧
      SelectedFifteenAncestry (((t-1)-1)-1) J z g := by
  obtain ⟨e,K,f,H,g,J,p,q,r,z,he,hK,hKL,hwE,hcolsE,hoE,hpE,
    hf,hH,hHK,hwF,hcolsF,hoF,hpF,hpE5,hpF5,hg,hJ,hJH,hwG,hcolsG,hoG,
    hp2,hq2,hr2,hz2,hpG5⟩ :=
    actual_four_ten_sixteen_seven_fifteen_three_predecessors t L d hL hd hp
  obtain ⟨hp0,hq0,hr0,hselected⟩ :=
    actual_fifteen_selected_ancestry (((t-1)-1)-1) J p q r z g
      hJ hp2 hq2 hr2 hz2 hg hpG5
  exact ⟨e,K,f,H,g,J,p,q,r,z,he,hK,hKL,hwE,hcolsE,hoE,hpE,
    hf,hH,hHK,hwF,hcolsF,hoF,hpF,hpE5,hpF5,hg,hJ,hJH,hwG,hcolsG,hoG,
    hp2,hq2,hr2,hz2,hpG5,hp0,hq0,hr0,hselected⟩

end CapActualFifteenSevenSelectedAncestry

#print axioms CapActualFifteenSevenSelectedAncestry.SelectedFifteenAncestry
#print axioms CapActualFifteenSevenSelectedAncestry.actual_fifteen_selected_ancestry
#print axioms CapActualFifteenSevenSelectedAncestry.actual_four_ten_sixteen_seven_fifteen_selected_ancestry
