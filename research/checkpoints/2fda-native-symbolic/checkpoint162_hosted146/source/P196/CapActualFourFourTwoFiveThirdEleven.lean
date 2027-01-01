import Lean
import P196.CapActualFifteenEightFourteenAncestorModes

/-!
An actual obstruction for the zero-third alternative in the retained
[4,4,2,5,V] growing ancestry. All prior actual witnesses are preserved.
The existing carry, prefix and canonical-predecessor framework is reused.
The complete [6,14,13,9,14] family remains open.
-/
namespace CapActualFourFourTwoFiveThirdEleven

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open CapActualSixFourteenThirteenFifthIncomingModes
open CapActualFifteenEightFourteenAncestorModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_positive_base_zero_false
    (A B W : Nat) (hB : 2≤B) (hB8 : B≤8) (s : List Nat)
    (h : OverflowTail [A+B,0,W] s (A+9) 1 1) : False := by
  obtain ⟨a,z,_s1,_hs0,ha,hz,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,r,_s2,_hs1,_hb,hr,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hshape,hlower⟩ := growing_source_balance
    A B 1 a z r (by omega) hB8 (by decide) ha hz hr hy0 he0 hy1
  have hreverse : SevenColumn.carry (B+9*z) r=z := by
    rw [←hshape]
    exact hy1
  have hemitted : 0=SevenColumn.lowDigit b z+
      SevenColumn.lowDigit (B+9*z) r := by
    rw [hlower,hshape] at he1
    exact he1
  have hbound := growing_output_bounds B z 0 b r hz hr hreverse hemitted
  omega

private theorem actual_three_five_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[3,5,0]) : False := by
  let v := columnSum d L
  have hv0 : v 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv1 : v 1=5 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hv2 : v 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hp4 : wordPrefix v 4=[3,5,0,v 3] := by
    rw [prefix_four,hv0,hv1,hv2]
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 4 [3,5,0,v 3] ha (by omega) ho hip
    obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=1 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 3 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
    have h1 : B=12 ∧ z1=1 ∧ SevenColumn.carry B 0=1 := by
      simpa using nongrowing_inverse_unique 5 B 0 1 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    have hsource : wordPrefix q 4=A::B::s2 := by rw [hs0,hs1]
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
    have hq1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
    have hlarge : wordPrefix q 4=[1,12,q 2,q 3] := by
      rw [prefix_four,hq0,hq1,h0.1,h1.1]
    exact ((capSixFourteenAccepted% actual_one_large_second_impossible)
      (t-1) K 12 (q 2) (q 3) e (by omega) (by decide) he hlarge)
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := growing_four_frame
      3 5 0 (v 3) (by decide) (by decide) q K ha (by omega) ho1 hip
    exact growing_positive_base_zero_false 3 2 (v 3)
      (by decide) (by decide) _ htail

theorem actual_six_ten_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[6,10,0]) : False := by
  let v := columnSum d L
  have hv0 : v 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv1 : v 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hv2 : v 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hp4 : wordPrefix v 4=[6,10,0,v 3] := by
    rw [prefix_four,hv0,hv1,hv2]
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 4 [6,10,0,v 3] ha (by omega) ho hip
    obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=3 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 6 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=5 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
      simpa using nongrowing_inverse_unique 10 B 0 0 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    rw [h1.2.2,h1.2.1] at tail1
    obtain ⟨C,z2,s3,hs2,_hC,_hz2,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
    have hzero := (capFifteenAncestor% zero_reverse_cell) 0 C z2 hy2 he2
    have hC0 : C=0 := by omega
    have hsource : wordPrefix q 4=A::B::C::s3 := by rw [hs0,hs1,hs2]
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
    have hq1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
    have hq2 : q 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) hsource
    have hsmall : wordPrefix q 3=[3,5,0] := by
      change [q 0,q 1,q 2]=[3,5,0]
      rw [hq0,hq1,hq2,h0.1,h1.1,hC0]
    exact actual_three_five_zero_impossible (t-1) K e (by omega) he hsmall
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := growing_four_frame
      6 10 0 (v 3) (by decide) (by decide) q K ha (by omega) ho1 hip
    exact growing_positive_base_zero_false 6 4 (v 3)
      (by decide) (by decide) _ htail

theorem actual_thirteen_zero_two_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[13,0,2]) : False := by
  let v := columnSum d L
  have hv0 : v 0=13 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv1 : v 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hv2 : v 2=2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hp4 : wordPrefix v 4=[13,0,2,v 3] := by
    rw [prefix_four,hv0,hv1,hv2]
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp4
  have hhead : nextColumns q K 0=13 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho : DecimalDigits.carry q K=0 :=
    forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 4 [13,0,2,v 3] ha (by omega) ho hip
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=6 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 13 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hBz : B=10 ∧ z1=0 := by
    have hr := hy1
    have heq := he1
    unfold SevenColumn.carry at hr
    unfold SevenColumn.lowDigit at heq
    constructor <;> omega
  have hBcarry : SevenColumn.carry B 0=1 := by
    rw [hBz.1]
    all_goals decide +kernel
  rw [hBcarry,hBz.2] at tail1
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,_tail2⟩ := nongrowing_uncons tail1
  have h2 : C=0 ∧ z2=1 ∧ SevenColumn.carry C 1=0 := by
    simpa using nongrowing_inverse_unique 2 C 1 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  have hsource : wordPrefix q 4=A::B::C::s3 := by rw [hs0,hs1,hs2]
  have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
  have hq1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
  have hq2 : q 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) hsource
  have hsmall : wordPrefix q 3=[6,10,0] := by
    change [q 0,q 1,q 2]=[6,10,0]
    rw [hq0,hq1,hq2,h0.1,hBz.1,h2.1]
  exact actual_six_ten_zero_impossible (t-1) K e (by omega) he hsmall

private theorem growing_four_four_first_sources
    (V : Nat) (s : List Nat)
    (h : OverflowTail [4,2,5,V] s 13 1 1) :
    ∃ a k r, a<2 ∧ k<2 ∧ a≤k ∧ s=(9*a)::(2+9*k)::r := by
  obtain ⟨A,a,_s1,hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,k,s2,hs1,hB,hk,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨_C,w,_s3,_hs2,_hC,hw,hy2,_he2,_tail2⟩ := overflow_uncons tail1
  have hthirteen : SevenColumn.lowDigit 13 a=3+a := by
    unfold SevenColumn.lowDigit
    omega
  have hres : 1=SevenColumn.lowDigit A 1+a := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A a k hA ha hk hy1 hres
  have hak : a≤k := by
    have hr := hy1
    rw [hAshape] at hr
    unfold SevenColumn.carry at hr
    omega
  have hreverse : SevenColumn.carry (0+9*a) k=a := by
    simpa only [Nat.zero_add,hAshape] using hy1
  have hemitted : 0+2=SevenColumn.lowDigit B a+
      SevenColumn.lowDigit (0+9*a) k := by
    have heq := he1
    rw [hAlower,hAshape] at heq
    simpa only [Nat.zero_add] using heq
  obtain ⟨hBshape,_hBlower⟩ := growing_source_balance
    0 2 a B k w (by decide) (by decide) ha hB hk hw
      hreverse hemitted hy2
  refine ⟨a,k,s2,ha,hk,hak,?_⟩
  rw [hs0,hs1,hAshape,hBshape]

def FourFourThirdElevenHistory
    (t L V : Nat) (d : Nat → Nat) : Prop :=
  FourFourLargeGrowingHistory t L V d ∧
  0<t ∧ ∃ e K a, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
    (columnSum e K) 0=13 ∧
    OverflowTail [4,2,5,V] (segment (columnSum e K) 1 4) 13 1 1 ∧
    a<2 ∧ wordPrefix (columnSum e K) 3=[13,9*a,11]

private theorem refine_four_four_third_eleven
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : 10≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,4,2,5,V])
    (old : FourFourLargeGrowingHistory t L V d) :
    FourFourThirdElevenHistory t L V d := by
  have hcopy : FourFourLargeGrowingHistory t L V d := old
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=V := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hL5] at href
      change v 0=v 4 at href
      omega
  obtain ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hhead,htail⟩ := hcopy
  let q := columnSum e K
  change q 0=13 at hhead
  obtain ⟨a,k,_r,ha,hk,hak,hsource⟩ :=
    growing_four_four_first_sources V _ htail
  have hq1 : q 1=9*a := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
  have hq2 : q 2=2+9*k := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
  have hp3 : wordPrefix q 3=[13,9*a,2+9*k] := by
    change [q 0,q 1,q 2]=[13,9*a,2+9*k]
    rw [hhead,hq1,hq2]
  have hk1 : k=1 := by
    by_cases hk0 : k=0
    · have ha0 : a=0 := by omega
      have hbad : wordPrefix q 3=[13,0,2] := by
        simpa only [ha0,hk0,Nat.mul_zero,Nat.add_zero] using hp3
      exact False.elim
        (actual_thirteen_zero_two_impossible (t-1) K e (by omega) he hbad)
    · omega
  have hfinal : wordPrefix q 3=[13,9*a,11] := by
    simpa only [hk1,Nat.mul_one,Nat.reduceAdd] using hp3
  exact ⟨old,ht,e,K,a,he,hage,hw,hcols,hKL,hmode,hhead,htail,ha,hfinal⟩

theorem actual_four_four_two_five_third_eleven
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : 10≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,4,2,5,V]) :
    FourFourThirdElevenHistory t L V d := by
  have old : FourFourLargeGrowingHistory t L V d :=
    actual_four_four_two_five_large_fifth_growing_only t L V d hL hV hd hp
  exact refine_four_four_third_eleven t L V d hL hV hd hp old

def EightEightThirdElevenHistory
    (t L U : Nat) (d : Nat → Nat) : Prop :=
  EightEightSmallIncomingHistory t L U d ∧
  0<t ∧ ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      (columnSum e K) 0=17 ∧
      OverflowTail [8,4,11,U] (segment (columnSum e K) 1 4) 17 1 1) ∨
     (K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      ∃ V, 10≤V ∧ wordPrefix (columnSum e K) 5=[4,4,2,5,V] ∧
        FourFourThirdElevenHistory (t-1) K V e))

private theorem refine_eight_eight_third_eleven
    (t L U : Nat) (d : Nat → Nat)
    (old : EightEightSmallIncomingHistory t L U d) :
    EightEightThirdElevenHistory t L U d := by
  have hcopy : EightEightSmallIncomingHistory t L U d := old
  obtain ⟨_hd,hL,_hU,_hp,ht,e,K,he,hage,hw,hcols,hmodes⟩ := hcopy
  refine ⟨old,ht,e,K,he,hage,hw,hcols,?_⟩
  rcases hmodes with hgrowing | ⟨hKL,hmode,V,hV,hp,hold⟩
  · exact Or.inl hgrowing
  · have hnew := refine_four_four_third_eleven
      (t-1) K V e (by omega) hV he hp hold
    exact Or.inr ⟨hKL,hmode,V,hV,hp,hnew⟩

theorem actual_eight_eight_four_eleven_small_third_eleven
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : U≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,8,4,11,U]) :
    EightEightThirdElevenHistory t L U d := by
  have old := actual_eight_eight_four_eleven_small_incoming t L U d hL hU hd hp
  exact refine_eight_eight_third_eleven t L U d old

def FifteenEightThirdElevenHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FifteenEightIncomingHistory t L d ∧
  Canonical (orbit 196 t) d L ∧ 9≤L ∧
  wordPrefix (columnSum d L) 5=[15,8,14,4,9] ∧ 0<t ∧
  ∃ e K f J g M V c U,
    Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ 0<t-1 ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
    (V=4 ∨ V=9) ∧ wordPrefix (columnSum e K) 5=[7,14,6,12,V] ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ (t-1)-1<t-1 ∧ 0<(t-1)-1 ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    J+1=K ∧ DecimalDigits.carry (columnSum f J) J=1 ∧ c<2 ∧
    wordPrefix (columnSum f J) 5=[16,16,9,2,V-2+9*c] ∧
    Canonical (orbit 196 (((t-1)-1)-1)) g M ∧ ((t-1)-1)-1<(t-1)-1 ∧
    nextWidth (columnSum g M) M=J ∧
    (∀ i, i<J → nextColumns (columnSum g M) M i=columnSum f J i) ∧
    M=J ∧ DecimalDigits.carry (columnSum g M) M=0 ∧
    (U=0 ∨ U=3 ∨ U=5 ∨ U=7) ∧
    wordPrefix (columnSum g M) 5=[8,8,4,11,U] ∧
    EightEightThirdElevenHistory (((t-1)-1)-1) M U g

private theorem refine_fifteen_eight_third_eleven
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenEightIncomingHistory t L d) :
    FifteenEightThirdElevenHistory t L d := by
  have hcopy : FifteenEightIncomingHistory t L d := old
  obtain ⟨hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,hage1,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,hage2,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,hage3,hw3,hcols3,hMJ,hmode3,hU,hpg,hnext⟩ := hcopy
  have hnew := refine_eight_eight_third_eleven (((t-1)-1)-1) M U g hnext
  exact ⟨old,hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,hage1,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,hage2,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,hage3,hw3,hcols3,hMJ,hmode3,hU,hpg,hnew⟩

theorem actual_six_fourteen_thirteen_fifth_third_eleven
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 ∧
      FifteenEightThirdElevenHistory (t-1) K e := by
  obtain ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hold⟩ :=
    actual_six_fourteen_thirteen_fifth_ancestor_modes t L d hL hd hp
  have hnew := refine_fifteen_eight_third_eleven (t-1) K e hold
  exact ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hnew⟩

end CapActualFourFourTwoFiveThirdEleven

#print axioms CapActualFourFourTwoFiveThirdEleven.actual_six_ten_zero_impossible
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_thirteen_zero_two_impossible
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_four_four_two_five_third_eleven
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_eight_eight_four_eleven_small_third_eleven
#print axioms CapActualFourFourTwoFiveThirdEleven.actual_six_fourteen_thirteen_fifth_third_eleven
