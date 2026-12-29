import Lean
import P196.Actual196NongrowthAdjacency.FourteenElevenSevenSixExclusion

/-! SOURCE_ONLY_UNCOMPILED. The distinct fourth-six/15 family is linked
to the accepted CP152 ThreeTenPlusGrowingHistory. All actual predecessors,
clocks, complete joins and physical carries are retained. The exceptional
a=1,b=1,c=0 row is explicit; no closed descent is asserted. -/

namespace P196.Actual196NongrowthAdjacency.FourteenTwoSevenSixIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterAncestry
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem bit_cases (a : Nat) (ha : a < 2) : a = 0 ∨ a = 1 := by omega

private theorem two_of_predecessor_positive (k : Nat) (hk : 0 < k-1) :
    2 ≤ k := by omega

private theorem fourteen_six_inverse
    (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (s : List Nat)
    (h : SevenColumn.NoOverflow [14,2+9*a,7+9*b,6+9*c] s 0 0) :
    s = [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c] := by
  have computed :
      SevenColumn.noOverflowPred [14,2+9*a,7+9*b,6+9*c] 0 0 =
        [[7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c]] := by
    rcases bit_cases a ha with rfl | rfl <;>
      rcases bit_cases b hb with rfl | rfl <;>
      rcases bit_cases c hc with rfl | rfl <;> decide
  have hm := h.mem_noOverflowPred
  rw [computed] at hm
  exact List.mem_singleton.mp hm

private theorem seven_six_inverse
    (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (s : List Nat)
    (h : SevenColumn.NoOverflow
      [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c] s 0 0) :
    s = [3,10+2*a,11+5*a+2*b,6+5*b+2*c-a*(1-c)] := by
  have computed :
      SevenColumn.noOverflowPred
        [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c] 0 0 =
        [[3,10+2*a,11+5*a+2*b,6+5*b+2*c-a*(1-c)]] := by
    rcases bit_cases a ha with rfl | rfl <;>
      rcases bit_cases b hb with rfl | rfl <;>
      rcases bit_cases c hc with rfl | rfl <;> decide
  have hm := h.mem_noOverflowPred
  rw [computed] at hm
  exact List.mem_singleton.mp hm

private theorem fourteen_low_arithmetic
    (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (1+4*a+0)/10 = 0 ∧ (3+5*b+10*a+0)/10 = a ∧
      (13-10*b-a+(4+a)*c+a)/10 = 1-b ∧
      (13-10*b-a+(4+a)*c+(a+c)%2)/10 = 1-b := by
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> decide

private theorem seven_low_arithmetic
    (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (10+2*a+0)/10 = 1 ∧ (11+5*a+2*b+1)/10 = 1 ∧
      (6+5*b+2*c-a*(1-c)+1)/10 = b ∧
      (6+5*b+2*c-a*(1-c)+a*(1-c))/10 = b := by
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> decide

private theorem fourteen_high_arithmetic
    (a b c h1 h2 h3 h4 : Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hb1 : h1 ≤ 1) (hb2 : h2 ≤ 1) (hb3 : h3 ≤ 1) (hb4 : h4 ≤ 1)
    (e0 : 14 = (7+0)%10+(7+h1)%10)
    (e1 : 2+9*a = (1+4*a+0)%10+(1+4*a+h2)%10)
    (e2 : 7+9*b = (3+5*b+10*a+0)%10+(3+5*b+10*a+h3)%10)
    (e3 : 6+9*c = (13-10*b-a+(4+a)*c+a)%10+
      (13-10*b-a+(4+a)*c+h4)%10) :
    h1=0 ∧ h2=a ∧ h3=1-b ∧ h4=(a+c)%2 := by
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,
      Nat.reduceMod] at * <;> omega

private theorem seven_high_arithmetic
    (a b c h1 h2 h3 h4 : Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hb1 : h1 ≤ 1) (hb2 : h2 ≤ 1) (hb3 : h3 ≤ 1) (hb4 : h4 ≤ 1)
    (e0 : 7 = (3+0)%10+(3+h1)%10)
    (e1 : 1+4*a = (10+2*a+0)%10+(10+2*a+h2)%10)
    (e2 : 3+5*b+10*a = (11+5*a+2*b+1)%10+(11+5*a+2*b+h3)%10)
    (e3 : 13-10*b-a+(4+a)*c =
      (6+5*b+2*c-a*(1-c)+1)%10+(6+5*b+2*c-a*(1-c)+h4)%10) :
    h1=1 ∧ h2=1 ∧ h3=b ∧ h4=a*(1-c) := by
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv,
      Nat.reduceMod] at * <;> omega

private theorem fourteen_six_ports
    (q : Nat → Nat) (K a b c : Nat)
    (hadm : Admissible K q) (hK : 4 ≤ K)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [14,2+9*a,7+9*b,6+9*c])
    (hsource : wordPrefix q 4 = [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c]) :
    [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4] =
      [0,0,0,a,1-b] ∧
    [carry q K,carry q (K-1),carry q (K-2),carry q (K-3),carry q (K-4)] =
      [0,0,a,1-b,(a+c)%2] ∧
    (q 3+carry q (K-4))/10 = 1-b := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  change q 0 = 7 at h0
  have e0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  change nextColumns q K 0 = 14 at e0
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change q 1 = 1+4*a at h1
  have e1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change nextColumns q K 1 = 2+9*a at e1
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsource
  change q 2 = 3+5*b+10*a at h2
  have e2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change nextColumns q K 2 = 7+9*b at e2
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change q 3 = 13-10*b-a+(4+a)*c at h3
  have e3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 3 = 6+9*c at e3
  obtain ⟨al2,al3,al4,aterm⟩ := fourteen_low_arithmetic a b c ha hb hc
  have cl1 : carry q 1 = 0 := by
    change (q 0+0)/10 = _
    rw [h0]
  have cl2 : carry q 2 = 0 := by
    change (q 1+carry q 1)/10 = _
    rw [h1,cl1]
    exact al2
  have cl3 : carry q 3 = a := by
    change (q 2+carry q 2)/10 = _
    rw [h2,cl2]
    exact al3
  have cl4 : carry q 4 = 1-b := by
    change (q 3+carry q 3)/10 = _
    rw [h3,cl3]
    exact al4
  have hb1 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
  have ix2 : K-1-1 = K-2 := by omega
  have ix3 : K-1-2 = K-3 := by omega
  have ix4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) hadm.2.2.2.1 ho
  change nextColumns q K 0 = (q 0+0)%10+(q 0+carry q (K-1))%10 at em0
  rw [e0,h0] at em0
  have em1 := folded_emission_no_overflow q K 1 (by omega) hadm.2.2.2.1 ho
  rw [ix2,e1,h1,cl1] at em1
  have em2 := folded_emission_no_overflow q K 2 (by omega) hadm.2.2.2.1 ho
  rw [ix3,e2,h2,cl2] at em2
  have em3 := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [ix4,e3,h3,cl3] at em3
  obtain ⟨ch1,ch2,ch3,ch4⟩ := fourteen_high_arithmetic
    a b c (carry q (K-1)) (carry q (K-2)) (carry q (K-3)) (carry q (K-4))
    ha hb hc hb1 hb2 hb3 hb4 em0 em1 em2 em3
  refine ⟨?_,?_,?_⟩
  · change [0,carry q 1,carry q 2,carry q 3,carry q 4] = _
    rw [cl1,cl2,cl3,cl4]
  · rw [ho,ch1,ch2,ch3,ch4]
  · rw [h3,ch4]
    exact aterm

private theorem seven_six_ports
    (q : Nat → Nat) (K a b c : Nat)
    (hadm : Admissible K q) (hK : 4 ≤ K)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c])
    (hsource : wordPrefix q 4 = [3,10+2*a,11+5*a+2*b,6+5*b+2*c-a*(1-c)]) :
    [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4] =
      [0,0,1,1,b] ∧
    [carry q K,carry q (K-1),carry q (K-2),carry q (K-3),carry q (K-4)] =
      [0,1,1,b,a*(1-c)] ∧
    (q 3+carry q (K-4))/10 = b := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  change q 0 = 3 at h0
  have e0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  change nextColumns q K 0 = 7 at e0
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change q 1 = 10+2*a at h1
  have e1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change nextColumns q K 1 = 1+4*a at e1
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsource
  change q 2 = 11+5*a+2*b at h2
  have e2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change nextColumns q K 2 = 3+5*b+10*a at e2
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change q 3 = 6+5*b+2*c-a*(1-c) at h3
  have e3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 3 = 13-10*b-a+(4+a)*c at e3
  obtain ⟨al2,al3,al4,aterm⟩ := seven_low_arithmetic a b c ha hb hc
  have cl1 : carry q 1 = 0 := by
    change (q 0+0)/10 = _
    rw [h0]
  have cl2 : carry q 2 = 1 := by
    change (q 1+carry q 1)/10 = _
    rw [h1,cl1]
    exact al2
  have cl3 : carry q 3 = 1 := by
    change (q 2+carry q 2)/10 = _
    rw [h2,cl2]
    exact al3
  have cl4 : carry q 4 = b := by
    change (q 3+carry q 3)/10 = _
    rw [h3,cl3]
    exact al4
  have hb1 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
  have ix2 : K-1-1 = K-2 := by omega
  have ix3 : K-1-2 = K-3 := by omega
  have ix4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) hadm.2.2.2.1 ho
  change nextColumns q K 0 = (q 0+0)%10+(q 0+carry q (K-1))%10 at em0
  rw [e0,h0] at em0
  have em1 := folded_emission_no_overflow q K 1 (by omega) hadm.2.2.2.1 ho
  rw [ix2,e1,h1,cl1] at em1
  have em2 := folded_emission_no_overflow q K 2 (by omega) hadm.2.2.2.1 ho
  rw [ix3,e2,h2,cl2] at em2
  have em3 := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [ix4,e3,h3,cl3] at em3
  obtain ⟨ch1,ch2,ch3,ch4⟩ := seven_high_arithmetic
    a b c (carry q (K-1)) (carry q (K-2)) (carry q (K-3)) (carry q (K-4))
    ha hb hc hb1 hb2 hb3 hb4 em0 em1 em2 em3
  refine ⟨?_,?_,?_⟩
  · change [0,carry q 1,carry q 2,carry q 3,carry q 4] = _
    rw [cl1,cl2,cl3,cl4]
  · rw [ho,ch1,ch2,ch3,ch4]
  · rw [h3,ch4]
    exact aterm

private theorem fourteen_six_previous
    (k W a b c : Nat) (d : Nat → Nat) (hW : 6 ≤ W)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [14,2+9*a,7+9*b,6+9*c]) :
    0 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      6 ≤ L ∧ L = W ∧ nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      carry (columnSum p L) L = 0 ∧
      wordPrefix (columnSum p L) 4 = [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c] ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3,
       carry (columnSum p L) 4] = [0,0,0,a,1-b] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
       carry (columnSum p L) (L-4)] = [0,0,a,1-b,(a+c)%2] ∧
      (columnSum p L 3+carry (columnSum p L) (L-4))/10 = 1-b := by
  have hk := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨p,L,hp,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns k W d hk hcanon
  let q := columnSum p L
  have hadm : Admissible L q := canonical_admissible _ _ _ hp
  change nextWidth q L = W at hwidth
  have hmax : nextWidth q L ≤ L+1 := by
    unfold nextWidth
    split <;> omega
  have hL : 5 ≤ L := by omega
  have hip := (Actual196FourteenSourceEighteenZeroReturn.image_four q L W d (by omega) hcols).trans hprefix
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q L 0 = 14 at h0
  have hng := Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing q L hadm (by omega)
  have hLW : L = W := by simpa [nextWidth,hng] using hwidth
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q L 4 _ hadm (by omega) hng hip
  have hsource := fourteen_six_inverse a b c ha hb hc _ hno
  obtain ⟨hlow,hhigh,hterminal⟩ :=
    fourteen_six_ports q L a b c hadm (by omega) ha hb hc hng hip hsource
  exact ⟨hk,p,L,hp,hadm,by omega,hLW,hwidth,hcols,hng,hsource,
    hlow,hhigh,hterminal⟩

private theorem seven_six_previous
    (k W a b c : Nat) (d : Nat → Nat) (hW : 6 ≤ W)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c]) :
    0 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      6 ≤ L ∧ L = W ∧ nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      carry (columnSum p L) L = 0 ∧
      wordPrefix (columnSum p L) 4 = [3,10+2*a,11+5*a+2*b,6+5*b+2*c-a*(1-c)] ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3,
       carry (columnSum p L) 4] = [0,0,1,1,b] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
       carry (columnSum p L) (L-4)] = [0,1,1,b,a*(1-c)] ∧
      (columnSum p L 3+carry (columnSum p L) (L-4))/10 = b := by
  have hk := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨p,L,hp,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns k W d hk hcanon
  let q := columnSum p L
  have hadm : Admissible L q := canonical_admissible _ _ _ hp
  change nextWidth q L = W at hwidth
  have hmax : nextWidth q L ≤ L+1 := by
    unfold nextWidth
    split <;> omega
  have hL : 5 ≤ L := by omega
  have hip := (Actual196FourteenSourceEighteenZeroReturn.image_four q L W d (by omega) hcols).trans hprefix
  have hdead : ∀ s, SevenColumn.OverflowTail
      [1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c] s 16 1 1 → False := by
    intro s h
    obtain ⟨x,z,_tail,_hs,_hx,hz,hy,hemit,_hrest⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
    have bound := growing_output_bounds 7 1 (1+4*a) x z (by decide) hz hy hemit
    omega
  have hng := Actual196FourteenSourceEighteenZeroReturn.short_forward_nongrowing 7
    [1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c]
    (by decide) (by decide) hdead q L hadm (by change 4 ≤ L; omega) hip
  have hLW : L = W := by simpa [nextWidth,hng] using hwidth
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q L 4 _ hadm (by omega) hng hip
  have hsource := seven_six_inverse a b c ha hb hc _ hno
  obtain ⟨hlow,hhigh,hterminal⟩ :=
    seven_six_ports q L a b c hadm (by omega) ha hb hc hng hip hsource
  exact ⟨hk,p,L,hp,hadm,by omega,hLW,hwidth,hcols,hng,hsource,
    hlow,hhigh,hterminal⟩

theorem actual196_fourteen_two_seven_six_two_step_history
    (k W a b c : Nat) (d : Nat → Nat) (hW : 6 ≤ W)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [14,2+9*a,7+9*b,6+9*c]) :
    0 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      6 ≤ L ∧ L = W ∧ nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      carry (columnSum p L) L = 0 ∧
      wordPrefix (columnSum p L) 4 = [7,1+4*a,3+5*b+10*a,13-10*b-a+(4+a)*c] ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3,
       carry (columnSum p L) 4] = [0,0,0,a,1-b] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
       carry (columnSum p L) (L-4)] = [0,0,a,1-b,(a+c)%2] ∧
      (columnSum p L 3+carry (columnSum p L) (L-4))/10 = 1-b ∧
    0 < k-1 ∧ ∃ q : Nat → Nat, ∃ K : Nat,
      Canonical (orbit 196 ((k-1)-1)) q K ∧ Admissible K (columnSum q K) ∧
      6 ≤ K ∧ K = L ∧ nextWidth (columnSum q K) K = L ∧
      (∀ i : Nat, i < L → nextColumns (columnSum q K) K i = columnSum p L i) ∧
      carry (columnSum q K) K = 0 ∧
      wordPrefix (columnSum q K) 4 =
        [3,10+2*a,11+5*a+2*b,6+5*b+2*c-a*(1-c)] ∧
      [carry (columnSum q K) 0,carry (columnSum q K) 1,
       carry (columnSum q K) 2,carry (columnSum q K) 3,
       carry (columnSum q K) 4] = [0,0,1,1,b] ∧
      [carry (columnSum q K) K,carry (columnSum q K) (K-1),
       carry (columnSum q K) (K-2),carry (columnSum q K) (K-3),
       carry (columnSum q K) (K-4)] = [0,1,1,b,a*(1-c)] ∧
      (columnSum q K 3+carry (columnSum q K) (K-4))/10 = b ∧
      2 ≤ k ∧ K = W ∧ Canonical (orbit 196 (k-2)) q K ∧
      ((a = 0 ∨ c = 1) →
        ThreeTenPlusGrowingHistory (k-2) K a b c q) ∧
      (a = 1 → c = 0 →
        b = 1 ∧ wordPrefix (columnSum q K) 4 = [3,12,18,10]) := by
  obtain ⟨hk,p,L,hp,hpa,hL,hLW,hpwidth,hpcols,hpzero,hps,hlp,hhp,htp⟩ :=
    fourteen_six_previous k W a b c d hW ha hb hc hcanon hprefix
  obtain ⟨hk1,q,K,hq,hqa,hK,hKL,hqwidth,hqcols,hqzero,hqs,hlq,hhq,htq⟩ :=
    seven_six_previous (k-1) L a b c p hL ha hb hc hp hps
  have hqnorm : Canonical (orbit 196 (k-2)) q K := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hq
  have inherited : (a = 0 ∨ c = 1) →
      ThreeTenPlusGrowingHistory (k-2) K a b c q := by
    intro selector
    have removed : a*(1-c) = 0 := by
      rcases selector with azero | cone
      · simp only [azero,Nat.zero_mul]
      · simp only [cone,Nat.sub_self,Nat.mul_zero]
    have oldPrefix : wordPrefix (columnSum q K) 4 =
        [3,10+2*a,11+5*a+2*b,6+5*b+2*c] := by
      simpa only [removed,Nat.sub_zero] using hqs
    exact actual_three_ten_plus_growing_history
      (k-2) K a b c q hK ha hb hc hqnorm oldPrefix
  have exceptional : a = 1 → c = 0 →
      b = 1 ∧ wordPrefix (columnSum q K) 4 = [3,12,18,10] := by
    intro aone czero
    have restriction :=
      P196.Actual196NongrowthAdjacency.FourteenElevenSevenSixExclusion.actual196_fourteen_two_seven_six_bit_restriction
        k W a b c d (Nat.le_trans (by decide : 4 ≤ 6) hW) ha hb hc hcanon hprefix
    have bone : b = 1 := (bit_cases b hb).resolve_left (fun bzero =>
      Nat.zero_ne_one (czero.symm.trans (restriction aone bzero)))
    refine ⟨bone,?_⟩
    simpa only [aone,bone,czero,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] using hqs
  exact ⟨hk,p,L,hp,hpa,hL,hLW,hpwidth,hpcols,hpzero,hps,hlp,hhp,htp,
    hk1,q,K,hq,hqa,hK,hKL,hqwidth,hqcols,hqzero,hqs,hlq,hhq,htq,
    two_of_predecessor_positive k hk1,hKL.trans hLW,hqnorm,inherited,exceptional⟩

end P196.Actual196NongrowthAdjacency.FourteenTwoSevenSixIncoming

#print axioms P196.Actual196NongrowthAdjacency.FourteenTwoSevenSixIncoming.actual196_fourteen_two_seven_six_two_step_history
