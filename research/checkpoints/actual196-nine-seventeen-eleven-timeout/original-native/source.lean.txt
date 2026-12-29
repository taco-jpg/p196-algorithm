import P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion

/-! SOURCE_ONLY_UNCOMPILED. Exact fourth-coordinate selection for the91711
branch, using original actual-orbit inverse semantics and accepted imports only. -/
namespace P196.Actual196NongrowthAdjacency.NineSeventeenElevenIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem previous_four_candidates
    (k W u v w z : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[u,v,w,z]) :
    ∃ e K, Canonical (orbit 196 (k-1)) e K ∧ W≤K+1 ∧
      wordPrefix (columnSum e K) 4 ∈ prefixPredecessors [u,v,w,z] := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,next,join⟩ := ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  change nextWidth q K=W at next
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image := (image_four q K W d (by omega) join).trans hprefix
  have mem := actual_mem_prefixPredecessors q K 4 ad (by decide) (by omega)
  rw [image] at mem
  exact ⟨e,K,can,by omega,mem⟩

private theorem one_four_thirteen_high_impossible
    (k W j : Nat) (d : Nat → Nat) (hW : 4≤W) (hj : j<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,4,13,15+j]) : False := by
  have five : 5≤W := by
    by_cases large : 5≤W
    · exact large
    · have four : W=4 := by omega
      have ad := canonical_admissible _ _ _ hcanon
      have head := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
      have last := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
      change columnSum d W 0=1 at head
      change columnSum d W 3=15+j at last
      have mirror := ad.2.2.2.1 0 (by omega)
      rw [show W-1-0=3 by omega,head,last] at mirror
      omega
  obtain ⟨_e,_K,_can,_room,mem⟩ := previous_four_candidates
    k W 1 4 13 (15+j) d five hcanon hprefix
  have computed : prefixPredecessors [1,4,13,15+j]=[] := by
    have casesJ : j=0 ∨ j=1 := by omega
    rcases casesJ with zero | one <;> subst j <;> decide
  rw [computed] at mem
  cases mem

private theorem two_nine_seven_high_impossible
    (k W j : Nat) (d : Nat → Nat) (hW : 5≤W) (hj : j<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[2,9,7,11+2*j]) : False := by
  obtain ⟨e,K,can,room,mem⟩ := previous_four_candidates
    k W 2 9 7 (11+2*j) d hW hcanon hprefix
  have computed : prefixPredecessors [2,9,7,11+2*j]=[[1,4,13,15+j]] := by
    have casesJ : j=0 ∨ j=1 := by omega
    rcases casesJ with zero | one <;> subst j <;> decide
  have word : wordPrefix (columnSum e K) 4=[1,4,13,15+j] := by
    simpa only [computed,List.mem_singleton] using mem
  exact one_four_thirteen_high_impossible (k-1) K j e (by omega) hj can word

private theorem four_eighteen_fifteen_selected_impossible
    (k W j : Nat) (d : Nat → Nat) (hW : 6≤W) (hj : j<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[4,18,15,2+5*j]) : False := by
  obtain ⟨e,K,can,room,mem⟩ := previous_four_candidates
    k W 4 18 15 (2+5*j) d (by omega) hcanon hprefix
  have computed : prefixPredecessors [4,18,15,2+5*j]=[[2,9,7,11+2*j]] := by
    have casesJ : j=0 ∨ j=1 := by omega
    rcases casesJ with zero | one <;> subst j <;> decide
  have word : wordPrefix (columnSum e K) 4=[2,9,7,11+2*j] := by
    simpa only [computed,List.mem_singleton] using mem
  exact two_nine_seven_high_impossible (k-1) K j e (by omega) hj can word

theorem actual196_nine_seventeen_eleven_fifteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[9,17,11,15]) : False := by
  obtain ⟨e,K,can,room,mem⟩ := previous_four_candidates
    k W 9 17 11 15 d (by omega) hcanon hprefix
  have computed : prefixPredecessors [9,17,11,15]=[[4,18,15,7]] := by decide
  have word : wordPrefix (columnSum e K) 4=[4,18,15,7] := by
    simpa only [computed,List.mem_singleton] using mem
  exact four_eighteen_fifteen_selected_impossible (k-1) K 1 e
    (by omega) (by decide) can word

theorem actual196_nine_seventeen_eleven_six_growing_history
    (k W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[9,17,11,6]) :
    ∃ (e : Nat → Nat) (K p b c : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 6≤K ∧ p<2 ∧ b<2 ∧ c<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[18,8+9*p,3+9*b,3+9*c] ∧
      DecimalDigits.carry (columnSum e K) 1=1 ∧
      DecimalDigits.carry (columnSum e K) 2=p ∧
      DecimalDigits.carry (columnSum e K) 3=b ∧
      DecimalDigits.carry (columnSum e K) 4=c ∧
      DecimalDigits.carry (columnSum e K) (K-1)=p ∧
      DecimalDigits.carry (columnSum e K) (K-2)=b ∧
      DecimalDigits.carry (columnSum e K) (K-3)=c ∧
      OverflowTail [17,11,6] (segment (columnSum e K) 1 3) 18 1 1 ∧
      (K=6 → b=c) ∧ (K=7 → c=1) := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,next,join⟩ := ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  change nextWidth q K=W at next
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 6≤K := by omega
  have image := (image_four q K W d (by omega) join).trans hprefix
  have one : DecimalDigits.carry q K=1 := by
    by_cases zero : DecimalDigits.carry q K=0
    · have rel := nongrowing_prefix q K 4 [9,17,11,6] ad (by omega) zero image
      have computed : noOverflowPred [9,17,11,6] 0 0=[[4,18,15,2]] := by decide
      have mem := rel.mem_noOverflowPred
      have word : wordPrefix q 4=[4,18,15,2] := by
        simpa only [computed,List.mem_singleton] using mem
      exact False.elim (four_eighteen_fifteen_selected_impossible
        (k-1) K 0 e room (by decide) can word)
    · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
  have width : K+1=W := by simpa [nextWidth,one] using next
  obtain ⟨headRaw,tailRaw⟩ := growing_four_frame 9 17 11 6
    (by decide) (by decide) q K ad (by omega) one image
  have head : q 0=18 := by simpa only [Nat.reduceAdd] using headRaw
  have tail : OverflowTail [17,11,6] (segment q 1 3) 18 1 1 := by
    simpa only [Nat.reduceAdd] using tailRaw
  have out1 := congrArg (fun xs : List Nat => xs.getD 1 0) image
  have out2 := congrArg (fun xs : List Nat => xs.getD 2 0) image
  have out3 := congrArg (fun xs : List Nat => xs.getD 3 0) image
  change nextColumns q K 1=17 at out1
  change nextColumns q K 2=11 at out2
  change nextColumns q K 3=6 at out3
  let p := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  have bit (i : Nat) : DecimalDigits.carry q (K-i)<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-i) (by omega)
    omega
  have hp : p<2 := bit 1
  have hb : b<2 := bit 2
  have hc : c<2 := bit 3
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head]
  have balance1 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 1 9 8 1 ad (by decide) (by omega) one (by decide) (by decide) (by decide)
    (by simpa only [Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using head) low1
    (by simpa only [Nat.sub_add_cancel (by omega : 1≤K)] using one) out1
  change q 1=8+9*p ∧ DecimalDigits.carry q 2=p at balance1
  have upper2 : DecimalDigits.carry q (K-2+1)=p := by
    dsimp [p]
    congr 1 <;> omega
  have balance2 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 8 3 p ad (by decide) (by omega) one (by decide) (by decide) hp
    (by simpa only [Nat.reduceSub] using balance1.1) balance1.2 upper2 out2
  change q 2=3+9*b ∧ DecimalDigits.carry q 3=b at balance2
  have upper3 : DecimalDigits.carry q (K-3+1)=b := by
    dsimp [b]
    congr 1 <;> omega
  have balance3 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 3 3 3 b ad (by decide) (by omega) one (by decide) (by decide) hb
    (by simpa only [Nat.reduceSub] using balance2.1) balance2.2 upper3 out3
  change q 3=3+9*c ∧ DecimalDigits.carry q 4=c at balance3
  have word : wordPrefix q 4=[18,8+9*p,3+9*b,3+9*c] := by
    rw [prefix_four,head,balance1.1,balance2.1,balance3.1]
  have middle : K=6 → b=c := by
    intro six
    have mirror := ad.2.2.2.1 2 (by omega)
    rw [show K-1-2=3 by omega,balance2.1,balance3.1] at mirror
    omega
  have center : K=7 → c=1 := by
    intro seven
    have even := ad.2.2.2.2 3 (by omega) (by omega)
    rw [balance3.1] at even
    omega
  exact ⟨e,K,p,b,c,can,ad,width,room,hp,hb,hc,next,join,one,word,low1,
    balance1.2,balance2.2,balance3.2,rfl,rfl,rfl,tail,middle,center⟩

end P196.Actual196NongrowthAdjacency.NineSeventeenElevenIncoming

#print axioms P196.Actual196NongrowthAdjacency.NineSeventeenElevenIncoming.actual196_nine_seventeen_eleven_fifteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.NineSeventeenElevenIncoming.actual196_nine_seventeen_eleven_six_growing_history
