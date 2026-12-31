import Lean
import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage
import P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen

/-! SOURCE_ONLY_UNCOMPILED.
Only the saved original-five rows are used. The outer-one, fourteen-four,
and seven-six obstructions are existing accepted imports, not new proofs.
All four surviving predecessors and the SAME actual column map are retained. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroAOne
open P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage
open P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem image_five (K W : Nat) (e d : Nat → Nat)
    (hW : 5≤W)
    (image : ∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) :
    wordPrefix (nextColumns (columnSum e K) K) 5=wordPrefix (columnSum d W) 5 := by
  change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
    nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
    nextColumns (columnSum e K) K 4]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,columnSum d W 3,columnSum d W 4]
  rw [image 0 (by omega),image 1 (by omega),image 2 (by omega),
    image 3 (by omega),image 4 (by omega)]

/- Wrapper of original actual predecessor and original finite-prefix
completeness, with no new inverse or finite-realization claim. -/
private theorem previous_five
    (t W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (can : Canonical (orbit 196 t) d W) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
      W≤K+1 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      wordPrefix (columnSum e K) 5∈
        prefixPredecessors (wordPrefix (columnSum d W) 5) := by
  have ht := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,he,hw,hm⟩ := Direct196Overflow.ZeroGapASecondActual.previous_columns t W d ht can
  have ad := canonical_admissible _ _ _ he
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 5≤K := by omega
  have image := image_five K W e d (by omega) hm
  have member := actual_mem_prefixPredecessors (columnSum e K) K 5 ad (by decide) room
  rw [image] at member
  exact ⟨e,K,he,ad,by omega,hw,hm,member⟩

private theorem pred_5_9_9_9_4 :
    prefixPredecessors [5,9,9,9,4] = [[2,9,9,9,12],[2,9,9,14,11],[2,9,14,14,1],[2,14,14,4,2],[2,14,14,9,1],[14,4,5,4,0],[14,4,5,13,0],[14,4,5,13,9],[14,4,14,4,0],[14,4,14,13,0],[14,4,14,13,9],[14,13,5,4,0],[14,13,5,13,0],[14,13,5,13,9],[14,13,14,4,0],[14,13,14,13,0],[14,13,14,13,9]] := by decide

private theorem pred_2_9_9_14_11 :
    prefixPredecessors [2,9,9,14,11] = [[1,4,9,17,5],[1,4,14,16,15]] := by decide

private theorem pred_2_9_14_14_1 :
    prefixPredecessors [2,9,14,14,1] = [[1,4,17,6,10]] := by decide

private theorem pred_14_13_5_13_0 :
    prefixPredecessors [14,13,5,13,0] = [] := by decide

private theorem pred_14_13_5_13_9 :
    prefixPredecessors [14,13,5,13,9] = [[7,6,12,16,4],[7,6,12,16,9]] := by decide

private theorem pred_14_13_14_4_0 :
    prefixPredecessors [14,13,14,4,0] = [[7,6,17,1,10]] := by decide

private theorem pred_14_13_14_13_0 :
    prefixPredecessors [14,13,14,13,0] = [[7,6,17,6,0]] := by decide

private theorem pred_14_13_14_13_9 :
    prefixPredecessors [14,13,14,13,9] = [[7,6,17,6,4]] := by decide

private theorem pred_1_4_9_17_5 :
    prefixPredecessors [1,4,9,17,5] = [] := by decide

private theorem empty_five_impossible
    (t W : Nat) (d : Nat → Nat) (p : List Nat)
    (hW : 6≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=p)
    (empty : prefixPredecessors p=[]) : False := by
  obtain ⟨e,K,_he,_ad,_room,_hw,_hm,member⟩ := previous_five t W d hW can
  rw [word,empty] at member
  exact List.not_mem_nil member

private theorem outer_one_four_high_impossible
    (t W v x y : Nat) (d : Nat → Nat) (hW : 4≤W) (hv : 14≤v)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,v,x,y]) : False := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  change columnSum d W 0=1 at h0
  change columnSum d W 1=4 at h1
  change columnSum d W 2=v at h2
  have old := actual196_outer_one_tail_constraints t d W can hW h0
  have upper := (old.2.2.2 (by omega)).2
  omega

private theorem fourteen_four_low_impossible
    (t W v x y : Nat) (d : Nat → Nat) (hW : 5≤W) (hv : v<18)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,4,v,x,y]) : False := by
  have head := congrArg (fun s : List Nat => s.take 2) word
  change wordPrefix (columnSum d W) 2=[14,4] at head
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  change columnSum d W 2=v at h2
  have old := actual196_fourteen_four_third_history t W d hW can head
  have third := old.1
  omega

private theorem seven_six_outside_impossible
    (t W b x y : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hb : 1≤b) (hb8 : b≤8) (bad : x<b ∨ b+10<x)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[7,6,b+10,x,y]) : False := by
  have head := congrArg (fun s : List Nat => s.take 4) word
  change wordPrefix (columnSum d W) 4=[7,6,b+10,x] at head
  have bounds := actual_seven_six_growing_fourth_bounds t W b x d hW hb hb8 can head
  omega

private theorem two_nine_nine_fourteen_eleven_impossible
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,9,9,14,11]) : False := by
  obtain ⟨e,K,he,ad,room,hw,hm,member⟩ := previous_five t W d (by omega) can
  rw [word,pred_2_9_9_14_11] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with first|second
  · exact empty_five_impossible (t-1) K e [1,4,9,17,5] (by omega) he first pred_1_4_9_17_5
  · exact outer_one_four_high_impossible (t-1) K 14 16 15 e (by omega) (by decide) he second

private theorem two_nine_fourteen_fourteen_one_impossible
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,9,14,14,1]) : False := by
  obtain ⟨e,K,he,ad,room,hw,hm,member⟩ := previous_five t W d (by omega) can
  rw [word,pred_2_9_14_14_1] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  exact outer_one_four_high_impossible (t-1) K 17 6 10 e (by omega) (by decide) he member

private theorem dead_14_13_5_13_0
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,13,5,13,0]) : False := by
  exact empty_five_impossible t W d [14,13,5,13,0] (by omega) can word pred_14_13_5_13_0

private theorem dead_14_13_5_13_9
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,13,5,13,9]) : False := by
  obtain ⟨e,K,he,_ad,room,_hw,_hm,member⟩ := previous_five t W d (by omega) can
  rw [word,pred_14_13_5_13_9] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with first|second
  · exact seven_six_outside_impossible (t-1) K 2 16 4 e
      (by omega) (by decide) (by decide) (by decide) he first
  · exact seven_six_outside_impossible (t-1) K 2 16 9 e
      (by omega) (by decide) (by decide) (by decide) he second

private theorem dead_14_13_14_4_0
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,13,14,4,0]) : False := by
  obtain ⟨e,K,he,_ad,room,_hw,_hm,member⟩ := previous_five t W d (by omega) can
  rw [word,pred_14_13_14_4_0] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  exact seven_six_outside_impossible (t-1) K 7 1 10 e
      (by omega) (by decide) (by decide) (by decide) he member

private theorem dead_14_13_14_13_0
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,13,14,13,0]) : False := by
  obtain ⟨e,K,he,_ad,room,_hw,_hm,member⟩ := previous_five t W d (by omega) can
  rw [word,pred_14_13_14_13_0] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  exact seven_six_outside_impossible (t-1) K 7 6 0 e
      (by omega) (by decide) (by decide) (by decide) he member

private theorem dead_14_13_14_13_9
    (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,13,14,13,9]) : False := by
  obtain ⟨e,K,he,_ad,room,_hw,_hm,member⟩ := previous_five t W d (by omega) can
  rw [word,pred_14_13_14_13_9] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  exact seven_six_outside_impossible (t-1) K 7 6 4 e
      (by omega) (by decide) (by decide) (by decide) he member

def NongrowingSources : List (List Nat) :=
  [[2,9,9,9,12],[2,14,14,4,2],[2,14,14,9,1]]

def IncomingHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
    7≤K ∧ 1≤t ∧ nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=W ∧
        wordPrefix (columnSum e K) 5∈NongrowingSources ∧
        NoOverflow [5,9,9,9,4] (wordPrefix (columnSum e K) 5) 0 0) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=W ∧
        wordPrefix (columnSum e K) 5=[14,13,5,4,0] ∧
        OverflowTail [9,9,9,4] (segment (columnSum e K) 1 4) 14 1 1))

theorem actual_five_nine_nine_nine_four_incoming
    (t W : Nat) (d : Nat → Nat) (hW : 8≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[5,9,9,9,4]) :
    IncomingHistory t W d := by
  have ht := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,he,ad,room,hw,hm,member⟩ := previous_five t W d (by omega) can
  have Kwide : 7≤K := by omega
  have image := (image_five K W e d (by omega) hm).trans word
  rw [word,pred_5_9_9_9_4] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have selected :
      wordPrefix (columnSum e K) 5∈NongrowingSources ∨
      wordPrefix (columnSum e K) 5=[14,13,5,4,0] := by
    rcases member with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16
    · apply Or.inl
      rw [h0]
      decide
    · exact False.elim (two_nine_nine_fourteen_eleven_impossible (t-1) K e Kwide he h1)
    · exact False.elim (two_nine_fourteen_fourteen_one_impossible (t-1) K e Kwide he h2)
    · apply Or.inl
      rw [h3]
      decide
    · apply Or.inl
      rw [h4]
      decide
    · exact False.elim (fourteen_four_low_impossible (t-1) K 5 4 0 e
        (by omega) (by decide) he h5)
    · exact False.elim (fourteen_four_low_impossible (t-1) K 5 13 0 e
        (by omega) (by decide) he h6)
    · exact False.elim (fourteen_four_low_impossible (t-1) K 5 13 9 e
        (by omega) (by decide) he h7)
    · exact False.elim (fourteen_four_low_impossible (t-1) K 14 4 0 e
        (by omega) (by decide) he h8)
    · exact False.elim (fourteen_four_low_impossible (t-1) K 14 13 0 e
        (by omega) (by decide) he h9)
    · exact False.elim (fourteen_four_low_impossible (t-1) K 14 13 9 e
        (by omega) (by decide) he h10)
    · exact Or.inr h11
    · exact False.elim (dead_14_13_5_13_0 (t-1) K e Kwide he h12)
    · exact False.elim (dead_14_13_5_13_9 (t-1) K e Kwide he h13)
    · exact False.elim (dead_14_13_14_4_0 (t-1) K e Kwide he h14)
    · exact False.elim (dead_14_13_14_13_0 (t-1) K e Kwide he h15)
    · exact False.elim (dead_14_13_14_13_9 (t-1) K e Kwide he h16)
  refine ⟨e,K,he,ad,Kwide,by omega,hw,hm,?_⟩
  rcases selected with ng|grow
  · have head : columnSum e K 0=2 := by
      have choices := ng
      unfold NongrowingSources at choices
      simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
      rcases choices with first|second|third
      · have h := congrArg (fun s : List Nat => s.getD 0 0) first
        exact h
      · have h := congrArg (fun s : List Nat => s.getD 0 0) second
        exact h
      · have h := congrArg (fun s : List Nat => s.getD 0 0) third
        exact h
    have zero := NormalizationBridge.outer_small_no_overflow (columnSum e K) K ad (by omega)
    have same : K=W := by simpa [nextWidth,zero] using hw
    have cells := nongrowing_prefix (columnSum e K) K 5 [5,9,9,9,4] ad (by omega) zero image
    exact Or.inl ⟨zero,same,ng,cells⟩
  · have head : columnSum e K 0=14 := by
      have h := congrArg (fun s : List Nat => s.getD 0 0) grow
      exact h
    have one := OverflowNormalizationNine.outer_large_overflow (columnSum e K) K ad (by omega)
    have extra : K+1=W := by simpa [nextWidth,one] using hw
    have lo1 : DecimalDigits.carry (columnSum e K) 1=1 := by
      change (columnSum e K 0+0)/10=1
      rw [head]
    have tailImage := congrArg (fun s : List Nat => s.tail) image
    change segment (nextColumns (columnSum e K) K) 1 4=[9,9,9,4] at tailImage
    have tail := actual_overflowTail (columnSum e K) K 1 4 ad (by decide) (by omega) one
    rw [show K-1+1=K from by omega,tailImage,head,lo1,one] at tail
    exact Or.inr ⟨one,extra,grow,tail⟩

#print axioms actual_five_nine_nine_nine_four_incoming

end P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming
