import P196.Actual196SourceNineE8ConstrainedEighthExclusions
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
The two lower ninth roots ending in three or four have the same complete
actual predecessor chain. The common terminal prefix is retained: its
eight growing predecessors force only its ninth reverse carry to zero.
That port contradicts the next nongrowing row ending in five.
Four inverse rows are copied from the saved exploration, while the one
terminal row was expanded once and all eight outputs are retained.
The three frame utilities are exact private copies from SixthCoupling.
The width-reflection and actual predecessor pattern are attributed to
ParentNinthSmall. No earlier proof or transport receives new credit.
The roots ending in one or two remain open. No age or incoming-mode
premise is added, and this module makes no first-hit attachment claim.
-/
namespace Actual196C2BOneHNineParentLowNinth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def terminalTwelvePredecessors : List (List Nat) :=
  [[10,3,3,2,5,9,15,2,9],
   [10,3,3,11,5,9,15,2,9],
   [10,3,12,2,5,9,15,2,9],
   [10,3,12,11,5,9,15,2,9],
   [10,12,3,2,5,9,15,2,9],
   [10,12,3,11,5,9,15,2,9],
   [10,12,12,2,5,9,15,2,9],
   [10,12,12,11,5,9,15,2,9]]

theorem low_ninth_inverse_rows :
    prefixPredecessors [1,4,6,5,7,15,5,8,12] = terminalTwelvePredecessors ∧
    prefixPredecessors [2,8,12,10,15,10,11,17,5] =
      [[1,4,6,5,7,15,5,8,12]] ∧
    prefixPredecessors [4,17,5,2,12,2,4,15,11] =
      [[2,8,12,10,15,10,11,17,5]] ∧
    prefixPredecessors [9,14,11,5,4,5,9,11,3] =
      [[4,17,5,2,12,2,4,15,11]] ∧
    prefixPredecessors [9,14,11,5,4,5,9,11,4] =
      [[4,17,5,2,12,2,4,15,11]] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem actual_nine_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=p)
    (hbad : p.getD 0 0 ≠ p.getD 8 0) : 10≤L := by
  by_cases hlarge : 10≤L
  · exact hlarge
  · have hLeq : L=9 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h8 := congrArg (fun s : List Nat => s.getD 8 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 8=p.getD 8 0 at h8
    have hi0 : L-1-0=8 := by omega
    rw [hi0,h0,h8] at hs0
    exact False.elim (hbad hs0)

private theorem actual_nine_predecessor_with_maps
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=p)
    (hbad : p.getD 0 0 ≠ p.getD 8 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 9≤K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (columnSum e K) 9 ∈ prefixPredecessors p := by
  have hL10 := actual_nine_nonreflection_width t L d p hL hd hp hbad
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 9≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 9=wordPrefix (columnSum d L) 9 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,
      nextColumns q K 6,nextColumns q K 7,nextColumns q K 8]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,
      columnSum d L 6,columnSum d L 7,columnSum d L 8]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),
      hmap 6 (by omega),hmap 7 (by omega),hmap 8 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 9 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,by omega,hw,hmap,hmem⟩

private theorem terminal_predecessor_fields (q : Nat → Nat)
    (hp : wordPrefix q 9 ∈ terminalTwelvePredecessors) :
    q 0=10 ∧ q 4=5 ∧ q 5=9 ∧ q 6=15 ∧ q 7=2 ∧ q 8=9 := by
  simp only [terminalTwelvePredecessors,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  all_goals
    exact ⟨congrArg (fun s : List Nat => s.getD 0 0) hp,
      congrArg (fun s : List Nat => s.getD 4 0) hp,
      congrArg (fun s : List Nat => s.getD 5 0) hp,
      congrArg (fun s : List Nat => s.getD 6 0) hp,
      congrArg (fun s : List Nat => s.getD 7 0) hp,
      congrArg (fun s : List Nat => s.getD 8 0) hp⟩

private theorem head_ten_grows (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (h0 : q 0=10) :
    DecimalDigits.carry q K=1 := by
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have hr := reverse_frame q K 0 ha ha.1
  change (q 0+DecimalDigits.carry q (K-1))/10=DecimalDigits.carry q K at hr
  rw [h0] at hr
  have hv : (10+DecimalDigits.carry q (K-1))/10=1 := by omega
  exact hr.symm.trans hv

private theorem head_one_nongrowing (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (h0 : q 0=1) :
    DecimalDigits.carry q K=0 := by
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (Nat.sub_le K 1)
  have hr := reverse_frame q K 0 ha ha.1
  change (q 0+DecimalDigits.carry q (K-1))/10=DecimalDigits.carry q K at hr
  rw [h0] at hr
  have hv : (1+DecimalDigits.carry q (K-1))/10=0 := by omega
  exact hr.symm.trans hv

private theorem terminal_delay_reverse (r : Nat) (hr : r<2)
    (he : 12=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit 2 r) : r=1 := by
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with rfl | rfl
  · have hbad : (12 : Nat)=11 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    cases hbad
  · rfl

private theorem nine_reverse_one (r : Nat) (hr : r<2)
    (he : SevenColumn.carry 9 r=1) : r=1 := by
  unfold SevenColumn.carry at he
  omega

theorem actual_terminal_twelve_reverse_nine_zero
    (t L : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[1,4,6,5,7,15,5,8,12]) :
    DecimalDigits.carry (columnSum d L) (L-9)=0 := by
  obtain ⟨e,K,he,hK,_hage,hw,hmap,hmem⟩ :=
    actual_nine_predecessor_with_maps t L d _ hL hd hp (by decide)
  rw [low_ninth_inverse_rows.1] at hmem
  let q := columnSum e K
  have haq : Admissible K q := canonical_admissible _ _ _ he
  obtain ⟨hq0,hq4,hq5,hq6,hq7,hq8⟩ := terminal_predecessor_fields q hmem
  have hg := head_ten_grows q K haq hq0
  have hne : DecimalDigits.carry q K≠0 := by rw [hg]; decide
  change nextWidth q K=L at hw
  have hLK : L=K+1 := by
    simpa only [nextWidth,if_neg hne] using hw.symm
  have hl4 := DecimalDigits.carry_bounded q K haq.2.2.1 4 (by omega)
  have hl5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [hq4]
    omega
  have hl6 : DecimalDigits.carry q 6=0 := by
    change (q 5+DecimalDigits.carry q 5)/10=0
    simp only [hq5,hl5,Nat.reduceAdd,Nat.reduceDiv]
  have hl7 : DecimalDigits.carry q 7=1 := by
    change (q 6+DecimalDigits.carry q 6)/10=1
    simp only [hq6,hl6,Nat.reduceAdd,Nat.reduceDiv]
  have hl8 : DecimalDigits.carry q 8=0 := by
    change (q 7+DecimalDigits.carry q 7)/10=0
    simp only [hq7,hl7,Nat.reduceAdd,Nat.reduceDiv]
  have hl9 : DecimalDigits.carry q 9=0 := by
    change (q 8+DecimalDigits.carry q 8)/10=0
    simp only [hq8,hl8,Nat.reduceAdd,Nat.reduceDiv]
  have hc8 : columnSum d L 8=12 :=
    congrArg (fun s : List Nat => s.getD 8 0) hp
  have hem := growing_emission q K 8 haq (by omega) (by decide) hg
  change nextColumns q K 8=
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q 8)+
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q (K-8)) at hem
  rw [hmap 8 (by omega),hc8,hq8,hl8,hq7] at hem
  have hr8 := terminal_delay_reverse (DecimalDigits.carry q (K-8))
    (Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded q K haq.2.2.1 (K-8) (Nat.sub_le K 8))) hem
  have hrev := reverse_frame q K 8 haq (by omega)
  change SevenColumn.carry (q 8) (DecimalDigits.carry q (K-9))=
    DecimalDigits.carry q (K-8) at hrev
  rw [hq8,hr8] at hrev
  have hr9 := nine_reverse_one (DecimalDigits.carry q (K-9))
    (Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded q K haq.2.2.1 (K-9) (Nat.sub_le K 9))) hrev
  exact P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
    q (columnSum d L) K L 8 haq (canonical_admissible _ _ _ hd)
    hLK (by omega) hg hmap hq8 hl9 hr9

theorem actual_two_eight_twelve_terminal_five_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[2,8,12,10,15,10,11,17,5]) :
    False := by
  obtain ⟨e,K,he,hK,_hage,_hw,hmap,hmem⟩ :=
    actual_nine_predecessor_with_maps t L d _ hL hd hp (by decide)
  rw [low_ninth_inverse_rows.2.1] at hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  let q := columnSum e K
  have haq : Admissible K q := canonical_admissible _ _ _ he
  have hq0 : q 0=1 := congrArg (fun s : List Nat => s.getD 0 0) hmem
  have hq4 : q 4=7 := congrArg (fun s : List Nat => s.getD 4 0) hmem
  have hq5 : q 5=15 := congrArg (fun s : List Nat => s.getD 5 0) hmem
  have hq6 : q 6=5 := congrArg (fun s : List Nat => s.getD 6 0) hmem
  have hq7 : q 7=8 := congrArg (fun s : List Nat => s.getD 7 0) hmem
  have hq8 : q 8=12 := congrArg (fun s : List Nat => s.getD 8 0) hmem
  have hn := head_one_nongrowing q K haq hq0
  have hr9 := actual_terminal_twelve_reverse_nine_zero (t-1) K e hK he hmem
  have hl4 := DecimalDigits.carry_bounded q K haq.2.2.1 4 (by omega)
  have hl5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [hq4]
    omega
  have hl6 : DecimalDigits.carry q 6=1 := by
    change (q 5+DecimalDigits.carry q 5)/10=1
    simp only [hq5,hl5,Nat.reduceAdd,Nat.reduceDiv]
  have hl7 : DecimalDigits.carry q 7=0 := by
    change (q 6+DecimalDigits.carry q 6)/10=0
    simp only [hq6,hl6,Nat.reduceAdd,Nat.reduceDiv]
  have hl8 : DecimalDigits.carry q 8=0 := by
    change (q 7+DecimalDigits.carry q 7)/10=0
    simp only [hq7,hl7,Nat.reduceAdd,Nat.reduceDiv]
  have hb8 : columnSum d L 8=5 :=
    congrArg (fun s : List Nat => s.getD 8 0) hp
  have hem := nongrowing_emission q K 8 haq (by omega) hn
  change nextColumns q K 8=
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q 8)+
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q (K-9)) at hem
  rw [hmap 8 (by omega),hb8,hq8,hl8,hr9] at hem
  have hbad : (5 : Nat)=4 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
  cases hbad

private theorem actual_four_seventeen_terminal_eleven_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[4,17,5,2,12,2,4,15,11]) :
    False := by
  obtain ⟨e,K,he,hK,_hage,_hw,_hmap,hmem⟩ :=
    actual_nine_predecessor_with_maps t L d _ hL hd hp (by decide)
  rw [low_ninth_inverse_rows.2.2.1] at hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  exact actual_two_eight_twelve_terminal_five_impossible (t-1) K e hK he hmem

private theorem actual_hnine_parent_terminal_three_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,3]) :
    False := by
  obtain ⟨e,K,he,hK,_hage,_hw,_hmap,hmem⟩ :=
    actual_nine_predecessor_with_maps t L d _ hL hd hp (by decide)
  rw [low_ninth_inverse_rows.2.2.2.1] at hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  exact actual_four_seventeen_terminal_eleven_impossible (t-1) K e hK he hmem

private theorem actual_hnine_parent_terminal_four_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,4]) :
    False := by
  obtain ⟨e,K,he,hK,_hage,_hw,_hmap,hmem⟩ :=
    actual_nine_predecessor_with_maps t L d _ hL hd hp (by decide)
  rw [low_ninth_inverse_rows.2.2.2.2] at hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  exact actual_four_seventeen_terminal_eleven_impossible (t-1) K e hK he hmem

theorem actual_hnine_parent_low_ninth_at_most_two
    (t L x : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (hx : 1≤x ∧ x≤4) : x≤2 := by
  by_cases hs : x≤2
  · exact hs
  · have hc : x=3 ∨ x=4 := by omega
    rcases hc with rfl | rfl
    · exact False.elim
        (actual_hnine_parent_terminal_three_impossible t L d hL hd hp)
    · exact False.elim
        (actual_hnine_parent_terminal_four_impossible t L d hL hd hp)

#print axioms low_ninth_inverse_rows
#print axioms actual_terminal_twelve_reverse_nine_zero
#print axioms actual_two_eight_twelve_terminal_five_impossible
#print axioms actual_hnine_parent_low_ninth_at_most_two

end Actual196C2BOneHNineParentLowNinth
