import P196.NeutralNineCap.EightBulkOpeningHead

/-! A uniform lower bound at the first physical crop.
The checked opening-head theorem supplies the actual heads and odd-tail
carries. The last three edges alone then force a positive second cell at
rows6 and7, and a cropped head at least3. Every carry belongs to the same
source tail. No selected trace, closing edge, or cap existence is assumed.
-/
namespace NeutralNineCap.EightBulkFirstCropLowerBound

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def localHead (i : Nat) : Nat := if i=0 then 10 else 0
private def secondOutput (i y b : Nat) : Nat :=
  if i=0 then (y+1)%10+(y+b)%10 else y%10+(y+b)/10

/- Only the two consumed normalizer shapes are checked. Phase7 uses the
same odd prefix formula as phase5; its different target crop stays intact. -/
private theorem second_table : ∀ i : Fin 2, ∀ y : Fin 19, ∀ b : Fin 2,
    (prefixFrame (rightFrameAt (5+i.val))
      (word (5+i.val)++[localHead i.val,y.val]) b.val).getD 9 0 =
      secondOutput i.val y.val b.val := by
  decide +kernel

private theorem odd_prefix_same (y b : Nat) :
    prefixFrame (rightFrameAt 7) (word 7++[10,y]) b =
      prefixFrame (rightFrameAt 5) (word 5++[10,y]) b := by
  rfl

private theorem source_bounds (t a y : Nat) (T Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++(a::y::T)) Z) :
    y<19 ∧ exitCarry T.reverse (rightFrameAt t).highIn<2 := by
  have hy := ha.1 y (List.mem_append_right _
    (List.mem_cons_of_mem _ List.mem_cons_self))
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hhi : (rightFrameAt t).highIn≤1 := hf.highIn
  have hb := exit_bound T.reverse (rightFrameAt t).highIn hhi
    (fun z hz => ha.1 z (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hz)))))
  omega

private theorem target_second (i : Fin 2) (a y : Nat) (U : List Nat) :
    (((rightFrameAt (5+i.val)).targetLeft++
      (word (6+i.val)++(a::y::U))++
      (rightFrameAt (5+i.val)).targetRight).take 10).getD 9 0=y := by
  have hi : i.val=0 ∨ i.val=1 := by omega
  rcases hi with hi|hi <;> simp only [hi] <;> rfl

private theorem actual_second (i : Fin 2) (y a' y' : Nat) (T U : List Nat)
    (ha : Accept (rightFrameAt (5+i.val))
      (word (5+i.val)++(localHead i.val::y::T))
      (word (6+i.val)++(a'::y'::U))) :
    y'=secondOutput i.val y
      (exitCarry T.reverse (rightFrameAt (5+i.val)).highIn) := by
  have hi : (word (5+i.val)++[localHead i.val,y])++T =
      word (5+i.val)++(localHead i.val::y::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hp := take_window_prefix (rightFrameAt (5+i.val))
    (word (5+i.val)++[localHead i.val,y]) T
  rw [hi,ha.2.2.1] at hp
  have hl : (word (5+i.val)++[localHead i.val,y]).length=10 := by
    have hi : i.val=0 ∨ i.val=1 := by omega
    rcases hi with hi|hi <;> simp only [hi] <;> rfl
  rw [hl] at hp
  have hh := congrArg (fun W : List Nat => W.getD 9 0) hp
  dsimp only at hh
  rw [target_second i a' y' U] at hh
  have hb := source_bounds (5+i.val) (localHead i.val) y T _ ha
  have ht := second_table i ⟨y,hb.1⟩
    ⟨exitCarry T.reverse (rightFrameAt (5+i.val)).highIn,hb.2⟩
  dsimp only at ht
  exact hh.trans ht

private theorem actual_crop (y : Nat) (T Z : List Nat)
    (ha : Accept (rightFrameAt 7) (word 7++(10::y::T)) (word 8++Z)) :
    Z.headD 0=(y+1)%10+
      (y+exitCarry T.reverse (rightFrameAt 7).highIn)%10 := by
  have hi : (word 7++[10,y])++T=word 7++(10::y::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hp := take_window_prefix (rightFrameAt 7) (word 7++[10,y]) T
  rw [hi,ha.2.2.1] at hp
  have hl : (word 7++[10,y]).length=10 := by rfl
  rw [hl] at hp
  have hh := congrArg (fun W : List Nat => W.getD 9 0) hp
  dsimp only at hh
  have hz : (((rightFrameAt 7).targetLeft++(word 8++Z)++
      (rightFrameAt 7).targetRight).take 10).getD 9 0=Z.headD 0 := by
    cases Z <;> rfl
  rw [hz,odd_prefix_same] at hh
  have hb := source_bounds 7 10 y T _ ha
  have ht := second_table (0 : Fin 2) ⟨y,hb.1⟩
    ⟨exitCarry T.reverse (rightFrameAt 7).highIn,hb.2⟩
  dsimp only [localHead,secondOutput] at ht
  exact hh.trans ht

private theorem three_edge_arithmetic
    (y5 b5 y6 b6 y7 b7 z : Nat)
    (hk5 : (y5+b5)/10=0) (hk7 : (y7+b7)/10=0)
    (h5 : y6=(y5+1)%10+(y5+b5)%10)
    (h6 : y7=y6%10+(y6+b6)/10)
    (h7 : z=(y7+1)%10+(y7+b7)%10) : 3≤z := by
  have hy6 : 0<y6 := by omega
  have hy7 : 0<y7 := by omega
  omega

/-- A local physical consequence of edges5,6,7. Both zero-carry assumptions
refer to the same y::T tails occurring in the accepted source words.
The final target is arbitrary, including an initially unassumed empty Z. -/
theorem last_three_edges_ge_three (y5 y6 y7 : Nat)
    (T5 T6 T7 Z : List Nat)
    (h5 : Accept (rightFrameAt 5) (word 5++(10::y5::T5))
      (word 6++(0::y6::T6)))
    (h6 : Accept (rightFrameAt 6) (word 6++(0::y6::T6))
      (word 7++(10::y7::T7)))
    (h7 : Accept (rightFrameAt 7) (word 7++(10::y7::T7)) (word 8++Z))
    (hc5 : exitCarry (y5::T5).reverse (rightFrameAt 5).highIn=0)
    (hc7 : exitCarry (y7::T7).reverse (rightFrameAt 7).highIn=0) :
    3≤Z.headD 0 := by
  let b5 := exitCarry T5.reverse (rightFrameAt 5).highIn
  let b6 := exitCarry T6.reverse (rightFrameAt 6).highIn
  let b7 := exitCarry T7.reverse (rightFrameAt 7).highIn
  have hk5 : (y5+b5)/10=0 := by
    simpa only [b5,List.reverse_cons,exit_append,exitCarry] using hc5
  have hk7 : (y7+b7)/10=0 := by
    simpa only [b7,List.reverse_cons,exit_append,exitCarry] using hc7
  have he5 := actual_second (0 : Fin 2) y5 0 y6 T5 T6 h5
  have he6 := actual_second (1 : Fin 2) y6 10 y7 T6 T7 h6
  have he7 := actual_crop y7 T7 Z h7
  exact three_edge_arithmetic y5 b5 y6 b6 y7 b7 (Z.headD 0) hk5 hk7
    he5 he6 he7

private theorem split_two (W : List Nat) (hw : 2≤W.length) :
    W=W.headD 0::W.tail.headD 0::W.tail.tail := by
  cases W with
  | nil => simp only [List.length_nil] at hw; omega
  | cons a U =>
      cases U with
      | nil => simp only [List.length_cons,List.length_nil] at hw; omega
      | cons y T => rfl

/-- Every full opening chain of initial free width at least2 has cropped
head at least3. The checked head/carry theorem and one-edge width transport
are reused unchanged; no periodic cap rows or selected trace is assumed. -/
theorem opening_first_crop_ge_three (R : Nat → List Nat)
    (h : ∀ t, t<8 → Accept (rightFrameAt t)
      (word t++R t) (word (t+1)++R (t+1)))
    (hwidth : 2≤(R 0).length) : 3≤(R 8).headD 0 := by
  have widths : ∀ t, t≤7 → (R t).length=(R 0).length := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have hn : EightBulkRotation.next t=t+1 := by
          unfold EightBulkRotation.next
          omega
        have ha : Accept (rightFrameAt t) (word t++R t)
            (word (EightBulkRotation.next t)++R (t+1)) := by
          simpa only [hn] using h t (by omega)
        exact (EightBulkSmallCaps.accepted_cap_length_all t _ _ ha).trans
          (ih (by omega))
  have heads := EightBulkOpeningHead.opening_heads_and_odd_carries R h (by omega)
  have h5 := heads (2 : Fin 4)
  have h7 := heads (3 : Fin 4)
  change (R 4).headD 0=0 ∧ (R 5).headD 0=10 ∧
    exitCarry (R 5).tail.reverse (rightFrameAt 5).highIn=0 at h5
  change (R 6).headD 0=0 ∧ (R 7).headD 0=10 ∧
    exitCarry (R 7).tail.reverse (rightFrameAt 7).highIn=0 at h7
  let y : Nat → Nat := fun t => (R t).tail.headD 0
  let T : Nat → List Nat := fun t => (R t).tail.tail
  have row5 : R 5=10::y 5::T 5 := by
    have he := split_two (R 5) (by rw [widths 5 (by decide)]; exact hwidth)
    simpa only [y,T,h5.2.1] using he
  have row6 : R 6=0::y 6::T 6 := by
    have he := split_two (R 6) (by rw [widths 6 (by decide)]; exact hwidth)
    simpa only [y,T,h7.1] using he
  have row7 : R 7=10::y 7::T 7 := by
    have he := split_two (R 7) (by rw [widths 7 (by decide)]; exact hwidth)
    simpa only [y,T,h7.2.1] using he
  apply last_three_edges_ge_three (y 5) (y 6) (y 7) (T 5) (T 6) (T 7) (R 8)
  · simpa only [row5,row6] using h 5 (by decide)
  · simpa only [row6,row7] using h 6 (by decide)
  · simpa only [row7] using h 7 (by decide)
  · simpa only [row5,List.tail_cons] using h5.2.2
  · simpa only [row7,List.tail_cons] using h7.2.2

#print axioms last_three_edges_ge_three
#print axioms opening_first_crop_ge_three

end NeutralNineCap.EightBulkFirstCropLowerBound
