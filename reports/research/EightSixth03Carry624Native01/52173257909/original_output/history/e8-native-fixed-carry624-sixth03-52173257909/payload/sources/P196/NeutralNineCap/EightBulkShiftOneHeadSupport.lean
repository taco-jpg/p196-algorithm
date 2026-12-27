import P196.NeutralNineCap.EightBulkShiftOneHeadTrace

/-! Necessary initial-head support for the complete second crop block.

The scalar argument keeps all eight existing nine-coefficient prefix
equalities. The four exceptional heads propagate through an even/odd
pair whenever the actual known bulk prefix matches. The last crop asks
for the fixed raw coefficient16, not a next free head.

The physical consumer uses the actual reverse exit of the SAME source
tail in every edge. The eight source cap rows are independently indexed
and explicitly nonempty. All eight full Accept hypotheses remain, and
the final target row may be empty. No return or cap existence is asserted.
-/
namespace NeutralNineCap.EightBulkShiftOneHeadSupport

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkShiftOneHeadTrace

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def headSupport : List Nat := [0,1,2,3,4,5,6,7,10,11,12,13,14,15,16]

private abbrev Bad (x : Nat) : Prop := x=8 ∨ x=9 ∨ x=17 ∨ x=18
private def badValue (i : Fin 4) : Nat := [8,9,17,18].getD i.val 0
private def evenOutput (x c : Nat) : Nat := (rawPrefix 8 x c).getD 8 0

/- These small schedule checks compare only the consumed frame fields.
The different exterior border coefficients do not enter rawPrefix. -/
private theorem even_fields : ∀ j : Fin 4,
    word (8+2*j.val)=word 8 ∧
    (rightFrameAt (8+2*j.val)).lowIn=(rightFrameAt 8).lowIn ∧
    (rightFrameAt (8+2*j.val)).highLeft0=(rightFrameAt 8).highLeft0 ∧
    (rightFrameAt (8+2*j.val)).highLeft1=(rightFrameAt 8).highLeft1 ∧
    (rightFrameAt (8+2*j.val)).targetLeft=[] ∧
    word (EightBulkRotation.next (8+2*j.val))=word 9 := by
  decide +kernel

private theorem odd_fields : ∀ j : Fin 4,
    word (9+2*j.val)=word 9 ∧
    (rightFrameAt (9+2*j.val)).lowIn=(rightFrameAt 9).lowIn ∧
    (rightFrameAt (9+2*j.val)).highLeft0=(rightFrameAt 9).highLeft0 ∧
    (rightFrameAt (9+2*j.val)).highLeft1=(rightFrameAt 9).highLeft1 := by
  decide +kernel

private theorem odd_targets : ∀ j : Fin 3,
    (rightFrameAt (9+2*j.val)).targetLeft=[] ∧
    word (EightBulkRotation.next (9+2*j.val))=word 10 := by
  decide +kernel

private theorem raw_even (j : Fin 4) (x c : Nat) :
    rawPrefix (8+2*j.val) x c=rawPrefix 8 x c := by
  rcases even_fields j with ⟨hw,hl,h0,h1,_,_⟩
  simp only [rawPrefix,prefixFrame,hw,hl,h0,h1]

private theorem raw_odd (j : Fin 4) (x c : Nat) :
    rawPrefix (9+2*j.val) x c=rawPrefix 9 x c := by
  rcases odd_fields j with ⟨hw,hl,h0,h1⟩
  simp only [rawPrefix,prefixFrame,hw,hl,h0,h1]

private theorem required_even (j : Fin 4) (y : Nat) :
    requiredPrefix (8+2*j.val) y=word 9++[y] := by
  rcases even_fields j with ⟨_,_,_,_,hleft,hw⟩
  unfold requiredPrefix
  rw [hleft,hw]
  rfl

private theorem required_odd (j : Fin 3) (y : Nat) :
    requiredPrefix (9+2*j.val) y=word 10++[y] := by
  rcases odd_targets j with ⟨hleft,hw⟩
  unfold requiredPrefix
  rw [hleft,hw]
  rfl

/-- The next free head is outside the nine observed coefficients. -/
private theorem required_final (y : Nat) :
    requiredPrefix 15 y=word 10++[16] := by
  rfl

/- Only4 exceptional source heads times2 even times2 odd inlet values.
The middle head is the actual even output, not a new independent value. -/
private theorem bad_pair_table : ∀ j : Fin 4, ∀ a b : Fin 2,
    let y := evenOutput (badValue j) a.val
    (rawPrefix 9 y b.val).take 8=word 10 →
      Bad ((rawPrefix 9 y b.val).getD 8 0) := by
  decide +kernel

private theorem bad_index (x : Nat) (h : Bad x) :
    ∃ j : Fin 4, x=badValue j := by
  rcases h with h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

private theorem bad_pair (x a b : Nat) (hx : Bad x) (ha : a<2) (hb : b<2)
    (hbulk : (rawPrefix 9 (evenOutput x a) b).take 8=word 10) :
    Bad ((rawPrefix 9 (evenOutput x a) b).getD 8 0) := by
  rcases bad_index x hx with ⟨j,hj⟩
  subst x
  exact bad_pair_table j ⟨a,ha⟩ ⟨b,hb⟩ hbulk

/-- Every bounded scalar chain through all eight actual prefix equations
starts in this support. The true last crop is included. The arbitrary
value x8 is discarded there and is not equated to coefficient16. -/
theorem scalar_head_support (x c : Nat → Nat)
    (hbound : ∀ i, i<8 → x i<19)
    (hbit : ∀ i, i<8 → c i<2)
    (hprefix : ∀ i, i<8 →
      rawPrefix (8+i) (x i) (c i)=requiredPrefix (8+i) (x (i+1))) :
    x 0 ∈ headSupport := by
  have evenEdge (j : Fin 4) :
      rawPrefix 8 (x (2*j.val)) (c (2*j.val))=word 9++[x (2*j.val+1)] := by
    have he := hprefix (2*j.val) (by omega)
    rw [raw_even j,required_even j] at he
    exact he
  have oddEdge (j : Fin 3) :
      rawPrefix 9 (x (2*j.val+1)) (c (2*j.val+1))=word 10++[x (2*j.val+2)] := by
    have he := hprefix (2*j.val+1) (by omega)
    have ht : 8+(2*j.val+1)=9+2*j.val := by omega
    rw [ht,raw_odd ⟨j.val,by omega⟩,required_odd j] at he
    simpa only [Nat.add_assoc] using he
  have lastEdge : rawPrefix 9 (x 7) (c 7)=word 10++[16] := by
    have he := hprefix 7 (by decide)
    change rawPrefix 15 (x 7) (c 7)=requiredPrefix 15 (x 8) at he
    have hraw := raw_odd (3 : Fin 4) (x 7) (c 7)
    change rawPrefix 15 (x 7) (c 7)=rawPrefix 9 (x 7) (c 7) at hraw
    rw [hraw,required_final] at he
    exact he
  have advance (j : Fin 3) (hx : Bad (x (2*j.val))) : Bad (x (2*j.val+2)) := by
    have he := congrArg (fun W : List Nat => W.getD 8 0)
      (evenEdge ⟨j.val,by omega⟩)
    change evenOutput (x (2*j.val)) (c (2*j.val))=x (2*j.val+1) at he
    have ho := oddEdge j
    have hbulk :
        (rawPrefix 9 (evenOutput (x (2*j.val)) (c (2*j.val)))
          (c (2*j.val+1))).take 8=word 10 := by
      rw [he,ho]
      rfl
    have hb := bad_pair (x (2*j.val)) (c (2*j.val)) (c (2*j.val+1))
      hx (hbit _ (by omega)) (hbit _ (by omega)) hbulk
    rw [he,ho] at hb
    exact hb
  have hnot : ¬ Bad (x 0) := by
    intro h0
    have h2 := advance (0 : Fin 3) h0
    have h4 := advance (1 : Fin 3) h2
    have h6 := advance (2 : Fin 3) h4
    have he := congrArg (fun W : List Nat => W.getD 8 0) (evenEdge (3 : Fin 4))
    change evenOutput (x 6) (c 6)=x 7 at he
    have hbulk : (rawPrefix 9 (evenOutput (x 6) (c 6)) (c 7)).take 8=word 10 := by
      rw [he,lastEdge]
      rfl
    have hb := bad_pair (x 6) (c 6) (c 7) h6
      (hbit 6 (by decide)) (hbit 7 (by decide)) hbulk
    rw [he,lastEdge] at hb
    change Bad 16 at hb
    exact (by decide : ¬ Bad 16) hb
  have hx := hbound 0 (by decide)
  simp only [Bad] at hnot
  simp only [headSupport,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem clock_lengths : ∀ i : Fin 8,
    (word (8+i.val)).length=8 ∧ (word (9+i.val)).length=8 := by
  decide +kernel

private theorem take_target_nine (L W : List Nat) (hW : W.length=8)
    (y : Nat) (U V : List Nat) :
    (L++(W++(y::U))++V).take 9=(L++W++[y]).take 9 := by
  have he : L++(W++(y::U))++V=(L++W++[y])++(U++V) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [he,List.take_append_of_le_length (by
    simp only [List.length_append,List.length_singleton,hW]
    omega)]

private theorem actual_scalar_prefix (i : Fin 7) (x y : Nat) (T U : List Nat)
    (ha : Accept (rightFrameAt (8+i.val))
      (word (8+i.val)++(x::T)) (word (9+i.val)++(y::U))) :
    rawPrefix (8+i.val) x
      (exitCarry T.reverse (rightFrameAt (8+i.val)).highIn)=
      requiredPrefix (8+i.val) y := by
  have hi : (word (8+i.val)++[x])++T=word (8+i.val)++(x::T) := by
    simp only [List.append_assoc,List.singleton_append]
  have hp := take_window_prefix (rightFrameAt (8+i.val)) (word (8+i.val)++[x]) T
  rw [hi,ha.2.2.1] at hp
  have hlens := clock_lengths ⟨i.val,by omega⟩
  have hl : (word (8+i.val)++[x]).length=9 := by
    simp only [List.length_append,List.length_singleton,hlens.1]
  rw [hl,take_target_nine _ _ hlens.2 _ _ _] at hp
  have hn : EightBulkRotation.next (8+i.val)=9+i.val := by
    unfold EightBulkRotation.next
    omega
  simpa only [rawPrefix,requiredPrefix,hn] using hp.symm

/-- The final target cap Z is arbitrary, including the empty list. -/
private theorem actual_final_prefix (x y : Nat) (T Z : List Nat)
    (ha : Accept (rightFrameAt 15) (word 15++(x::T)) (word 16++Z)) :
    rawPrefix 15 x (exitCarry T.reverse (rightFrameAt 15).highIn)=
      requiredPrefix 15 y := by
  have hi : (word 15++[x])++T=word 15++(x::T) := by
    simp only [List.append_assoc,List.singleton_append]
  have hp := take_window_prefix (rightFrameAt 15) (word 15++[x]) T
  rw [hi,ha.2.2.1] at hp
  have hl : (word 15++[x]).length=9 := by rfl
  rw [hl] at hp
  have ht : ((rightFrameAt 15).targetLeft++(word 16++Z)++
      (rightFrameAt 15).targetRight).take 9=word 10++[16] := by rfl
  rw [ht] at hp
  rw [required_final]
  exact hp.symm

private theorem actual_source_bounds (i : Fin 8) (x : Nat) (T Z : List Nat)
    (ha : Accept (rightFrameAt (8+i.val)) (word (8+i.val)++(x::T)) Z) :
    x<19 ∧ exitCarry T.reverse (rightFrameAt (8+i.val)).highIn<2 := by
  have hx := ha.1 x (List.mem_append_right _ List.mem_cons_self)
  have hf := N76UniformCapGluing.table_shape ((8+i.val)%76) (Nat.mod_lt _ (by decide))
  have hhi : (rightFrameAt (8+i.val)).highIn≤1 := hf.highIn
  have hc := exit_bound T.reverse (rightFrameAt (8+i.val)).highIn hhi
    (fun z hz => ha.1 z (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_reverse.mp hz))))
  omega

/-- Complete actual edges8 through15 with independently indexed nonempty
source cap rows have the stated necessary initial-head support. Every
inlet is the actual reverse exit of that same source tail. The phase15
target may be empty: its next free head is outside the observed prefix.
No closing edge, temporal return, or cap existence is asserted. -/
theorem actual_head_support (R : Nat → List Nat)
    (h : ∀ i, i<8 → Accept (rightFrameAt (8+i))
      (word (8+i)++R (8+i)) (word (9+i)++R (9+i)))
    (hne : ∀ i, i<8 → R (8+i)≠[]) : (R 8).headD 0 ∈ headSupport := by
  let x : Nat → Nat := fun i => (R (8+i)).headD 0
  let T : Nat → List Nat := fun i => (R (8+i)).tail
  let c : Nat → Nat := fun i => exitCarry (T i).reverse (rightFrameAt (8+i)).highIn
  have rows : ∀ i, i<8 → R (8+i)=x i::T i := by
    intro i hi
    cases he : R (8+i) with
    | nil => exact False.elim (hne i hi he)
    | cons a U => simp only [x,T,he,List.headD_cons,List.tail_cons]
  have sourceEdge (i : Fin 8) : Accept (rightFrameAt (8+i.val))
      (word (8+i.val)++(x i.val::T i.val)) (word (9+i.val)++R (9+i.val)) := by
    simpa only [rows i.val i.isLt] using h i.val i.isLt
  have edges (i : Fin 7) : Accept (rightFrameAt (8+i.val))
      (word (8+i.val)++(x i.val::T i.val))
      (word (9+i.val)++(x (i.val+1)::T (i.val+1))) := by
    have hn : R (9+i.val)=x (i.val+1)::T (i.val+1) := by
      simpa only [show 8+(i.val+1)=9+i.val by omega]
        using rows (i.val+1) (by omega)
    simpa only [rows i.val (by omega),hn] using h i.val (by omega)
  change x 0 ∈ headSupport
  apply scalar_head_support x c
  · intro i hi
    exact (actual_source_bounds ⟨i,hi⟩ (x i) (T i) _ (sourceEdge ⟨i,hi⟩)).1
  · intro i hi
    exact (actual_source_bounds ⟨i,hi⟩ (x i) (T i) _ (sourceEdge ⟨i,hi⟩)).2
  · intro i hi
    by_cases hsmall : i<7
    · exact actual_scalar_prefix ⟨i,hsmall⟩ (x i) (x (i+1))
        (T i) (T (i+1)) (edges ⟨i,hsmall⟩)
    · have hi7 : i=7 := by omega
      subst i
      exact actual_final_prefix (x 7) (x 8) (T 7) (R 16) (sourceEdge (7 : Fin 8))

#print axioms scalar_head_support
#print axioms actual_head_support

end NeutralNineCap.EightBulkShiftOneHeadSupport
