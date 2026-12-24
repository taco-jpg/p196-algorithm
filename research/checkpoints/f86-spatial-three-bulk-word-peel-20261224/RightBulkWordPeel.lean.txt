import P196.N228SpatialThreeBulk.Rotation
import P196.PeriodicCapGluing.RightPeel
import P196.PeriodicCapReturn.SpatialThree

/-! Exact physical removal of one complete spatial-three bulk word.
The accepted general one-cell converse is reused with the actual reset exits.
Three successive cut changes return to the original spatial cut.
Every original684 edge, including683-to0, is preserved. -/
namespace PeriodicCapReturn.RightBulkWordPeel
open N76LiteralBridge PeriodicCapGluing N228SpatialThreeBulk
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem low_reset (t s : Nat) :
    (cell t s+N228SpatialThreeBulk.lowIn t s)/10=
      N228SpatialThreeBulk.lowIn t (s+1) := by
  have hb := cell_bound t s
  have hn := (actual_bulk_facts t s).2.1
  have hc := (actual_bulk_facts t s).2.2.1
  have he : N228SpatialThreeBulk.lowIn t (s+1)=cell t s/10 := by
    simp only [N228SpatialThreeBulk.lowIn,Nat.add_assoc,
      show 1+2=3 from rfl,cell_three]
  rw [he]
  omega

private theorem shift_word (t s : Nat) (R : List Nat) :
    word t s++(cell t s::R)=cell t s::(word t (s+1)++R) := by
  simp only [word,Nat.add_assoc,show 1+1=2 from rfl,
    show 1+2=3 from rfl,cell_three,List.cons_append,List.nil_append]

/-- The reverse normalization carry is the actual exit of the remaining
bulk-prefixed word. The full exterior acceptance guard is preserved. -/
theorem right_cell_peel (t s : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t s)
      (word t s++(cell t s::R))
      (word (t+1) s++(cell (t+1) s::Z))) :
    Accept (rightFrameAt t (s+1))
      (word t (s+1)++R) (word (t+1) (s+1)++Z) := by
  let f := tableFrame (t%76)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hR : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hh : exitCarry (word t (s+1)++R).reverse f.highIn=
      N228SpatialThreeBulk.highIn t (s+1) :=
    (tile t (s+1)).right_exit R _ hR hf.highIn
  have he : Accept
      (rightFrame f (N228SpatialThreeBulk.lowIn t s)
        (highDigit t (s+2)) (cell (t+1) (s+2)))
      (cell t s::(word t (s+1)++R))
      (cell (t+1) s::(word (t+1) (s+1)++Z)) := by
    simpa only [f,right_frame_formula,shift_word] using h
  have hb : lowDigit t s+
      (if f.highLeft0.length=0 then highDigit t s else highDigit t (s+2))=
      (if f.targetLeft.length=0 then cell (t+1) s else cell (t+1) (s+2)) := by
    simpa only [f] using boundary_coefficient t s
  have hp := PeriodicCapGluing.right_accept_peel f
    (word t (s+1)++R) (word (t+1) (s+1)++Z)
    (cell t s) (N228SpatialThreeBulk.lowIn t (s+1))
    (N228SpatialThreeBulk.lowIn t s) (N228SpatialThreeBulk.highIn t (s+1))
    (lowDigit t s) (highDigit t s) (highDigit t (s+2))
    (cell (t+1) s) (cell (t+1) (s+2))
    hf.highSum hf.targetSum (low_reset t s) rfl hh rfl hb he
  simpa only [f,right_frame_formula,Nat.add_assoc,show 1+2=3 from rfl,
    highDigit_three,cell_three] using hp

private theorem word_three (t s : Nat) : word t (s+3)=word t s := by
  have h1 : s+3+1=(s+1)+3 := by omega
  have h2 : s+3+2=(s+2)+3 := by omega
  simp only [word,h1,h2,cell_three]

private theorem frame_three (t s : Nat) : rightFrameAt t (s+3)=rightFrameAt t s := by
  have hl : N228SpatialThreeBulk.lowIn t (s+3)=N228SpatialThreeBulk.lowIn t s := by
    simp only [N228SpatialThreeBulk.lowIn,
      show s+3+2=(s+2)+3 from by omega,cell_three]
  have hh : highDigit t (s+3+2)=highDigit t (s+2) := by
    rw [show s+3+2=(s+2)+3 from by omega,highDigit_three]
  have hc : cell (t+1) (s+3+2)=cell (t+1) (s+2) := by
    rw [show s+3+2=(s+2)+3 from by omega,cell_three]
  simp only [right_frame_formula,hl,hh,hc]

/-- Removing the first complete free bulk word shifts the cut three times,
so the final edge has the same actual frame and prescribed bulk as before. -/
theorem right_word_peel (t s : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t s)
      (word t s++(word t s++R))
      (word (t+1) s++(word (t+1) s++Z))) :
    Accept (rightFrameAt t s) (word t s++R) (word (t+1) s++Z) := by
  have h0 : Accept (rightFrameAt t s)
      (word t s++(cell t s::cell t (s+1)::cell t (s+2)::R))
      (word (t+1) s++(cell (t+1) s::cell (t+1) (s+1)::cell (t+1) (s+2)::Z)) := by
    simpa only [word,List.cons_append,List.nil_append] using h
  have h1 := right_cell_peel t s
    (cell t (s+1)::cell t (s+2)::R)
    (cell (t+1) (s+1)::cell (t+1) (s+2)::Z) h0
  have h2 := right_cell_peel t (s+1)
    (cell t (s+2)::R) (cell (t+1) (s+2)::Z) h1
  have h2' : Accept (rightFrameAt t (s+2))
      (word t (s+2)++(cell t (s+2)::R))
      (word (t+1) (s+2)++(cell (t+1) (s+2)::Z)) := by
    simpa only [Nat.add_assoc,show 1+1=2 from rfl] using h2
  have h3 := right_cell_peel t (s+2) R Z h2'
  simpa only [Nat.add_assoc,show 2+1=3 from rfl,frame_three,word_three] using h3

def BulkWordPrefix684 (s : Nat) (R : Nat → List Nat) : Prop :=
  ∀ t, t<684 → (R t).take 3=word t s

def peelWord (R : Nat → List Nat) (t : Nat) : List Nat := (R t).drop 3

private theorem prefix_form (s : Nat) (R : Nat → List Nat)
    (hprefix : BulkWordPrefix684 s R) (t : Nat) (ht : t<684) :
    R t=word t s++peelWord R t := by
  have he := (List.take_append_drop 3 (R t)).symm
  rw [hprefix t ht] at he
  exact he

/-- The successor prefix at the true closing edge is transported by the
already proved prescribed-word periodicity, never by identifying cap rows. -/
theorem right_caps_peel_word684 (s : Nat) (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t s) R)
    (hprefix : BulkWordPrefix684 s R) :
    RightCaps 684 (fun t=>tile t s) (peelWord R) := by
  intro t ht
  have hcur := prefix_form s R hprefix t ht
  have hn := prefix_form s R hprefix ((t+1)%684) (Nat.mod_lt _ (by decide))
  have hw : word ((t+1)%684) s=word (t+1) s :=
    N228SpatialThreeLongReturn.word_mod_laps (t+1) 3 s
  rw [hw] at hn
  have he := h t ht
  change Accept (rightFrameAt t s) (word t s++R t)
    (word (t+1) s++R ((t+1)%684)) at he
  rw [hcur,hn] at he
  exact right_word_peel t s (peelWord R t) (peelWord R ((t+1)%684)) he

theorem peel_word_length684 (s : Nat) (R : Nat → List Nat)
    (hprefix : BulkWordPrefix684 s R) (t : Nat) (ht : t<684) :
    (peelWord R t).length+3=(R t).length := by
  have he := congrArg List.length (prefix_form s R hprefix t ht)
  simp only [List.length_append, show (word t s).length = 3 from rfl] at he
  omega

#print axioms right_cell_peel
#print axioms right_word_peel
#print axioms right_caps_peel_word684
#print axioms peel_word_length684
end PeriodicCapReturn.RightBulkWordPeel
