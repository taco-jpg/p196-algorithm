import HC28CrossPumpReturn
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Exact additional terminal exits at the same physical four-block
    returning carry. All four produce literal final bad columns. -/
inductive GC28Terminal
  | bare
  | tail15
  | tail14
  | tail16

def gc28TermIn : GC28Terminal → List Nat
  | .bare => []
  | .tail15 => [15]
  | .tail14 => [14]
  | .tail16 => [16]
def gc28TermMid : GC28Terminal → List Nat
  | .bare => []
  | .tail15 => [12]
  | .tail14 => [10]
  | .tail16 => [14]
def gc28TermOut : GC28Terminal → List Nat
  | .bare => []
  | .tail15 => [5]
  | .tail14 => [3]
  | .tail16 => [7]
def gc28TermCarry : GC28Terminal → CrossCarry
  | .bare => (34,16)
  | .tail15 => (34,38)
  | .tail14 => (34,36)
  | .tail16 => (34,40)
def gc28TermSlot : GC28Terminal → Fin 11
  | .tail15 => 9
  | _ => 8
def gc28TermRow1 : GC28Terminal → FinishRow
  | .tail15 => ⟨none,8⟩
  | _ => ⟨none,6⟩
def gc28TermRow2 : GC28Terminal → FinishRow
  | .bare => ⟨some 3,0⟩
  | .tail15 => ⟨some 8,0⟩
  | .tail14 => ⟨some 2,0⟩
  | .tail16 => ⟨some 6,0⟩
def gc28TermMidSlot : GC28Terminal → Fin 11
  | .tail15 => 8
  | _ => 6

theorem gc28TerminalArc15 : CrossArc (34,16) (34,38) 15 12 5 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28TerminalArc14 : CrossArc (34,16) (34,36) 14 10 3 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28TerminalArc16 : CrossArc (34,16) (34,40) 16 14 7 := by unfold CrossArc MixedArc; decide +kernel

theorem gc28Terminal_finish1 (k : GC28Terminal) :
    gc28TermRow1 k∈finishRows (gc28TermCarry k).1.val (gc28TermSlot k).val := by
  cases k <;> decide +kernel
theorem gc28Terminal_finish2 (k : GC28Terminal) :
    gc28TermRow2 k∈finishRows (gc28TermCarry k).2.val (gc28TermMidSlot k).val := by
  cases k <;> decide +kernel

theorem gc28Prefix_trace (bs : List (Fin 4)) :
    CrossTrace (34,16) (gc28Prefix bs) ([13,9,10,2]++gc28Mid bs) ([4,4,1,3]++gc28Out bs) := by
  have t0 := cross_trace_more cross_trace_start gc28pre0
  have t1 := cross_trace_more t0 gc28pre1
  have t2 := cross_trace_more t1 gc28pre2
  have t3 := cross_trace_more t2 gc28pre3
  simpa only [gc28Prefix,List.nil_append,List.append_assoc,List.cons_append] using gc28body_trace bs t3

def gc28TerminalSource (k : GC28Terminal) (bs : List (Fin 4)) : Word :=
  ⟨gc28Prefix bs++gc28TermIn k,slotCenter (gc28TermSlot k).val⟩
def gc28TerminalMid (k : GC28Terminal) (bs : List (Fin 4)) : Word :=
  ⟨([13,9,10,2]++gc28Mid bs)++gc28TermMid k,slotCenter (gc28TermMidSlot k).val⟩
def gc28TerminalFinal (k : GC28Terminal) (bs : List (Fin 4)) : Word :=
  ⟨(([4,4,1,3]++gc28Out bs)++gc28TermOut k)++(gc28TermRow2 k).extra.toList,none⟩

theorem gc28Terminal_trace (k : GC28Terminal) (bs : List (Fin 4)) :
    CrossTrace (gc28TermCarry k) (gc28TerminalSource k bs).pairs (gc28TerminalMid k bs).pairs
      (([4,4,1,3]++gc28Out bs)++gc28TermOut k) := by
  have ht := gc28Prefix_trace bs
  cases k
  · simpa only [gc28TermCarry,gc28TerminalSource,gc28TerminalMid,gc28TermIn,gc28TermMid,gc28TermOut,List.append_nil] using ht
  · exact cross_trace_more ht gc28TerminalArc15
  · exact cross_trace_more ht gc28TerminalArc14
  · exact cross_trace_more ht gc28TerminalArc16

theorem gc28Terminal_links (k : GC28Terminal) (bs : List (Fin 4)) :
    Link (gc28TerminalSource k bs) (gc28TerminalMid k bs) ∧
      Link (gc28TerminalMid k bs) (gc28TerminalFinal k bs) := by
  have ht := gc28Terminal_trace k bs
  constructor
  · have hl := cross_literal_finish ht.1 (gc28TermSlot k) (gc28TermRow1 k) (gc28Terminal_finish1 k)
    cases k <;> simpa only [gc28TerminalSource,gc28TerminalMid,gc28TermSlot,gc28TermRow1,gc28TermMidSlot,
      Option.toList,List.append_nil] using hl
  · have hl := cross_literal_finish ht.2 (gc28TermMidSlot k) (gc28TermRow2 k) (gc28Terminal_finish2 k)
    cases k <;> exact hl

theorem gc28Terminal_tail_low (k : GC28Terminal) :
    ∀ q∈gc28TermOut k++(gc28TermRow2 k).extra.toList, q<10 := by
  cases k <;> simp [gc28TermOut,gc28TermRow2] <;> omega

theorem gc28Terminal_final_unsafe (k : GC28Terminal) (bs : List (Fin 4)) :
    ¬safeMonitor.accepts (gc28TerminalFinal k bs) := by
  have hrun : safeMonitor.run safeMonitor.start (gc28TerminalFinal k bs).pairs=1 := by
    change safeMonitor.run (safeMonitor.step safeMonitor.start 4)
      ((([4,1,3]++gc28Out bs)++gc28TermOut k)++(gc28TermRow2 k).extra.toList)=1
    rw [show safeMonitor.step safeMonitor.start 4=1 by decide +kernel]
    apply gc28_low_run
    intro q hq
    simp only [List.append_assoc,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with (rfl|rfl|rfl)|h|h|h
    · decide
    · decide
    · decide
    · exact gc28Out_low bs q h
    · exact gc28Terminal_tail_low k q (List.mem_append_left _ h)
    · exact gc28Terminal_tail_low k q (List.mem_append_right _ h)
  intro ha
  change safeMonitor.final (safeMonitor.run safeMonitor.start (gc28TerminalFinal k bs).pairs) none=true at ha
  rw [hrun] at ha
  exact Bool.false_ne_true ha

theorem gc28Terminal_rejected (M : DFA J) (hc : Closed M) (hsafe : Safe M)
    (hs : M.accepts ⟨[7],some 18⟩) (k : GC28Terminal) (bs : List (Fin 4)) :
    ¬M.accepts (gc28TerminalSource k bs) := by
  intro ha
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hb := hi _ ((exact_image M _).2 (Or.inr ⟨_,ha,(gc28Terminal_links k bs).1⟩))
  have hd := (exact_image M _).2 (Or.inr ⟨_,hb,(gc28Terminal_links k bs).2⟩)
  have hs' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  exact gc28Terminal_final_unsafe k bs ((image_safe_iff M).1 hs' _ hd)

#print axioms GC28Terminal
#print axioms gc28TermIn
#print axioms gc28TermMid
#print axioms gc28TermOut
#print axioms gc28TermCarry
#print axioms gc28TermSlot
#print axioms gc28TermRow1
#print axioms gc28TermRow2
#print axioms gc28TermMidSlot
#print axioms gc28TerminalArc15
#print axioms gc28TerminalArc14
#print axioms gc28TerminalArc16
#print axioms gc28Terminal_finish1
#print axioms gc28Terminal_finish2
#print axioms gc28Prefix_trace
#print axioms gc28TerminalSource
#print axioms gc28TerminalMid
#print axioms gc28TerminalFinal
#print axioms gc28Terminal_trace
#print axioms gc28Terminal_links
#print axioms gc28Terminal_tail_low
#print axioms gc28Terminal_final_unsafe
#print axioms gc28Terminal_rejected
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
