import HC28TerminalOrbit
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Same literal last input/mid/output coefficients as the earlier
    prefix and all loop bodies, but the last second-row carry is4
    rather than16. Terminal-dependent original trace alternatives,
    not a change to any complete original Link. -/
theorem gc28AltPre3 : CrossArc (34,24) (34,4) 10 2 3 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28AltLoop1 : ∀ b : Fin 4,
    CrossArc (gc28Port b) (34,4) 10 2 (3+2*b.val) := by
  unfold CrossArc MixedArc
  decide +kernel

theorem gc28Alt_body_trace (bs : List (Fin 4)) {xs ys zs : List Nat}
    (h : CrossTrace (34,16) xs ys zs) (halt : CrossTrace (34,4) xs ys zs) :
    CrossTrace (34,4) (xs++gc28Body bs) (ys++gc28Mid bs) (zs++gc28Out bs) := by
  induction bs generalizing xs ys zs with
  | nil => simpa only [gc28Body,gc28Mid,gc28Out,List.append_nil] using halt
  | cons b bs ih =>
    have t0 := cross_trace_more h (gc28loop0 b)
    have t1 := cross_trace_more t0 (gc28loop1 b)
    have t2 := cross_trace_more t0 (gc28AltLoop1 b)
    simpa only [gc28Body,gc28Mid,gc28Out,List.append_assoc,List.cons_append,List.nil_append] using ih t1 t2

theorem gc28AltPrefix_trace (bs : List (Fin 4)) :
    CrossTrace (34,4) (gc28Prefix bs) ([13,9,10,2]++gc28Mid bs) ([4,4,1,3]++gc28Out bs) := by
  have t0 := cross_trace_more cross_trace_start gc28pre0
  have t1 := cross_trace_more t0 gc28pre1
  have t2 := cross_trace_more t1 gc28pre2
  have t3 := cross_trace_more t2 gc28pre3
  have t4 := cross_trace_more t2 gc28AltPre3
  simpa only [gc28Prefix,List.nil_append,List.append_assoc,List.cons_append] using gc28Alt_body_trace bs t3 t4

inductive GC28AltTerminal
  | bareEven
  | suffix11

def gc28AltIn : GC28AltTerminal → List Nat
  | .bareEven => []
  | .suffix11 => [11]
def gc28AltMid : GC28AltTerminal → List Nat
  | .bareEven => []
  | .suffix11 => [4]
def gc28AltOut : GC28AltTerminal → List Nat
  | .bareEven => []
  | .suffix11 => [6]
def gc28AltCarry : GC28AltTerminal → CrossCarry
  | .bareEven => (34,4)
  | .suffix11 => (34,18)
def gc28AltSlot : GC28AltTerminal → Fin 11
  | .bareEven => 0
  | .suffix11 => 8
def gc28AltMidSlot : GC28AltTerminal → Fin 11
  | .bareEven => 0
  | .suffix11 => 6
def gc28AltRow1 : GC28AltTerminal → FinishRow
  | .bareEven => ⟨none,0⟩
  | .suffix11 => ⟨none,6⟩
def gc28AltRow2 : GC28AltTerminal → FinishRow
  | .bareEven => ⟨none,3⟩
  | .suffix11 => ⟨some 5,0⟩

theorem gc28AltArc11 : CrossArc (34,4) (34,18) 11 4 6 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28AltFinish1 (k : GC28AltTerminal) :
    gc28AltRow1 k∈finishRows (gc28AltCarry k).1.val (gc28AltSlot k).val := by cases k <;> decide +kernel
theorem gc28AltFinish2 (k : GC28AltTerminal) :
    gc28AltRow2 k∈finishRows (gc28AltCarry k).2.val (gc28AltMidSlot k).val := by cases k <;> decide +kernel

def gc28AltSource (k : GC28AltTerminal) (bs : List (Fin 4)) : Word :=
  ⟨gc28Prefix bs++gc28AltIn k,slotCenter (gc28AltSlot k).val⟩
def gc28AltIntermediate (k : GC28AltTerminal) (bs : List (Fin 4)) : Word :=
  ⟨([13,9,10,2]++gc28Mid bs)++gc28AltMid k,slotCenter (gc28AltMidSlot k).val⟩
def gc28AltFinal (k : GC28AltTerminal) (bs : List (Fin 4)) : Word :=
  ⟨(([4,4,1,3]++gc28Out bs)++gc28AltOut k)++(gc28AltRow2 k).extra.toList,
    slotCenter (gc28AltRow2 k).slot⟩

theorem gc28AltTrace (k : GC28AltTerminal) (bs : List (Fin 4)) :
    CrossTrace (gc28AltCarry k) (gc28AltSource k bs).pairs (gc28AltIntermediate k bs).pairs
      (([4,4,1,3]++gc28Out bs)++gc28AltOut k) := by
  have ht := gc28AltPrefix_trace bs
  cases k
  · simpa only [gc28AltCarry,gc28AltSource,gc28AltIntermediate,gc28AltIn,gc28AltMid,gc28AltOut,List.append_nil] using ht
  · exact cross_trace_more ht gc28AltArc11

theorem gc28AltLinks (k : GC28AltTerminal) (bs : List (Fin 4)) :
    Link (gc28AltSource k bs) (gc28AltIntermediate k bs) ∧
      Link (gc28AltIntermediate k bs) (gc28AltFinal k bs) := by
  have ht := gc28AltTrace k bs
  constructor
  · have hl := cross_literal_finish ht.1 (gc28AltSlot k) (gc28AltRow1 k) (gc28AltFinish1 k)
    cases k <;> simpa only [gc28AltSource,gc28AltIntermediate,gc28AltSlot,gc28AltRow1,gc28AltMidSlot,
      Option.toList,List.append_nil] using hl
  · exact cross_literal_finish ht.2 (gc28AltMidSlot k) (gc28AltRow2 k) (gc28AltFinish2 k)

theorem gc28Alt_tail_low (k : GC28AltTerminal) :
    ∀ q∈gc28AltOut k++(gc28AltRow2 k).extra.toList, q<10 := by
  cases k <;> simp [gc28AltOut,gc28AltRow2] <;> omega

theorem gc28Alt_final_unsafe (k : GC28AltTerminal) (bs : List (Fin 4)) :
    ¬safeMonitor.accepts (gc28AltFinal k bs) := by
  have hrun : safeMonitor.run safeMonitor.start (gc28AltFinal k bs).pairs=1 := by
    change safeMonitor.run (safeMonitor.step safeMonitor.start 4)
      ((([4,1,3]++gc28Out bs)++gc28AltOut k)++(gc28AltRow2 k).extra.toList)=1
    rw [show safeMonitor.step safeMonitor.start 4=1 by decide +kernel]
    apply gc28_low_run
    intro q hq
    simp only [List.append_assoc,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with (rfl|rfl|rfl)|h|h|h
    · decide
    · decide
    · decide
    · exact gc28Out_low bs q h
    · exact gc28Alt_tail_low k q (List.mem_append_left _ h)
    · exact gc28Alt_tail_low k q (List.mem_append_right _ h)
  intro ha
  change safeMonitor.final (safeMonitor.run safeMonitor.start (gc28AltFinal k bs).pairs)
    (slotCenter (gc28AltRow2 k).slot)=true at ha
  rw [hrun] at ha
  cases k <;> exact Bool.false_ne_true ha

theorem gc28Alt_rejected (M : DFA J) (hc : Closed M) (hsafe : Safe M)
    (hs : M.accepts ⟨[7],some 18⟩) (k : GC28AltTerminal) (bs : List (Fin 4)) :
    ¬M.accepts (gc28AltSource k bs) := by
  intro ha
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hb := hi _ ((exact_image M _).2 (Or.inr ⟨_,ha,(gc28AltLinks k bs).1⟩))
  have hd := (exact_image M _).2 (Or.inr ⟨_,hb,(gc28AltLinks k bs).2⟩)
  have hs' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  exact gc28Alt_final_unsafe k bs ((image_safe_iff M).1 hs' _ hd)

/-- Strengthened state constraints: the entire orbit rejects even
    terminal (none) outright and suffix11 center14. -/
theorem gc28BlockOrbit_reject_even (M : DFA J) (hc : Closed M) (hsafe : Safe M)
    (hs : M.accepts ⟨[7],some 18⟩) {s : Fin J} (hmem : gc28BlockOrbit M s) :
    M.final s none=false := by
  obtain ⟨bs,he⟩ := hmem
  cases hf : M.final s none
  · rfl
  · apply False.elim (gc28Alt_rejected M hc hsafe hs .bareEven bs ?_)
    change M.final (M.run M.start (gc28Prefix bs++[])) none=true
    rw [List.append_nil,he,hf]

theorem gc28BlockOrbit_reject_11 (M : DFA J) (hc : Closed M) (hsafe : Safe M)
    (hs : M.accepts ⟨[7],some 18⟩) {s : Fin J} (hmem : gc28BlockOrbit M s) :
    M.final (M.run s [11]) (some 14)=false := by
  obtain ⟨bs,he⟩ := hmem
  cases hf : M.final (M.run s [11]) (some 14)
  · rfl
  · apply False.elim (gc28Alt_rejected M hc hsafe hs .suffix11 bs ?_)
    change M.final (M.run M.start (gc28Prefix bs++[11])) (some 14)=true
    rw [DFA.run_append,he,hf]

theorem gc28Orbit_actual4_outside (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ¬gc28BlockOrbit M (M.run M.start [4]) := by
  intro hmem
  have hr := gc28BlockOrbit_reject_11 M hc hsafe hs hmem
  have ha := actual_accepts_every M hc hs 4
  rw [actual4_word] at ha
  change M.final (M.run M.start ([4]++[11])) (some 14)=true at ha
  rw [DFA.run_append,hr] at ha
  contradiction

#print axioms gc28AltPre3
#print axioms gc28AltLoop1
#print axioms gc28Alt_body_trace
#print axioms gc28AltPrefix_trace
#print axioms GC28AltTerminal
#print axioms gc28AltIn
#print axioms gc28AltMid
#print axioms gc28AltOut
#print axioms gc28AltCarry
#print axioms gc28AltSlot
#print axioms gc28AltMidSlot
#print axioms gc28AltRow1
#print axioms gc28AltRow2
#print axioms gc28AltArc11
#print axioms gc28AltFinish1
#print axioms gc28AltFinish2
#print axioms gc28AltSource
#print axioms gc28AltIntermediate
#print axioms gc28AltFinal
#print axioms gc28AltTrace
#print axioms gc28AltLinks
#print axioms gc28Alt_tail_low
#print axioms gc28Alt_final_unsafe
#print axioms gc28Alt_rejected
#print axioms gc28BlockOrbit_reject_even
#print axioms gc28BlockOrbit_reject_11
#print axioms gc28Orbit_actual4_outside
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
