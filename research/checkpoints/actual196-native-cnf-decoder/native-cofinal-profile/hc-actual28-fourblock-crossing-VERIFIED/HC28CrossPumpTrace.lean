import HCActualCofinalCrossing
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Synchronized literal paired walks for two original Link steps.
    The intermediate stream is exactly shared at every column. -/
abbrev CrossCarry := Fin 45 × Fin 45
def crossRowNode (i : Fin 45) : MixedNode 1 1 := (i,0,0)
def CrossTrace (s : CrossCarry) (xs ys zs : List Nat) : Prop :=
  MixedTrace rowOnly rowOnly (crossRowNode s.1) xs ys ∧
    MixedTrace rowOnly rowOnly (crossRowNode s.2) ys zs
def CrossArc (s t : CrossCarry) (q o z : Nat) : Prop :=
  MixedArc rowOnly rowOnly (crossRowNode s.1) (crossRowNode t.1) q o ∧
    MixedArc rowOnly rowOnly (crossRowNode s.2) (crossRowNode t.2) o z

theorem cross_trace_start : CrossTrace (0,0) [] [] [] :=
  ⟨mixed_trace_start rowOnly rowOnly,mixed_trace_start rowOnly rowOnly⟩
theorem cross_trace_more {s t : CrossCarry} {xs ys zs : List Nat} {q o z : Nat}
    (h : CrossTrace s xs ys zs) (ha : CrossArc s t q o z) :
    CrossTrace t (xs++[q]) (ys++[o]) (zs++[z]) :=
  ⟨mixed_trace_more rowOnly rowOnly h.1 ha.1,mixed_trace_more rowOnly rowOnly h.2 ha.2⟩

theorem gc28pre0 : CrossArc (0,0) (12,39) 6 13 4 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28pre1 : CrossArc (12,39) (34,35) 14 9 4 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28pre2 : CrossArc (34,35) (34,24) 14 10 1 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28pre3 : CrossArc (34,24) (34,16) 10 2 3 := by unfold CrossArc MixedArc; decide +kernel

/-- Four distinct literal two-letter return blocks, checked against
    the original source/intermediate/output paired row tables.
    Each final-output block is [3,3], [5,5], [7,7] or [9,9]. -/
def gc28Port (b : Fin 4) : CrossCarry := (34,⟨24+2*b.val,by have := b.isLt; omega⟩)
theorem gc28loop0 : ∀ b : Fin 4,
    CrossArc (34,16) (gc28Port b) (14+b.val) (10+2*b.val) (3+2*b.val) := by
  unfold CrossArc MixedArc
  decide +kernel
theorem gc28loop1 : ∀ b : Fin 4,
    CrossArc (gc28Port b) (34,16) 10 2 (3+2*b.val) := by
  unfold CrossArc MixedArc
  decide +kernel

theorem gc28post0 : CrossArc (34,16) (34,28) 16 14 7 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28post1 : CrossArc (34,28) (34,18) 11 4 9 := by unfold CrossArc MixedArc; decide +kernel
theorem gc28post2 : CrossArc (34,18) (34,40) 16 14 9 := by unfold CrossArc MixedArc; decide +kernel

def gc28Body : List (Fin 4) → List Nat
  | [] => []
  | b::bs => [14+b.val,10]++gc28Body bs
def gc28Mid : List (Fin 4) → List Nat
  | [] => []
  | b::bs => [10+2*b.val,2]++gc28Mid bs
def gc28Out : List (Fin 4) → List Nat
  | [] => []
  | b::bs => [3+2*b.val,3+2*b.val]++gc28Out bs

theorem gc28body_trace (bs : List (Fin 4)) {xs ys zs : List Nat}
    (h : CrossTrace (34,16) xs ys zs) :
    CrossTrace (34,16) (xs++gc28Body bs) (ys++gc28Mid bs) (zs++gc28Out bs) := by
  induction bs generalizing xs ys zs with
  | nil => simpa only [gc28Body,gc28Mid,gc28Out,List.append_nil] using h
  | cons b bs ih =>
    have hh := cross_trace_more (cross_trace_more h (gc28loop0 b)) (gc28loop1 b)
    simpa only [gc28Body,gc28Mid,gc28Out,List.append_assoc,List.cons_append,List.nil_append] using ih hh

def gc28Prefix (bs : List (Fin 4)) : List Nat := [6,14,14,10]++gc28Body bs
def gc28Swapped (bs : List (Fin 4)) : Word := ⟨gc28Prefix bs++[16,11,16],slotCenter 8⟩
def gc28Unswapped (bs : List (Fin 4)) : Word := ⟨gc28Prefix bs++[11,16,16],slotCenter 8⟩
def gc28Intermediate (bs : List (Fin 4)) : Word := ⟨([13,9,10,2]++gc28Mid bs)++[14,4,14],slotCenter 6⟩
def gc28Final (bs : List (Fin 4)) : Word := ⟨(([4,4,1,3]++gc28Out bs)++[7,9,9])++[6],none⟩

theorem gc28trace (bs : List (Fin 4)) :
    CrossTrace (34,40) (gc28Swapped bs).pairs (gc28Intermediate bs).pairs
      (([4,4,1,3]++gc28Out bs)++[7,9,9]) := by
  have t0 := cross_trace_more cross_trace_start gc28pre0
  have t1 := cross_trace_more t0 gc28pre1
  have t2 := cross_trace_more t1 gc28pre2
  have t3 := cross_trace_more t2 gc28pre3
  have t4 := gc28body_trace bs t3
  have t5 := cross_trace_more t4 gc28post0
  have t6 := cross_trace_more t5 gc28post1
  have t7 := cross_trace_more t6 gc28post2
  simpa only [gc28Swapped,gc28Prefix,gc28Intermediate,List.nil_append,List.append_assoc,List.cons_append] using t7

def gc28Row1 : FinishRow := ⟨none,6⟩
def gc28Row2 : FinishRow := ⟨some 6,0⟩
theorem gc28Finish1 : gc28Row1∈finishRows 34 8 := by decide +kernel
theorem gc28Finish2 : gc28Row2∈finishRows 40 6 := by decide +kernel

/-- Original native paired trace plus its literal terminal row
    yields an exact original Link. Both row observers are trivial. -/
theorem cross_literal_finish {a : MixedNode 1 1} {xs ys : List Nat}
    (h : MixedTrace rowOnly rowOnly a xs ys) (z : Fin 11) (row : FinishRow)
    (hr : row∈finishRows a.1.val z.val) :
    Link ⟨xs,slotCenter z.val⟩ ⟨ys++row.extra.toList,slotCenter row.slot⟩ := by
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound a.1.val z.val a.1.isLt z.isLt row hr
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly h.1 s hsv _ _ (Walk.stop s (slotCenter z.val) ht)
  refine (link_iff _ _).2 ⟨k,hk,?_⟩
  rw [hExtra,hCenter]
  simpa only [List.append_nil] using hw

/-- Arbitrary four-way block sequence gives genuinely composable
    original literal two-step Links. -/
theorem gc28literal_links (bs : List (Fin 4)) :
    Link (gc28Swapped bs) (gc28Intermediate bs) ∧
      Link (gc28Intermediate bs) (gc28Final bs) := by
  have h := gc28trace bs
  constructor
  · have hl := cross_literal_finish h.1 (8 : Fin 11) gc28Row1 gc28Finish1
    simpa only [gc28Swapped,gc28Intermediate,gc28Row1,Option.toList,List.append_nil] using hl
  · have hl := cross_literal_finish h.2 (6 : Fin 11) gc28Row2 gc28Finish2
    simpa only [gc28Intermediate,gc28Final,gc28Row2,Option.toList] using hl

#print axioms crossRowNode
#print axioms CrossTrace
#print axioms CrossArc
#print axioms cross_trace_start
#print axioms cross_trace_more
#print axioms gc28pre0
#print axioms gc28pre1
#print axioms gc28pre2
#print axioms gc28pre3
#print axioms gc28Port
#print axioms gc28loop0
#print axioms gc28loop1
#print axioms gc28post0
#print axioms gc28post1
#print axioms gc28post2
#print axioms gc28Body
#print axioms gc28Mid
#print axioms gc28Out
#print axioms gc28body_trace
#print axioms gc28Prefix
#print axioms gc28Swapped
#print axioms gc28Unswapped
#print axioms gc28Intermediate
#print axioms gc28Final
#print axioms gc28trace
#print axioms gc28Row1
#print axioms gc28Row2
#print axioms gc28Finish1
#print axioms gc28Finish2
#print axioms cross_literal_finish
#print axioms gc28literal_links
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
