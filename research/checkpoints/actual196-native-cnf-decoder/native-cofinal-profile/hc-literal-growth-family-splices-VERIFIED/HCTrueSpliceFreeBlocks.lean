import HCTrueSplice
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- These are exact original row states, with the trivial observer
    on both sides. Every block emits the same number of literal 9s. -/
def gcFree12 : MixedNode 1 1 := (12,0,0)
def gcFree34 : MixedNode 1 1 := (34,0,0)
def gcFree23 : MixedNode 1 1 := (23,0,0)
def gcFree1 : MixedNode 1 1 := (1,0,0)
theorem gcFreeEntry : MixedArc rowOnly rowOnly (mixedOrigin rowOnly rowOnly) gcFree12 4 9 := by unfold MixedArc; decide +kernel
theorem gcFreeShort : MixedArc rowOnly rowOnly gcFree12 gcFree12 9 9 := by unfold MixedArc; decide +kernel
theorem gcFreeLong0 : MixedArc rowOnly rowOnly gcFree12 gcFree34 14 9 := by unfold MixedArc; decide +kernel
theorem gcFreeLong1 : MixedArc rowOnly rowOnly gcFree34 gcFree23 14 9 := by unfold MixedArc; decide +kernel
theorem gcFreeLong2 : MixedArc rowOnly rowOnly gcFree23 gcFree1 4 9 := by unfold MixedArc; decide +kernel
theorem gcFreeLong3 : MixedArc rowOnly rowOnly gcFree1 gcFree12 4 9 := by unfold MixedArc; decide +kernel

def gcFreeBlock (b : Bool) : List Nat := if b then [14,14,4,4] else [9]
def gcFreeBody : List Bool → List Nat
  | [] => []
  | b::bs => gcFreeBlock b++gcFreeBody bs

theorem gcFree_block_trace {xs ys : List Nat}
    (h : MixedTrace rowOnly rowOnly gcFree12 xs ys) (b : Bool) :
    MixedTrace rowOnly rowOnly gcFree12 (xs++gcFreeBlock b)
      (ys++List.replicate (gcFreeBlock b).length 9) := by
  cases b
  · simpa only [gcFreeBlock,Bool.false_eq_true,if_false] using mixed_trace_more rowOnly rowOnly h gcFreeShort
  · have t0 := mixed_trace_more rowOnly rowOnly h gcFreeLong0
    have t1 := mixed_trace_more rowOnly rowOnly t0 gcFreeLong1
    have t2 := mixed_trace_more rowOnly rowOnly t1 gcFreeLong2
    have t3 := mixed_trace_more rowOnly rowOnly t2 gcFreeLong3
    simpa only [gcFreeBlock,if_true,List.append_assoc,List.cons_append,List.nil_append] using t3

/-- Arbitrary finite concatenation of two independent exact literal
    return blocks, no bounded family enumeration. -/
theorem gcFree_body_trace (bs : List Bool) {xs ys : List Nat}
    (h : MixedTrace rowOnly rowOnly gcFree12 xs ys) :
    MixedTrace rowOnly rowOnly gcFree12 (xs++gcFreeBody bs)
      (ys++List.replicate (gcFreeBody bs).length 9) := by
  induction bs generalizing xs ys with
  | nil => simpa only [gcFreeBody,List.length_nil,List.replicate_zero,List.append_nil] using h
  | cons b bs ih =>
    have hb := gcFree_block_trace h b
    have ht := ih hb
    simpa only [gcFreeBody,List.length_append,repeat_add_exact,List.append_assoc] using ht

def gcFreeRow : FinishRow := ⟨none,6⟩
theorem gcFreeFinish8 : gcFreeRow∈finishRows gcFree34.1.val 8 := by decide +kernel
theorem gcFreeFinish3 : gcFreeRow∈finishRows gcFree23.1.val 3 := by decide +kernel

/-- Generic exact terminal realization, with literal input/output
    words, from the original row trace and finish gate. -/
theorem gcFree_finish {a : MixedNode 1 1} {xs ys : List Nat}
    (h : MixedTrace rowOnly rowOnly a xs ys)
    (z : Fin 11) (hr : gcFreeRow∈finishRows a.1.val z.val) :
    Link ⟨xs,slotCenter z.val⟩ ⟨ys,slotCenter 6⟩ := by
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound a.1.val z.val a.1.isLt z.isLt gcFreeRow hr
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly h.1 s hsv _ _ (Walk.stop s (slotCenter z.val) ht)
  refine (link_iff _ _).2 ⟨k,hk,?_⟩
  rw [←hExtra,←hCenter] at hw
  simpa only [gcFreeRow,Option.toList,List.append_nil] using hw

def gcFreeSource8 (bs : List Bool) : Word :=
  ⟨([4]++gcFreeBody bs)++[14],slotCenter 8⟩
def gcFreeSource3 (bs : List Bool) : Word :=
  ⟨([4]++gcFreeBody bs)++[14,14],slotCenter 3⟩

theorem gcFreeTarget8 (bs : List Bool) :
    Link (gcFreeSource8 bs) (gc0U (gcFreeBody bs).length) := by
  have t0 := mixed_trace_more rowOnly rowOnly (mixed_trace_start rowOnly rowOnly) gcFreeEntry
  have t1 := gcFree_body_trace bs t0
  have t2 := mixed_trace_more rowOnly rowOnly t1 gcFreeLong0
  have hl := gcFree_finish t2 (8 : Fin 11) gcFreeFinish8
  have he : ([9]++List.replicate (gcFreeBody bs).length 9)++[9]=
      [9,9]++List.replicate (gcFreeBody bs).length 9 := by
    change (List.replicate 1 9++List.replicate (gcFreeBody bs).length 9)++List.replicate 1 9=
      List.replicate 2 9++List.replicate (gcFreeBody bs).length 9
    rw [←repeat_add_exact,←repeat_add_exact,←repeat_add_exact]
    congr 1
    omega
  simpa only [gcFreeSource8,gc0U,List.nil_append,List.append_nil,he] using hl

theorem gcFreeTarget3 (bs : List Bool) :
    Link (gcFreeSource3 bs) (gc0U ((gcFreeBody bs).length+1)) := by
  have t0 := mixed_trace_more rowOnly rowOnly (mixed_trace_start rowOnly rowOnly) gcFreeEntry
  have t1 := gcFree_body_trace bs t0
  have t2 := mixed_trace_more rowOnly rowOnly t1 gcFreeLong0
  have t3 := mixed_trace_more rowOnly rowOnly t2 gcFreeLong1
  have hl := gcFree_finish t3 (3 : Fin 11) gcFreeFinish3
  have he : (([9]++List.replicate (gcFreeBody bs).length 9)++[9])++[9]=
      [9,9]++List.replicate ((gcFreeBody bs).length+1) 9 := by
    change ((List.replicate 1 9++List.replicate (gcFreeBody bs).length 9)++List.replicate 1 9)++
      List.replicate 1 9=List.replicate 2 9++List.replicate ((gcFreeBody bs).length+1) 9
    rw [←repeat_add_exact,←repeat_add_exact,←repeat_add_exact,←repeat_add_exact]
    congr 1
    omega
  change Link ⟨(([4]++gcFreeBody bs)++[14])++[14],slotCenter 3⟩
    ⟨(([9]++List.replicate (gcFreeBody bs).length 9)++[9])++[9],slotCenter 6⟩ at hl
  rw [he] at hl
  simpa only [gcFreeSource3,gc0U,List.append_nil,List.append_assoc,List.cons_append] using hl

/-- Original rejection of two infinite regular literal families
    with an arbitrary binary block sequence, via genuine three-step
    original Link splices. No factoring or observer-state assumption. -/
theorem gcFreeSource_reject (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) (bs : List Bool) :
    ¬M.accepts (gcFreeSource8 bs) ∧ ¬M.accepts (gcFreeSource3 bs) := by
  have hclosed := (image_inclusion M).2 ⟨hc,hs⟩
  constructor
  · intro ha
    exact gcTrueSource_reject M hc hsafe hs _ (hclosed _ ((exact_image M _).2 (Or.inr ⟨_,ha,gcFreeTarget8 bs⟩)))
  · intro ha
    exact gcTrueSource_reject M hc hsafe hs _ (hclosed _ ((exact_image M _).2 (Or.inr ⟨_,ha,gcFreeTarget3 bs⟩)))

#print axioms gcFree12
#print axioms gcFree34
#print axioms gcFree23
#print axioms gcFree1
#print axioms gcFreeEntry
#print axioms gcFreeShort
#print axioms gcFreeLong0
#print axioms gcFreeLong1
#print axioms gcFreeLong2
#print axioms gcFreeLong3
#print axioms gcFreeBlock
#print axioms gcFreeBody
#print axioms gcFree_block_trace
#print axioms gcFree_body_trace
#print axioms gcFreeRow
#print axioms gcFreeFinish8
#print axioms gcFreeFinish3
#print axioms gcFree_finish
#print axioms gcFreeSource8
#print axioms gcFreeSource3
#print axioms gcFreeTarget8
#print axioms gcFreeTarget3
#print axioms gcFreeSource_reject
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
