import HCFreeBlockOrbit
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- At the original returning carry anchor12, source center14
    finishes with target center8 and no extra pair. Thus the entire
    free-block family, without a suffix, has an actual successor
    all of whose literal pair coefficients are nine. -/
def gcAnchorBadRow : FinishRow := ⟨none,5⟩
theorem gcAnchorBadFinish : gcAnchorBadRow∈finishRows gcFree12.1.val 8 := by decide +kernel

def gcAnchorBadSource (bs : List Bool) : Word :=
  ⟨[4]++gcFreeBody bs,slotCenter 8⟩
def gcAnchorBadTarget (bs : List Bool) : Word :=
  ⟨List.replicate ((gcFreeBody bs).length+1) 9,slotCenter 5⟩

theorem gcAnchorBadLink (bs : List Bool) :
    Link (gcAnchorBadSource bs) (gcAnchorBadTarget bs) := by
  have t0 := mixed_trace_more rowOnly rowOnly (mixed_trace_start rowOnly rowOnly) gcFreeEntry
  have t1 := gcFree_body_trace bs t0
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound gcFree12.1.val 8 gcFree12.1.isLt (by decide) gcAnchorBadRow gcAnchorBadFinish
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly t1.1 s hsv _ _ (Walk.stop s (slotCenter 8) ht)
  refine (link_iff _ _).2 ⟨k,hk,?_⟩
  rw [←hExtra,←hCenter] at hw
  simpa only [gcAnchorBadSource,gcAnchorBadTarget,gcAnchorBadRow,Option.toList,List.nil_append,
    List.append_nil,List.replicate_succ] using hw

/-- Exact original safety automaton rejects every nonempty pure-nine
    pair list with literal center8, not merely the tested lengths. -/
theorem gcPureNine_safeMonitor_run (n : Nat) :
    safeMonitor.run safeMonitor.start (List.replicate (n+1) 9)=1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [List.replicate_succ',DFA.run_append,ih]
    decide +kernel

theorem gcAnchorBadTarget_unsafe (bs : List Bool) :
    ¬safeMonitor.accepts (gcAnchorBadTarget bs) := by
  intro ha
  change safeMonitor.final
    (safeMonitor.run safeMonitor.start (List.replicate ((gcFreeBody bs).length+1) 9)) (some 8)=true at ha
  rw [gcPureNine_safeMonitor_run] at ha
  exact Bool.false_ne_true ha

/-- Every arbitrary block family state at anchor12 itself rejects
    center14 under original Closed+Safe+seed. One literal Link,
    followed by immediate original BadWord safety, no observer
    factorization or projected graph splice. -/
theorem gcAnchorBadSource_reject (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) (bs : List Bool) :
    ¬ M.accepts (gcAnchorBadSource bs) := by
  intro ha
  have hh : (image M).accepts (gcAnchorBadTarget bs) :=
    (exact_image M _).2 (Or.inr ⟨_,ha,gcAnchorBadLink bs⟩)
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hs' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  exact gcAnchorBadTarget_unsafe bs ((image_safe_iff M).1 hs' _ hh)

/-- Strengthened arbitrary-M orbit restriction: even the no-suffix
    final label center14 is denied on the entire invariant orbit. -/
theorem gcBlockOrbit_reject_center14 (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    {s : Fin J} (hm : gcBlockOrbit M s) : M.final s (some 14)=false := by
  obtain ⟨bs,he⟩ := hm
  cases hf : M.final s (some 14)
  · rfl
  · apply False.elim (gcAnchorBadSource_reject M hc hsafe hs bs ?_)
    change M.final (M.run M.start ([4]++gcFreeBody bs)) (some 14)=true
    rw [he,hf]

#print axioms gcAnchorBadRow
#print axioms gcAnchorBadFinish
#print axioms gcAnchorBadSource
#print axioms gcAnchorBadTarget
#print axioms gcAnchorBadLink
#print axioms gcPureNine_safeMonitor_run
#print axioms gcAnchorBadTarget_unsafe
#print axioms gcAnchorBadSource_reject
#print axioms gcBlockOrbit_reject_center14
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
