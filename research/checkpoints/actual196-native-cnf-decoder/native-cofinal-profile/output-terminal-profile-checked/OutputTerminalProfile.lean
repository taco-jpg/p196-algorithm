import HybridProfileResult
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Keep the original safety observer transition skeleton, allowing any
    Boolean predicate on its output state and terminal center. -/
def terminalMaskMonitor (mask : Fin 4 → Option Nat → Bool) : DFA 4 :=
  {safeMonitor with final := fun a c => !(mask a c)}
def terminalMaskTable (mask : Fin 4 → Option Nat → Bool) : TableCert (terminalMaskMonitor mask) 54 where
  pos := table54.pos
  rows := row54
  step := step54
  initial := rows_initial
  exact := exact_all

theorem terminal_mask_run (mask : Fin 4 → Option Nat → Bool) (xs : List Nat) :
    (filter (terminalMaskMonitor mask) (terminalMaskTable mask)).run
      (filter (terminalMaskMonitor mask) (terminalMaskTable mask)).start xs =
      learner54.run learner54.start xs := rfl

def terminalMaskQuery (mask : Fin 4 → Option Nat → Bool) (a : Fin 54) (c : Option Nat) : Bool :=
  !(filter (terminalMaskMonitor mask) (terminalMaskTable mask)).final a c

theorem terminal_mask_exact (mask : Fin 4 → Option Nat → Bool) (u : Word) :
    terminalMaskQuery mask (learner54.run learner54.start u.pairs) u.center = true ↔
      ∃ v, Link u v ∧ mask (safeMonitor.run safeMonitor.start v.pairs) v.center = true := by
  have H := filter_reject_iff (terminalMaskMonitor mask) (terminalMaskTable mask) u
  change (¬ (filter (terminalMaskMonitor mask) (terminalMaskTable mask)).final
    ((filter (terminalMaskMonitor mask) (terminalMaskTable mask)).run
    (filter (terminalMaskMonitor mask) (terminalMaskTable mask)).start u.pairs) u.center = true) ↔ _ at H
  rw [terminal_mask_run] at H
  unfold terminalMaskQuery
  simpa [terminalMaskMonitor,DFA.accepts] using H

theorem terminal_mask_residual {xs ys : List Nat}
    (h : learner54.run learner54.start xs=learner54.run learner54.start ys)
    (tail : List Nat) (c : Option Nat) (mask : Fin 4 → Option Nat → Bool) :
    (∃ v, Link ⟨xs++tail,c⟩ v ∧ mask (safeMonitor.run safeMonitor.start v.pairs) v.center=true) ↔
    (∃ v, Link ⟨ys++tail,c⟩ v ∧ mask (safeMonitor.run safeMonitor.start v.pairs) v.center=true) := by
  rw [←terminal_mask_exact mask ⟨xs++tail,c⟩,←terminal_mask_exact mask ⟨ys++tail,c⟩]
  change terminalMaskQuery mask (learner54.run learner54.start (xs++tail)) c=true ↔
    terminalMaskQuery mask (learner54.run learner54.start (ys++tail)) c=true
  rw [DFA.run_append,DFA.run_append,h]

/-- Physical transducer path with an exact observation at its terminal
    state. The extra is the actual terminal insertion, not the last emitted
    letter of an arbitrary output or the current input center. -/
def TerminalPath (mask : Option Nat → Option Nat → Prop) : State → List Nat → Option Nat → Prop
  | s,[],c => Terminal s c ∧ mask (terminalExtra s c) (terminalCenter s c)
  | s,q::qs,c => ∃ t, Transition s q t ∧ TerminalPath mask t qs c

def TerminalRowTail (mask : Option Nat → Option Nat → Prop) : PreCell 4 → List Nat → Option Nat → Prop
  | a,[],c => CenterValid c ∧ ∃ r ∈ finishRows a.1.val (centerCode c), mask r.extra (slotCenter r.slot)
  | a,q::qs,c => ∃ b ∈ preMove safeMonitor a q, TerminalRowTail mask b qs c

theorem terminal_row_tail_exact (mask : Option Nat → Option Nat → Prop)
    (a : PreCell 4) (xs : List Nat) (c : Option Nat) :
    TerminalRowTail mask a xs c ↔ ∃ s ∈ sourceViews a.1.val, TerminalPath mask s xs c := by
  induction xs generalizing a with
  | nil =>
    constructor
    · rintro ⟨hc,r,hr,hm⟩
      obtain ⟨_,s,hs,ht,hex,hc'⟩ := native_finish_rows_sound a.1.val (centerCode c) a.1.isLt (centerCode_lt c hc) r hr
      rw [slot_code c hc] at ht hex hc'
      exact ⟨s,hs,ht,by rw [←hex,←hc']; exact hm⟩
    · rintro ⟨s,hs,ht,hm⟩
      let t : Table.TerminalRow := ⟨s,c,terminalExtra s c,terminalCenter s c⟩
      have ht' : t ∈ Table.terminals := (Table.terminal_mem_iff _ _ _ _).mpr
        ⟨native_views_mem _ a.1.isLt s hs,ht,rfl,rfl⟩
      have hrt : ∀ i ∈ List.range 45, ∀ s ∈ sourceViews i, code s=i := by decide +kernel
      have hc := terminal_input_valid t ht'
      have hr := every_terminal t ht'
      change FinishRow.mk (terminalExtra s c) (centerCode (terminalCenter s c)) ∈ finishRows (code s) (centerCode c) at hr
      rw [hrt _ (List.mem_range.mpr a.1.isLt) _ hs] at hr
      exact ⟨hc,_,hr,by change mask (terminalExtra s c) (slotCenter (centerCode (terminalCenter s c))); rw [slot_code _ (terminal_output_valid t ht')]; exact hm⟩
  | cons q qs ih =>
    constructor
    · rintro ⟨b,hb,h⟩
      obtain ⟨_,hb0,s,hs,ht,_⟩ := preMove_sound safeMonitor a b q hb
      obtain ⟨t,htv,hpath⟩ := (ih b).1 h
      simp only [sourceViews,if_neg hb0,List.mem_singleton] at htv
      subst t
      exact ⟨s,hs,_,ht,hpath⟩
    · rintro ⟨s,hs,t,ht,hpath⟩
      obtain ⟨b,hb,htv,_⟩ := preMove_complete safeMonitor a s t q hs ht
      exact ⟨b,hb,(ih b).2 ⟨t,htv,hpath⟩⟩

def TerminalRowQuery (mask : Option Nat → Option Nat → Prop) (a : Fin 54) (c : Option Nat) : Prop :=
  ∃ b ∈ row54 a, TerminalRowTail mask b [] c

theorem terminal_row_query_run (mask : Option Nat → Option Nat → Prop) (a : Fin 54) (xs : List Nat) (c : Option Nat) :
    TerminalRowQuery mask (learner54.run a xs) c ↔ ∃ b ∈ row54 a, TerminalRowTail mask b xs c := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih =>
    rw [DFA.run_cons,ih]
    change (∃ b ∈ row54 (step54 a q), TerminalRowTail mask b qs c) ↔ _
    rw [exact_all]
    simp only [nextSet_mem,TerminalRowTail]
    constructor
    · rintro ⟨b,⟨d,hd,hb⟩,ht⟩
      exact ⟨d,hd,b,hb,ht⟩
    · rintro ⟨d,hd,b,hb,ht⟩
      exact ⟨b,⟨d,hd,hb⟩,ht⟩

theorem terminal_row_query_exact (mask : Option Nat → Option Nat → Prop) (u : Word) :
    TerminalRowQuery mask (learner54.run learner54.start u.pairs) u.center ↔
      ∃ h : Nat, h≤1 ∧ TerminalPath mask (initial h) u.pairs u.center := by
  rw [terminal_row_query_run]
  change (∃ b ∈ row54 0, TerminalRowTail mask b u.pairs u.center) ↔ _
  rw [rows_initial]
  simp only [List.mem_singleton]
  constructor
  · rintro ⟨b,rfl,h⟩
    obtain ⟨s,hs,ht⟩ := (terminal_row_tail_exact mask _ _ _).1 h
    change s∈[initial 0,initial 1] at hs
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl
    · exact ⟨0,by decide,ht⟩
    · exact ⟨1,by decide,ht⟩
  · rintro ⟨h,hh,ht⟩
    refine ⟨_,rfl,(terminal_row_tail_exact mask _ _ _).2 ⟨initial h,?_,ht⟩⟩
    change initial h∈[initial 0,initial 1]
    have he : h=0 ∨ h=1 := by omega
    rcases he with rfl|rfl <;> simp

theorem terminal_row_residual {xs ys : List Nat}
    (h : learner54.run learner54.start xs=learner54.run learner54.start ys)
    (tail : List Nat) (c : Option Nat) (mask : Option Nat → Option Nat → Prop) :
    (∃ n : Nat, n≤1 ∧ TerminalPath mask (initial n) (xs++tail) c) ↔
    (∃ n : Nat, n≤1 ∧ TerminalPath mask (initial n) (ys++tail) c) := by
  rw [←terminal_row_query_exact mask ⟨xs++tail,c⟩,←terminal_row_query_exact mask ⟨ys++tail,c⟩]
  change TerminalRowQuery mask (learner54.run learner54.start (xs++tail)) c ↔
    TerminalRowQuery mask (learner54.run learner54.start (ys++tail)) c
  rw [DFA.run_append,DFA.run_append,h]

#print axioms terminal_mask_run
#print axioms terminal_mask_exact
#print axioms terminal_mask_residual
#print axioms terminal_row_tail_exact
#print axioms terminal_row_query_run
#print axioms terminal_row_query_exact
#print axioms terminal_row_residual

/-- Every semantic test of output safety-observer state/center, and every
    terminal-extra/center test of the actual final physical row, on any
    appended suffix/input-center, agrees. -/
def OutputTerminalResidual (xs ys : List Nat) : Prop :=
  (∀ (tail : List Nat) (c : Option Nat) (mask : Fin 4 → Option Nat → Bool),
    (∃ v, Link ⟨xs++tail,c⟩ v ∧ mask (safeMonitor.run safeMonitor.start v.pairs) v.center=true) ↔
    (∃ v, Link ⟨ys++tail,c⟩ v ∧ mask (safeMonitor.run safeMonitor.start v.pairs) v.center=true)) ∧
  (∀ (tail : List Nat) (c : Option Nat) (mask : Option Nat → Option Nat → Prop),
    (∃ n : Nat, n≤1 ∧ TerminalPath mask (initial n) (xs++tail) c) ↔
    (∃ n : Nat, n≤1 ∧ TerminalPath mask (initial n) (ys++tail) c))

theorem base_output_terminal_residual {xs ys : List Nat}
    (h : learner54.run learner54.start xs=learner54.run learner54.start ys) : OutputTerminalResidual xs ys :=
  ⟨terminal_mask_residual h,terminal_row_residual h⟩

theorem complete_output_center_exact (u : Word) (d : Option Nat) :
    terminalMaskQuery (fun _ c => decide (c=d)) (learner54.run learner54.start u.pairs) u.center=true ↔
    ∃ v, Link u v ∧ v.center=d := by
  rw [terminal_mask_exact]
  simp

theorem output_terminal_compact_factor {xs ys : List Nat}
    (he : Head12Data.compact.run Head12Data.compact.start xs=Head12Data.compact.run Head12Data.compact.start ys) :
    OutputTerminalResidual xs ys := by
  apply base_output_terminal_residual
  have H := congrArg Head12Data.decode he
  rw [Head12Data.compact_profile,Head12Data.compact_profile] at H
  exact congrArg Prod.fst H

/-- No state budget or number of terminal predicates is fixed. Their entire
    semantic residual family already factors through compact223, including
    arbitrary finite exceptional short inputs. -/
theorem no_output_terminal_profile_repair {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      Head12Data.compact.run Head12Data.compact.start u.pairs=Head12Data.compact.run Head12Data.compact.start v.pairs →
      OutputTerminalResidual u.pairs v.pairs → u.center=v.center → (M.accepts u ↔ M.accepts v)) :
    checkSparseRepair M=false := by
  apply Head12Data.no_finite_prefix_language_repair M B
  intro u v hu hv he hc
  exact hobs u v hu hv he (output_terminal_compact_factor he) hc

/-- Strengthening of the exact complete first-head profile obstruction:
    adding every terminal observation above still cannot repair it, since
    the whole family already factors through its coarser compact state. -/
theorem no_head_and_terminal_profile_repair {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      Head12Data.compact.run Head12Data.compact.start u.pairs=Head12Data.compact.run Head12Data.compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → OutputTerminalResidual u.pairs v.pairs →
      u.center=v.center → (M.accepts u ↔ M.accepts v)) : checkSparseRepair M=false := by
  apply Head12Data.no_complete_first_head_profile_repair M B
  intro u v hu hv he hr hc
  exact hobs u v hu hv he hr (output_terminal_compact_factor he) hc

theorem no_original_head_terminal_profile {J : Nat} (M : DFA J) (B : Nat)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      Head12Data.compact.run Head12Data.compact.start u.pairs=Head12Data.compact.run Head12Data.compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → OutputTerminalResidual u.pairs v.pairs →
      u.center=v.center → (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  apply Head12Data.no_original_complete_head_profile M B
  intro u v hu hv he hr hc
  exact hobs u v hu hv he hr (output_terminal_compact_factor he) hc

#print axioms base_output_terminal_residual
#print axioms complete_output_center_exact
#print axioms output_terminal_compact_factor
#print axioms no_output_terminal_profile_repair
#print axioms no_head_and_terminal_profile_repair
#print axioms no_original_head_terminal_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
