import HC28CrossPumpTrace
import Actual714Numeric000
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

theorem gc28Out_low (bs : List (Fin 4)) : ∀ q∈gc28Out bs, q<10 := by
  induction bs with
  | nil => simp [gc28Out]
  | cons b bs ih =>
    intro q hq
    simp only [gc28Out,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with (rfl|rfl)|h
    · have := b.isLt; omega
    · have := b.isLt; omega
    · exact ih q h

theorem gc28_low_step : ∀ q : Fin 10, safeMonitor.step 1 q.val=1 := by decide +kernel
theorem gc28_low_run (xs : List Nat) (hl : ∀ q∈xs, q<10) : safeMonitor.run 1 xs=1 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [DFA.run_cons,gc28_low_step ⟨q,hl q (by simp)⟩]
    exact ih (fun x hx => hl x (by simp [hx]))

/-- Every exact final stream has all coefficients≤9 and no center.
    The original safety monitor rejects uniformly all block choices. -/
theorem gc28Final_unsafe (bs : List (Fin 4)) : ¬safeMonitor.accepts (gc28Final bs) := by
  have hrun : safeMonitor.run safeMonitor.start (gc28Final bs).pairs=1 := by
    change safeMonitor.run (safeMonitor.step safeMonitor.start 4)
      (([4,1,3]++gc28Out bs)++[7,9,9]++[6])=1
    rw [show safeMonitor.step safeMonitor.start 4=1 by decide +kernel]
    apply gc28_low_run
    intro q hq
    simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with (((rfl|rfl|rfl)|h)|rfl|rfl|rfl)|rfl
    all_goals try decide
    exact gc28Out_low bs q h
  intro ha
  change safeMonitor.final (safeMonitor.run safeMonitor.start (gc28Final bs).pairs) none=true at ha
  rw [hrun] at ha
  exact Bool.false_ne_true ha

/-- Uniform genuine rejected swapped virtual family, arbitrary
    concatenation of the four literal blocks. -/
theorem gc28Swapped_rejected (M : DFA J) (hc : Closed M) (hsafe : Safe M)
    (hs : M.accepts ⟨[7],some 18⟩) (bs : List (Fin 4)) : ¬M.accepts (gc28Swapped bs) := by
  intro ha
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hb := hi _ ((exact_image M _).2 (Or.inr ⟨_,ha,(gc28literal_links bs).1⟩))
  have hd := (exact_image M _).2 (Or.inr ⟨_,hb,(gc28literal_links bs).2⟩)
  have hs' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  exact gc28Final_unsafe bs ((image_safe_iff M).1 hs' _ hd)

/-- Every accepted unswapped family member forces an adjacent
    11/16 commutation defect at its exact preserved prefix state.
    Acceptance is a premise, not a claim every member is ACTUAL. -/
theorem gc28_cross_if_accepts (M : DFA J) (hc : Closed M) (hsafe : Safe M)
    (hs : M.accepts ⟨[7],some 18⟩) (bs : List (Fin 4))
    (ha : M.accepts (gc28Unswapped bs)) :
    M.step (M.step (M.run M.start (gc28Prefix bs)) 11) 16≠
      M.step (M.step (M.run M.start (gc28Prefix bs)) 16) 11 := by
  intro he
  apply gc28Swapped_rejected M hc hsafe hs bs
  change M.final (M.run M.start (gc28Prefix bs++[11,16,16])) (some 14)=true at ha
  change M.final (M.run M.start (gc28Prefix bs++[16,11,16])) (some 14)=true
  rw [DFA.run_append] at ha ⊢
  change M.final (M.step (M.step (M.step (M.run M.start (gc28Prefix bs)) 11) 16) 16) (some 14)=true at ha
  change M.final (M.step (M.step (M.step (M.run M.start (gc28Prefix bs)) 16) 11) 16) (some 14)=true
  rwa [←he]

def gcActual28Number : Nat := 159547977975595
def gcActual28Digit (i : Nat) : Nat := (gcActual28Number/10^i)%10
theorem gcActual28_numeric : Lychrel196.orbit 196 28=gcActual28Number := by
  calc
    Lychrel196.orbit 196 28=Lychrel196.orbit (Lychrel196.orbit 196 20) 8 := orbit_add_exact 196 20 8
    _=gcActual28Number := by rw [actual714_chunk000]; decide +kernel
theorem gcActual28_canonical : Canonical gcActual28Number gcActual28Digit 15 := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel⟩
  intro i _
  have h : gcActual28Digit i<10 := Nat.mod_lt _ (by decide)
  omega
theorem gcActual28_fold : foldPrefix 15 (columnSum gcActual28Digit 15)=gc28Unswapped [] := by decide +kernel
theorem gcActual28_word : actualWord 28=gc28Unswapped [] := by
  have h : Canonical (Lychrel196.orbit 196 28) gcActual28Digit 15 := by
    rw [gcActual28_numeric]
    exact gcActual28_canonical
  exact (actualWord_of_canonical_iterate 28 15 gcActual28Digit h).trans gcActual28_fold

/-- A second concrete genuine actual noncommutation witness,
    now at the exact actual prefix [6,14,14,10], not the start. -/
theorem original_11_16_noncommute_at_actual28_prefix (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    M.step (M.step (M.run M.start [6,14,14,10]) 11) 16≠
      M.step (M.step (M.run M.start [6,14,14,10]) 16) 11 := by
  have ha := actual_accepts_every M hc hs 28
  rw [gcActual28_word] at ha
  exact gc28_cross_if_accepts M hc hsafe hs [] ha

#print axioms gc28Out_low
#print axioms gc28_low_step
#print axioms gc28_low_run
#print axioms gc28Final_unsafe
#print axioms gc28Swapped_rejected
#print axioms gc28_cross_if_accepts
#print axioms gcActual28Number
#print axioms gcActual28Digit
#print axioms gcActual28_numeric
#print axioms gcActual28_canonical
#print axioms gcActual28_fold
#print axioms gcActual28_word
#print axioms original_11_16_noncommute_at_actual28_prefix
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
