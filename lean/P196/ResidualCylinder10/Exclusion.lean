import P196.ResidualCylinder10.FiniteKernel
import P196.ResidualCylinder10.Prefix

/-! Canonical semantic transport of the standalone finite certificate.
Exactly the57 last4 roots are excluded.  All normalization, guards, target
borders, root widths, and cyclic time conventions retain their original meaning.
No final13 or whole-cylinder coverage is asserted in this file. -/
namespace P196ResidualCylinder10
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Fieldwise copy into the already certified canonical frame type. -/
def ofKernelFrame (f : FiniteKernel.Frame) : CapFrame :=
  ⟨f.lowIn,f.highIn,f.move,f.lowHead0,f.highLeft0,f.highRight0,
   f.prefix0,f.suffix0,f.lowHead1,f.highLeft1,f.highRight1,
   f.prefix1,f.suffix1,f.targetLeft,f.targetRight⟩

theorem kernel_digits_eq (Q : List Nat) (c : Nat) :
    FiniteKernel.digits Q c=N152CarrySeparation.digits Q c := by
  induction Q generalizing c with
  | nil => rfl
  | cons a Q ih =>
    simp only [FiniteKernel.digits,N152CarrySeparation.digits,ih]

theorem kernel_exit_eq (Q : List Nat) (c : Nat) :
    FiniteKernel.exitCarry Q c=N152CarrySeparation.exitCarry Q c := by
  induction Q generalizing c with
  | nil => rfl
  | cons a Q ih =>
    simp only [FiniteKernel.exitCarry,N152CarrySeparation.exitCarry,ih]

theorem kernel_window_eq (Q : List Nat) (li hi : Nat) (L H R : List Nat) :
    FiniteKernel.window Q li hi L H R=N152CarrySeparation.window Q li hi L H R := by
  simp only [FiniteKernel.window,N152CarrySeparation.window,kernel_digits_eq]

theorem kernel_frameWindow_eq (f : FiniteKernel.Frame) (Q : List Nat) :
    FiniteKernel.frameWindow f Q=frameWindow (ofKernelFrame f) Q := by
  simp only [FiniteKernel.frameWindow,frameWindow,ofKernelFrame,
    kernel_exit_eq,kernel_window_eq]

theorem kernel_acceptB_eq (f : FiniteKernel.Frame) (Q Z : List Nat) :
    FiniteKernel.acceptB f Q Z=acceptB (ofKernelFrame f) Q Z := by
  simp only [FiniteKernel.acceptB,acceptB,kernel_exit_eq,kernel_frameWindow_eq,ofKernelFrame]

theorem kernel_sixValue_eq (t : Nat) : FiniteKernel.sixValue t=sixValue 0 t := by
  simp only [FiniteKernel.sixValue,sixValue,sixCycle,Nat.add_zero]

/-- Every copied phase frame is the exact original synthetic right frame. -/
theorem kernel_frame_eq (t : Nat) (ht : t<15) :
    ofKernelFrame (FiniteKernel.phaseFrame t)=capFrame t := by
  have hc : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 := by omega
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 0) =
      rightFrame (N76LiteralBridge.tableFrame 0) 0 2 4
    rw [N76LiteralBridge.frame0_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 1) =
      rightFrame (N76LiteralBridge.tableFrame 1) 0 4 8
    rw [N76LiteralBridge.frame1_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 2) =
      rightFrame (N76LiteralBridge.tableFrame 2) 0 8 16
    rw [N76LiteralBridge.frame2_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 3) =
      rightFrame (N76LiteralBridge.tableFrame 3) 1 7 14
    rw [N76LiteralBridge.frame3_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 4) =
      rightFrame (N76LiteralBridge.tableFrame 4) 1 5 10
    rw [N76LiteralBridge.frame4_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 5) =
      rightFrame (N76LiteralBridge.tableFrame 5) 1 1 2
    rw [N76LiteralBridge.frame5_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 6) =
      rightFrame (N76LiteralBridge.tableFrame 6) 0 2 4
    rw [N76LiteralBridge.frame6_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 7) =
      rightFrame (N76LiteralBridge.tableFrame 7) 0 4 8
    rw [N76LiteralBridge.frame7_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 8) =
      rightFrame (N76LiteralBridge.tableFrame 8) 0 8 16
    rw [N76LiteralBridge.frame8_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 9) =
      rightFrame (N76LiteralBridge.tableFrame 9) 1 7 14
    rw [N76LiteralBridge.frame9_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 10) =
      rightFrame (N76LiteralBridge.tableFrame 10) 1 5 10
    rw [N76LiteralBridge.frame10_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 11) =
      rightFrame (N76LiteralBridge.tableFrame 11) 1 1 2
    rw [N76LiteralBridge.frame11_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 12) =
      rightFrame (N76LiteralBridge.tableFrame 12) 0 2 4
    rw [N76LiteralBridge.frame12_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 13) =
      rightFrame (N76LiteralBridge.tableFrame 13) 0 4 8
    rw [N76LiteralBridge.frame13_eq]
    rfl
  · subst t
    change ofKernelFrame (FiniteKernel.phaseFrame 14) =
      rightFrame (N76LiteralBridge.tableFrame 14) 0 8 16
    rw [N76LiteralBridge.frame14_eq]
    rfl

theorem kernel_extractNext_eq (width t : Nat) (Q : List Nat) (ht : t<15) :
    FiniteKernel.extractNext width t Q=extractNext width t Q := by
  simp only [FiniteKernel.extractNext,extractNext,kernel_sixValue_eq,
    kernel_frameWindow_eq,← kernel_frame_eq t ht,ofKernelFrame]

theorem kernel_capStepB_eq (t : Nat) (Q Z : List Nat) (ht : t<15) :
    FiniteKernel.capStepB t Q Z=capStepB t Q Z := by
  simp only [FiniteKernel.capStepB,capStepB,kernel_sixValue_eq,
    kernel_acceptB_eq,kernel_frame_eq t ht]

abbrev traceRow := FiniteKernel.traceRow
abbrev failedAt := FiniteKernel.failedAt

/-- A certificate stated entirely in the canonical original checker. -/
def TraceCertificate (a b : Nat) : Prop :=
  failedAt a b < 15 ∧
  traceRow a b 0 = root a (16+b) ∧
  (∀ j : Fin (failedAt a b),
    extractNext 13 j.val (traceRow a b j.val) = traceRow a b (j.val+1)) ∧
  capStepB (failedAt a b) (traceRow a b (failedAt a b))
    (extractNext 13 (failedAt a b) (traceRow a b (failedAt a b))) = false

/-- Every standalone arithmetic certificate is transported to full actual
acceptance.  Both recursive normalizations and every frame field are preserved. -/
theorem finite_failure_certificates : ∀ a : Fin 19, ∀ b : Fin 3,
    TraceCertificate a.val b.val := by
  intro a b
  have hc := FiniteKernel.certificates a b
  have hf : failedAt a.val b.val<15 := hc.1
  refine ⟨hf,hc.2.1,?_,?_⟩
  · intro j
    rw [← kernel_extractNext_eq 13 j.val _ (Nat.lt_trans j.isLt hf)]
    exact hc.2.2.1 j
  · rw [← kernel_capStepB_eq _ _ _ hf,← kernel_extractNext_eq 13 _ _ hf]
    exact hc.2.2.2

/-- Any finite deterministic trace with a checked failed edge forces the
whole prefix checker to reject.  The row function and failure index are free
parameters, so the bridge can also serve independently supplied trace data. -/
theorem follows_false_of_trace (width start n k : Nat) (T : Nat → List Nat)
    (hk : k<n)
    (hnext : ∀ j : Fin k,
      extractNext width (start+j.val) (T j.val)=T (j.val+1))
    (hbad : capStepB (start+k) (T k)
      (extractNext width (start+k) (T k))=false) :
    follows width start n (T 0)=false := by
  induction k generalizing start n T with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have hb : capStepB start (T 0) (extractNext width start (T 0))=false := by
        simpa only [Nat.add_zero] using hbad
      simp only [follows.eq_2,hb,Bool.false_and]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he : extractNext width start (T 0)=T 1 := by
        simpa only [Fin.val_mk,Nat.add_zero] using hnext ⟨0,by omega⟩
      have hr : follows width (start+1) n (T 1)=false := by
        apply ih (start+1) n (fun i => T (i+1)) (by omega)
        · intro j
          have hp : (start+1)+j.val=start+(j.val+1) := by omega
          have hj := hnext ⟨j.val+1,by have hh := j.isLt; omega⟩
          simpa only [Fin.val_mk,hp] using hj
        · have hp : (start+1)+k=start+(k+1) := by omega
          simpa only [hp] using hbad
      simp only [follows.eq_2,he,hr,Bool.and_false]

/-- Full rejection follows from the local kernel certificates and the
generic trace bridge, without recomputing nested trajectories in the kernel. -/
theorem finite_roots_rejected : ∀ a : Fin 19, ∀ b : Fin 3,
    follows 13 0 15 (root a.val (16+b.val))=false := by
  intro a b
  have hc := finite_failure_certificates a b
  have he : ∀ j : Fin (failedAt a.val b.val),
      extractNext 13 (0+j.val) (traceRow a.val b.val j.val)=traceRow a.val b.val (j.val+1) := by
    intro j
    simpa only [Nat.zero_add] using hc.2.2.1 j
  have hb : capStepB (0+failedAt a.val b.val) (traceRow a.val b.val (failedAt a.val b.val))
      (extractNext 13 (0+failedAt a.val b.val) (traceRow a.val b.val (failedAt a.val b.val)))=false := by
    simpa only [Nat.zero_add] using hc.2.2.2
  have hr := follows_false_of_trace 13 0 15 (failedAt a.val b.val)
    (traceRow a.val b.val) hc.1 he hb
  simpa only [hc.2.1] using hr

theorem root_follows_false (a b : Nat) (ha : a≤18) (hb : 16≤b ∧ b≤18) :
    follows 13 0 15 (root a b)=false := by
  have hr := finite_roots_rejected ⟨a,by omega⟩ ⟨b-16,by omega⟩
  have hb' : 16+(b-16)=b := by omega
  simpa only [Fin.val_mk,hb'] using hr

/-- No fixed-width13 original right-cap prefix with one of these exact
last4 roots can satisfy all15 original guarded transitions. -/
theorem no_prefix15 (a b : Nat) (ha : a≤18) (hb : 16≤b ∧ b≤18)
    (Q : Nat → List Nat) (hroot : Q 0=root a b)
    (hwidth : ∀ t, t≤15 → (Q t).length=13)
    (hsteps : ∀ t, t<15 → capStep t (Q t) (Q (t+1))) : False := by
  have hp := follows_of_prefix 13 0 15 Q hwidth (by simpa using hsteps)
  rw [hroot,root_follows_false a b ha hb] at hp
  contradiction

/-- A complete actual returning right cap of width13 cannot start with
any of these57 roots.  This is not a claim covering last13 roots. -/
theorem no_returning_right_cap (a b : Nat) (ha : a≤18) (hb : 16≤b ∧ b≤18)
    (Q : Nat → List Nat) (hroot : Q 0=root a b)
    (hwidth : ∀ t, t<228 → (Q t).length=13)
    (hsteps : ∀ t, t<228 → capStep t (Q t) (Q ((t+1)%228))) : False := by
  apply no_prefix15 a b ha hb Q hroot
  · intro t ht
    exact hwidth t (by omega)
  · intro t ht
    have he := hsteps t (by omega)
    have hm : (t+1)%228=t+1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hm] using he

/-- The canonical full-cap certificate is impossible for this exact right
root family, irrespective of the left cap or uniform interior length. -/
theorem no_caps228 (a b : Nat) (ha : a≤18) (hb : 16≤b ∧ b≤18)
    (P Q : Nat → List Nat) (hroot : Q 0=root a b)
    (hwidth : ∀ t, t<228 → (Q t).length=13)
    (h : Caps228 P Q (sixValue 0) (sixCarry 0) (sixDigit 0)) : False := by
  exact no_returning_right_cap a b ha hb Q hroot hwidth h.right

/-- The canonical executable right-row certificate cannot accept this
family under its explicit fixed-width13 hypothesis. -/
theorem no_checked_right_rows (a b : Nat) (ha : a≤18) (hb : 16≤b ∧ b≤18)
    (rows : List (List Nat)) (hroot : rowFn rows 0=root a b)
    (hwidth : ∀ t, t<228 → (rowFn rows t).length=13)
    (h : rightRowsB 0 rows=true) : False := by
  have he : ∀ t ∈ List.range 228, rightRowB 0 rows t=true := by
    have hh : decide (rows.length=228)=true ∧
        (∀ t ∈ List.range 228, rightRowB 0 rows t=true) := by
      simpa only [rightRowsB,Bool.and_eq_true,List.all_eq_true] using h
    exact hh.2
  apply no_returning_right_cap a b ha hb (rowFn rows) hroot hwidth
  intro t ht
  exact (acceptB_iff _ _ _).mp (he t (List.mem_range.mpr ht))


#print axioms kernel_digits_eq
#print axioms kernel_exit_eq
#print axioms kernel_window_eq
#print axioms kernel_frameWindow_eq
#print axioms kernel_acceptB_eq
#print axioms kernel_sixValue_eq
#print axioms kernel_frame_eq
#print axioms kernel_extractNext_eq
#print axioms kernel_capStepB_eq
#print axioms finite_failure_certificates
#print axioms follows_false_of_trace
#print axioms finite_roots_rejected
#print axioms root_follows_false
#print axioms no_prefix15
#print axioms no_returning_right_cap
#print axioms no_caps228
#print axioms no_checked_right_rows
end P196ResidualCylinder10
