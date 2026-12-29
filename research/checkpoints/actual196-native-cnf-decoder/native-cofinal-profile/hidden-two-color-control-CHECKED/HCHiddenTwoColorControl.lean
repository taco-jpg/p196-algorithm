import HCHiddenResidual
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def hiddenMid : MixedNode HCStates HCStates :=
  (1,hcPack 2 2 2,hcPack 3 3 2)
def hiddenLoop : MixedNode HCStates HCStates :=
  (1,hcPack 3 12 2,hcPack 3 14 2)
def hiddenX : FinalCell HCStates := (hiddenLoop.2.1,4)
def hiddenY : FinalCell HCStates := (hiddenLoop.2.2,7)
def hiddenFinish : FinishRow := ⟨none,7⟩

instance hiddenDecArc (a b : MixedNode HCStates HCStates) (q o : Nat) :
    Decidable (MixedArc hcProfile hcProfile a b q o) :=
  inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧
    hcProfile.step a.2.1 q=b.2.1 ∧ hcProfile.step a.2.2 o=b.2.2))

theorem hidden_mid_arc : MixedArc hcProfile hcProfile (mixedOrigin hcProfile hcProfile) hiddenMid 1 2 := by decide +kernel
theorem hidden_loop_entry : MixedArc hcProfile hcProfile hiddenMid hiddenLoop 0 0 := by decide +kernel
theorem hidden_loop_arc : MixedArc hcProfile hcProfile hiddenLoop hiddenLoop 0 0 := by decide +kernel
theorem hidden_finish_row : hiddenFinish∈finishRows hiddenLoop.1.val 4 := by decide +kernel
theorem hidden_x_allowed : allowed hcProfile hiddenX=true := by decide +kernel
theorem hidden_y_denied : allowed hcProfile hiddenY=false := by decide +kernel

theorem hidden_replicate_snoc (n : Nat) : List.replicate n (0:Nat) ++ [0] = List.replicate (n+1) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]

/-- A literal one-letter physical selfloop whose full combined source and
    target semantic profiles never change, not a sampled exponent range. -/
theorem hidden_loop_trace (n : Nat) :
    MixedTrace hcProfile hcProfile hiddenLoop ([1,0]++List.replicate n 0)
      ([2,0]++List.replicate n 0) := by
  induction n with
  | zero =>
    exact mixed_trace_more hcProfile hcProfile
      (mixed_trace_more hcProfile hcProfile (mixed_trace_start hcProfile hcProfile) hidden_mid_arc)
      hidden_loop_entry
  | succ n ih =>
    have ht := mixed_trace_more hcProfile hcProfile ih hidden_loop_arc
    simpa only [List.append_assoc,hidden_replicate_snoc] using ht

def hiddenU (n : Nat) : Word := ⟨[1,0]++List.replicate n 0,slotCenter 4⟩
def hiddenV (n : Nat) : Word := ⟨[2,0]++List.replicate n 0,slotCenter 7⟩

theorem hidden_physical_link (n : Nat) : Link (hiddenU n) (hiddenV n) := by
  have htr := hidden_loop_trace n
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound hiddenLoop.1.val 4 hiddenLoop.1.isLt (by decide) hiddenFinish hidden_finish_row
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter 4) ht)
  refine (link_iff _ _).2 ⟨k,hk,?_⟩
  have hex : terminalExtra s (slotCenter 4)=none := by simpa only [hiddenFinish] using hExtra.symm
  have hcen : terminalCenter s (slotCenter 4)=slotCenter 7 := by simpa only [hiddenFinish] using hCenter.symm
  simpa only [hiddenU,hiddenV,hex,hcen,Option.toList,List.append_nil] using hw

theorem hidden_link_cofinal : CofinalLink hcProfile hiddenX hiddenY := by
  intro B
  have h := hidden_loop_trace B
  exact ⟨hiddenU B,hiddenV B,hidden_physical_link B,by simp [hiddenU]; omega,
    by simp [hiddenV]; omega,h.2.1,rfl,h.2.2,rfl⟩

/-- Exactly one extra bit of finite memory suffices to separate adjacent
    exponents forever. No dependence on the requested cutoff. -/
def hiddenParity : DFA 2 where
  positive := by decide
  step s _ := if s=0 then 1 else 0
  final s _ := s==1

def hiddenParityJoin : DFA (HCStates*2) where
  positive := Nat.mul_pos hcProfile.positive hiddenParity.positive
  step := (join hcProfile hiddenParity).step
  final s c := (let (a,b) := unpack hiddenParity.positive s
                hcProfile.final a c && hiddenParity.final b c)

theorem parity_double_step (s : Fin 2) (q p : Nat) :
    hiddenParity.step (hiddenParity.step s q) p=s := by
  have h : s=0 ∨ s=1 := by have := s.isLt; omega
  rcases h with rfl|rfl <;> rfl

theorem parity_repeat_even (s : Fin 2) (n : Nat) :
    hiddenParity.run s (List.replicate (2*n) 0)=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,List.replicate_succ,List.replicate_succ,
      DFA.run_cons,DFA.run_cons,parity_double_step,ih]

theorem parity_run_even (q : Nat) (n : Nat) :
    hiddenParity.run hiddenParity.start ([q,0]++List.replicate (2*n) 0)=0 := by
  rw [DFA.run_append]
  change hiddenParity.run 0 (List.replicate (2*n) 0)=0
  exact parity_repeat_even 0 n

theorem parity_run_odd (q : Nat) (n : Nat) :
    hiddenParity.run hiddenParity.start ([q,0]++List.replicate (2*n+1) 0)=1 := by
  rw [DFA.run_append,List.replicate_succ,DFA.run_cons]
  change hiddenParity.run 1 (List.replicate (2*n) 0)=1
  exact parity_repeat_even 1 n

theorem hidden_join_step (a : Fin HCStates) (b : Fin 2) (q : Nat) :
    hiddenParityJoin.step (pack a b) q=pack (hcProfile.step a q) (hiddenParity.step b q) :=
  join_step hcProfile hiddenParity a b q

theorem hidden_join_run (a : Fin HCStates) (b : Fin 2) (xs : List Nat) :
    hiddenParityJoin.run (pack a b) xs=pack (hcProfile.run a xs) (hiddenParity.run b xs) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,DFA.run_cons,hidden_join_step,ih]

theorem hidden_join_start : hiddenParityJoin.start=pack hcProfile.start hiddenParity.start := by
  apply Fin.ext
  change 0=0*2+0
  rfl

theorem hidden_join_accepts (w : Word) :
    hiddenParityJoin.accepts w ↔ hcProfile.accepts w ∧ hiddenParity.accepts w := by
  unfold DFA.accepts
  rw [hidden_join_start,hidden_join_run]
  change (hcProfile.final (unpack hiddenParity.positive (pack (hcProfile.run hcProfile.start w.pairs) (hiddenParity.run hiddenParity.start w.pairs))).1 w.center &&
    hiddenParity.final (unpack hiddenParity.positive (pack (hcProfile.run hcProfile.start w.pairs) (hiddenParity.run hiddenParity.start w.pairs))).2 w.center)=true ↔ _
  simp only [unpack_pack,Bool.and_eq_true]

theorem hidden_join_includes : Includes hiddenParityJoin hcProfile :=
  fun w hw => ((hidden_join_accepts w).1 hw).1

theorem hidden_join_seed : hiddenParityJoin.accepts ⟨[7],some 18⟩ := by
  apply (hidden_join_accepts _).2
  constructor
  · change hcProfile.final (hcProfile.run hcProfile.start [7]) (some 18)=true
    decide +kernel
  · rfl

theorem hidden_join_safe_image : Safe (image hiddenParityJoin) := by
  intro L q ha hw
  apply learner_image_safe L q ha
  apply image_mono (fun w h => ?_) _ hw
  exact (compact_language w).1 ((join_accepts compact fullHead29 w).1
    ((join_accepts fullProfile c2Min w).1 (hidden_join_includes w h)))

theorem hidden_u_profile (n : Nat) : hcProfile.accepts (hiddenU n) := by
  unfold DFA.accepts
  have h := (hidden_loop_trace n).2.1
  rw [show (hiddenU n).pairs=[1,0]++List.replicate n 0 by rfl,h]
  exact hidden_x_allowed

theorem hidden_u_odd (n : Nat) : hiddenParityJoin.accepts (hiddenU (2*n+1)) := by
  apply (hidden_join_accepts _).2
  refine ⟨hidden_u_profile _,?_⟩
  unfold DFA.accepts
  rw [show (hiddenU (2*n+1)).pairs=[1,0]++List.replicate (2*n+1) 0 by rfl,parity_run_odd]
  rfl

theorem hidden_u_even (n : Nat) : ¬ hiddenParityJoin.accepts (hiddenU (2*n)) := by
  intro h
  have h' := ((hidden_join_accepts _).1 h).2
  unfold DFA.accepts at h'
  rw [show (hiddenU (2*n)).pairs=[1,0]++List.replicate (2*n) 0 by rfl,parity_run_even] at h'
  change false=true at h'
  exact Bool.false_ne_true h'

theorem hidden_v_reject (n : Nat) : ¬ hiddenParityJoin.accepts (hiddenV n) := by
  intro h
  have h' := hidden_join_includes _ h
  unfold DFA.accepts at h'
  have he := (hidden_loop_trace n).2.2
  rw [show (hiddenV n).pairs=[2,0]++List.replicate n 0 by rfl,he] at h'
  exact Bool.false_ne_true (hidden_y_denied.symm.trans h')

theorem hidden_join_not_closed : ¬ Closed hiddenParityJoin := by
  intro hc
  exact hidden_v_reject 1 (((image_inclusion hiddenParityJoin).2 ⟨hc,hidden_join_seed⟩) _
    ((exact_image hiddenParityJoin _).2 (Or.inr ⟨hiddenU 1,hidden_u_odd 0,hidden_physical_link 1⟩)))

/-- The negative cofinal target is globally denied by the original
    observer; not just by a sampled parity. -/
theorem hidden_y_not_cofinal_accepted : ¬ CofinalPhysAccepted hcProfile hiddenParityJoin hiddenY := by
  intro h
  obtain ⟨u,⟨hu,hq,hc,_⟩,ha⟩ := h 0
  exact Bool.false_ne_true (hidden_y_denied.symm.trans
    (long_allowed hcProfile hiddenParityJoin 0 _ hidden_join_includes ⟨u,hu,hq,hc,ha⟩))

theorem hidden_fixed_colors (B : Nat) :
    PhysicalOpposite hcProfile hiddenParityJoin hiddenX hiddenY B
      (pack hiddenX.1 (1:Fin 2)) (pack hiddenX.1 (0:Fin 2)) := by
  have he := hidden_loop_trace (2*B)
  have ho := hidden_loop_trace (2*B+1)
  refine ⟨hiddenU (2*B+1),hiddenU (2*B),hiddenV (2*B),
    ⟨by simp [hiddenU]; omega,ho.2.1,rfl,_,hidden_physical_link _⟩,
    hidden_u_odd B,hidden_physical_link _,by simp [hiddenU]; omega,
    by simp [hiddenV]; omega,he.2.1,rfl,he.2.2,rfl,hidden_u_even B,hidden_v_reject _,?_,?_⟩
  · rw [hidden_join_start,hidden_join_run]
    change pack (hcProfile.run hcProfile.start ([1,0]++List.replicate (2*B+1) 0))
      (hiddenParity.run hiddenParity.start ([1,0]++List.replicate (2*B+1) 0))=_
    rw [ho.2.1,parity_run_odd]; rfl
  · rw [hidden_join_start,hidden_join_run]
    change pack (hcProfile.run hcProfile.start ([1,0]++List.replicate (2*B) 0))
      (hiddenParity.run hiddenParity.start ([1,0]++List.replicate (2*B) 0))=_
    rw [he.2.1,parity_run_even]; rfl

/-- Concrete ORIGINAL physical control of the isolated hidden-color
    condition. Finite state budget, Safe(image), seed,
    original observer inclusion, fixed eligible cell and distinct colors,
    rejected cofinal target and all cutoffs. It explicitly FAILS Closed.
    Consequently the isolated condition alone cannot prove unbounded
    states; any remaining contradiction must use stronger closure. -/
theorem hidden_two_color_control :
    Includes hiddenParityJoin hcProfile ∧ Safe (image hiddenParityJoin) ∧
    hiddenParityJoin.accepts ⟨[7],some 18⟩ ∧ ¬ Closed hiddenParityJoin ∧
    HCEligible 3 12 2 4 ∧ CofinalLink hcProfile hiddenX hiddenY ∧
    ¬ CofinalPhysAccepted hcProfile hiddenParityJoin hiddenY ∧ CofinalBad hcProfile hiddenY ∧
    pack hiddenX.1 (1:Fin 2) ≠ pack hiddenX.1 (0:Fin 2) ∧
    ∀ B, PhysicalOpposite hcProfile hiddenParityJoin hiddenX hiddenY B
      (pack hiddenX.1 (1:Fin 2)) (pack hiddenX.1 (0:Fin 2)) := by
  have hp := (cofinal_physical_endpoints hcProfile hiddenX hiddenY hidden_link_cofinal).1
  exact ⟨hidden_join_includes,hidden_join_safe_image,hidden_join_seed,
    hidden_join_not_closed,hc_physical_eligible 3 12 2 4 hp,hidden_link_cofinal,
    hidden_y_not_cofinal_accepted,CofinalBad.denied hidden_y_denied,
    opposite_colors_ne hcProfile hiddenParityJoin hiddenX hiddenY _ _ 0 (hidden_fixed_colors 0),
    hidden_fixed_colors⟩

#print axioms hidden_mid_arc
#print axioms hidden_loop_entry
#print axioms hidden_loop_arc
#print axioms hidden_finish_row
#print axioms hidden_x_allowed
#print axioms hidden_y_denied
#print axioms hidden_replicate_snoc
#print axioms hidden_loop_trace
#print axioms hidden_physical_link
#print axioms hidden_link_cofinal
#print axioms parity_double_step
#print axioms parity_repeat_even
#print axioms parity_run_even
#print axioms parity_run_odd
#print axioms hidden_join_step
#print axioms hidden_join_run
#print axioms hidden_join_start
#print axioms hidden_join_accepts
#print axioms hidden_join_includes
#print axioms hidden_join_seed
#print axioms hidden_join_safe_image
#print axioms hidden_u_profile
#print axioms hidden_u_odd
#print axioms hidden_u_even
#print axioms hidden_v_reject
#print axioms hidden_join_not_closed
#print axioms hidden_y_not_cofinal_accepted
#print axioms hidden_fixed_colors
#print axioms hidden_two_color_control
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
