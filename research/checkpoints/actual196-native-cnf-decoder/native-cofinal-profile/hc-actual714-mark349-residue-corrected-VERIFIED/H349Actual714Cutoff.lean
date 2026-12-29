import H349PredResidue
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

theorem h349_alt_residue_loop : MixedArc hcProfile hcProfile h3aN3 h3aN3 1 2 := by decide +kernel

def h349AltIn (k n : Nat) : List Nat :=
  ([1,10,1]++List.replicate k 1)++List.replicate n 0
def h349AltOut (k n : Nat) : List Nat :=
  ([3,0,3]++List.replicate k 2)++List.replicate n 0
def h349AltU (k n : Nat) : Word := ⟨h349AltIn k n,slotCenter 4⟩
def h349AltV (k n : Nat) : Word := ⟨h349AltOut k n,slotCenter 7⟩

theorem h349AltTrace (k n : Nat) :
    MixedTrace hcProfile hcProfile h3aN3 (h349AltIn k n) (h349AltOut k n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3aArc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3aArc1
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3aArc2
  have t4 := h3r_repeat_unit t3 h349_alt_residue_loop k
  have t5 := h3r_repeat_unit t4 h3aArc3 n
  simpa only [h349AltIn,h349AltOut,List.append_assoc,List.append_nil] using t5

theorem h349AltFamily (k : Nat) :
    H3RFamily (h349AltU k) (h349AltV k) h3iAlt h3aDeniedZero := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h349AltTrace k n) (4 : Fin 11) h3aRowGZero h3a_finGZero
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h349AltU,h349AltV,h3aRowGZero,Option.toList,List.append_nil] using hl
  · simpa only [h349AltV,h3aRowGZero,Option.toList,List.append_nil,DFA.run_nil] using hy

theorem h34_step_one (s : Fin 4) : h34Group.step s 1=s := by
  revert s; decide +kernel
theorem h34_step_two (s : Fin 4) : h34Group.step s 2=s := by
  revert s; decide +kernel

theorem h34_replicate_fixed (q : Nat) (h : ∀ s, h34Group.step s q=s)
    (s : Fin 4) (n : Nat) : h34Group.run s (List.replicate n q)=s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,DFA.run_cons,h,ih]

theorem h349AltMark (k n : Nat) :
    h34Group.run h34Group.start (h349AltU k n).pairs=0 ∧
    h34Group.run h34Group.start (h349AltV k n).pairs=0 := by
  constructor
  · change h34Group.run h34Group.start (([1,10,1]++List.replicate k 1)++List.replicate n 0)=0
    rw [DFA.run_append,DFA.run_append,h34_replicate_fixed 1 h34_step_one,h34_replicate_zero]
    decide
  · change h34Group.run h34Group.start (([3,0,3]++List.replicate k 2)++List.replicate n 0)=0
    rw [DFA.run_append,DFA.run_append,h34_replicate_fixed 2 h34_step_two,h34_replicate_zero]
    decide

theorem replicate_sum_exact (q n : Nat) : (List.replicate n q).sum=n*q := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem h349AltSum (k n : Nat) :
    (h349AltU k n).pairs.sum=12+k ∧ (h349AltV k n).pairs.sum=6+2*k := by
  constructor <;>
    simp only [h349AltU,h349AltV,h349AltIn,h349AltOut,pair_sum_append,replicate_sum_exact,
      List.sum_cons,List.sum_nil,Nat.add_zero,Nat.mul_one,Nat.mul_zero] <;> omega

theorem h349AltLen (k n : Nat) : (h349AltU k n).pairs.length=3+k+n := by
  simp [h349AltU,h349AltIn] <;> omega

def altDeniedResidue (s : Fin 9) : Fin 9 :=
  ⟨(2*s.val)%9,Nat.mod_lt _ (by decide)⟩

/-- All nine source residues of alternate mark00 reach directly
    denied compact23, with exactly forced target residue 2s mod9. -/
theorem h349AltEdge (s : Fin 9) (r : Fin 2) :
    ∀ B, ActionTailEdge h349Group B (h3iAlt,r,pack (0 : Fin 4) s)
      (h3aDeniedZero,cellParity r h3iAlt.2 h3aDeniedZero.2,pack (0 : Fin 4) (altDeniedResidue s)) := by
  obtain ⟨k,_,hk⟩ := parikh_shift_residue 9 12 s.val 0 (by decide) s.isLt
  have hs : ∀ n, weighted9Group.run weighted9Group.start (h349AltU k n).pairs=s := by
    intro n
    apply Fin.ext
    rw [weighted9_run,(h349AltSum k n).1]
    change (0+(12+k))%9=s.val
    simpa only [Nat.zero_add] using hk
  have ht : ∀ n, weighted9Group.run weighted9Group.start (h349AltV k n).pairs=altDeniedResidue s := by
    intro n
    have h := original_link_mod9_center (h349AltFamily k n).1
    rw [(h349AltFamily k n).2.2.1,(h349AltFamily k n).2.2.2.2] at h
    have hc4 : foldedCenterHalf (slotCenter h3iAlt.2.val)=3 := by decide
    have hc7 : foldedCenterHalf (slotCenter h3aDeniedZero.2.val)=6 := by decide
    rw [hc4,hc7] at h
    have hs' := weighted9_run weighted9Group.start (h349AltU k n).pairs
    rw [hs n] at hs'
    change s.val=(0+(h349AltU k n).pairs.sum)%9 at hs'
    apply Fin.ext
    rw [weighted9_run]
    change (0+(h349AltV k n).pairs.sum)%9=(2*s.val)%9
    omega
  have hlen : ∀ n, n≤(h349AltU k n).pairs.length := by
    intro n
    rw [h349AltLen]
    omega
  apply cofinal_family_signature_edge h349Group _ _ _ _ (h349AltFamily k) hlen r _ _
  intro B
  obtain ⟨n,hn,hr⟩ := parikh_shift_residue 2 (3+k) r.val B (by decide) r.isLt
  refine ⟨n,hn,?_⟩
  change (parityOf (h349AltU k n).pairs.length,h349Group.run h349Group.start (h349AltU k n).pairs,
    h349Group.run h349Group.start (h349AltV k n).pairs) =
      (r,pack (0 : Fin 4) s,pack (0 : Fin 4) (altDeniedResidue s))
  rw [h349_run,h349_run,(h349AltMark k n).1,(h349AltMark k n).2,hs n,ht n]
  have he : parityOf (h349AltU k n).pairs.length=r := by
    apply Fin.ext
    change (h349AltU k n).pairs.length%2=r.val
    rwa [h349AltLen]
  rw [he]

theorem h349_denied_pointwise (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (r : Fin 2) (g : Fin 36) :
    ActionFiberRejected h349Group M B h3aDeniedZero r g := by
  intro u hu hq huc _ _ ha
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  exact Bool.false_ne_true (h3a_denied_full_zero.symm.trans
    (long_allowed hcProfile M B h3aDeniedZero hsub ⟨u,hu,hq,huc,ha⟩))

/-- All 36 source states, both actual physical parities are rejected
    at the original B in this selected HC predecessor. Each path uses
    its forced target residue, not arbitrary target-state choice. -/
theorem h349_pred_pointwise (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h349Group M B) (r : Fin 2) (g : Fin 36) :
    ActionFiberRejected h349Group M B h3iPred r g := by
  let r' := cellParity r h3iPred.2 h3iAlt.2
  let r'' := cellParity r' h3iAlt.2 h3aDeniedZero.2
  let s := predAltResidue (unpack (N := 4) weighted9Group.positive g).2
  have h0 := h349Pred_all_source_states r g B
  have h1 := h349AltEdge s r' B
  have hp : ActionTailPath h349Group B (h3iPred,r,g)
    (h3aDeniedZero,r'',pack (0 : Fin 4) (altDeniedResidue s)) :=
    .cons h0 (.cons h1 (.refl _))
  exact action_reject_back_path h349Group M B hc hs hobs hp
    (h349_denied_pointwise M B hc hsafe hs r'' _)

theorem actual714_h349_state : h349Group.run h349Group.start (actualWord 714).pairs=34 := by
  rw [h349_run,actual714_h34_state,actual714_weighted9]
  decide

/-- Exact actual t714 contradiction for the 36-state observer,
    only at an original factoring cutoff B≤154. -/
theorem no_original_hc_mark349_cutoff154 (M : DFA J) (B : Nat) (hB : B≤154)
    (hobs : TailActionRefines h349Group M B) : Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  have hlen : B≤(actualWord 714).pairs.length := by rw [actual714_signature.1]; exact hB
  have hpar : (actualWord 714).pairs.length%2=(0 : Fin 2).val := by rw [actual714_signature.1]; decide
  exact h349_pred_pointwise M B hc hsafe hs hobs 0 34
    (actualWord 714) hlen actual714_signature.2.1 actual714_signature.2.2.1 hpar actual714_h349_state
    (actual_accepts_every M hc hs 714)

#print axioms h349_alt_residue_loop
#print axioms h349AltIn
#print axioms h349AltOut
#print axioms h349AltU
#print axioms h349AltV
#print axioms h349AltTrace
#print axioms h349AltFamily
#print axioms h34_step_one
#print axioms h34_step_two
#print axioms h34_replicate_fixed
#print axioms h349AltMark
#print axioms replicate_sum_exact
#print axioms h349AltSum
#print axioms h349AltLen
#print axioms altDeniedResidue
#print axioms h349AltEdge
#print axioms h349_denied_pointwise
#print axioms h349_pred_pointwise
#print axioms actual714_h349_state
#print axioms no_original_hc_mark349_cutoff154
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
