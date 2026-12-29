import HCWeightedModPred
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Exact integer defect of the already checked residue-tuning
    alternate family, for every literal 1->2 repeat and zero pump. -/
theorem hMAltExactDefect (k n : Nat) :
    (h349AltV k n).pairs.sum+18=2*(h349AltU k n).pairs.sum := by
  rw [(h349AltSum k n).1,(h349AltSum k n).2]
  omega

/-- For EVERY positive modulus and prescribed alternate mark00 source
    residue, tune using the original literal 1->2 selfloop and reach
    the directly denied target with the actual compatible residue.
    Both actual source parities, fixed original terminal centers. -/
theorem hMAltEdge (m : Nat) (hm : 0<m) (s : Fin m) (r : Fin 2) :
    ∃ t : Fin m, (t.val+18)%m=(2*s.val)%m ∧ ∀ B,
      ActionTailEdge (h34MGroup m hm) B (h3iAlt,r,pack (0 : Fin 4) s)
        (h3aDeniedZero,cellParity r h3iAlt.2 h3aDeniedZero.2,pack (0 : Fin 4) t) := by
  obtain ⟨k,_,hk⟩ := parikh_shift_residue m 12 s.val 0 hm s.isLt
  let t : Fin m := ⟨(6+2*k)%m,Nat.mod_lt _ hm⟩
  have hs : ∀ n, (weightedModGroup m hm).run (weightedModGroup m hm).start (h349AltU k n).pairs=s := by
    intro n
    apply Fin.ext
    rw [weightedMod_start_run,(h349AltSum k n).1]
    exact hk
  have ht : ∀ n, (weightedModGroup m hm).run (weightedModGroup m hm).start (h349AltV k n).pairs=t := by
    intro n
    apply Fin.ext
    rw [weightedMod_start_run,(h349AltSum k n).2]
  refine ⟨t,?_,?_⟩
  · have hd := hMAltExactDefect k 0
    rw [(h349AltSum k 0).1,(h349AltSum k 0).2] at hd
    change (((6+2*k)%m)+18)%m=(2*s.val)%m
    rw [Nat.mod_add_mod,hd,←Nat.mul_mod_mod,hk]
  · have hlen : ∀ n, n≤(h349AltU k n).pairs.length := by
      intro n
      rw [h349AltLen]
      omega
    apply cofinal_family_signature_edge (h34MGroup m hm) _ _ _ _ (h349AltFamily k) hlen r _ _
    intro B
    obtain ⟨n,hn,hr⟩ := parikh_shift_residue 2 (3+k) r.val B (by decide) r.isLt
    refine ⟨n,hn,?_⟩
    change (parityOf (h349AltU k n).pairs.length,(h34MGroup m hm).run (h34MGroup m hm).start (h349AltU k n).pairs,
      (h34MGroup m hm).run (h34MGroup m hm).start (h349AltV k n).pairs) =
        (r,pack (0 : Fin 4) s,pack (0 : Fin 4) t)
    rw [h34M_run,h34M_run,(h349AltMark k n).1,(h349AltMark k n).2,hs n,ht n]
    have he : parityOf (h349AltU k n).pairs.length=r := by
      apply Fin.ext
      change (h349AltU k n).pairs.length%2=r.val
      rwa [h349AltLen]
    rw [he]

/-- Direct denial depends on the true HC compact state, not on
    the auxiliary finite observer or its size. -/
theorem hM_denied_pointwise (m : Nat) (hm : 0<m) (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (r : Fin 2) (g : Fin (4*m)) :
    ActionFiberRejected (h34MGroup m hm) M B h3aDeniedZero r g := by
  intro u hu hq huc _ _ ha
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  exact Bool.false_ne_true (h3a_denied_full_zero.symm.trans
    (long_allowed hcProfile M B h3aDeniedZero hsub ⟨u,hu,hq,huc,ha⟩))

/-- Uniform arbitrary positive m, ALL 4*m source observer states
    and both physical parities at this exact selected HC predecessor.
    The intermediate modulus residue is the actual compatible
    one produced by the first original family. -/
theorem hM_pred_pointwise (m : Nat) (hm : 0<m) (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines (h34MGroup m hm) M B) (r : Fin 2) (g : Fin (4*m)) :
    ActionFiberRejected (h34MGroup m hm) M B h3iPred r g := by
  let r' := cellParity r h3iPred.2 h3iAlt.2
  let r'' := cellParity r' h3iAlt.2 h3aDeniedZero.2
  obtain ⟨s,_,he0⟩ := hMPred_all_source_states m hm r g
  obtain ⟨t,_,he1⟩ := hMAltEdge m hm s r'
  have hp : ActionTailPath (h34MGroup m hm) B (h3iPred,r,g)
    (h3aDeniedZero,r'',pack (0 : Fin 4) t) :=
    .cons (he0 B) (.cons (he1 B) (.refl _))
  exact action_reject_back_path (h34MGroup m hm) M B hc hs hobs hp
    (hM_denied_pointwise m hm M B hc hsafe hs r'' _)

theorem actual714_pair_sum_exact : (actualWord 714).pairs.sum=1420 := by
  rw [actual714_original_word]
  decide +kernel

theorem actual714_weightedMod (m : Nat) (hm : 0<m) :
    (weightedModGroup m hm).run (weightedModGroup m hm).start (actualWord 714).pairs=
      ⟨1420%m,Nat.mod_lt _ hm⟩ := by
  apply Fin.ext
  rw [weightedMod_start_run,actual714_pair_sum_exact]

/-- Every POSITIVE modulus simultaneously, original actual iterate714
    and the fixed finite marked-product factorization at B≤154.
    This is not a claim about arbitrary finite observers, arbitrary
    larger B, or the unrestricted finite-DFA theorem. -/
theorem no_original_hc_mark34_weightedMod_cutoff154
    (m : Nat) (hm : 0<m) (M : DFA J) (B : Nat) (hB : B≤154)
    (hobs : TailActionRefines (h34MGroup m hm) M B) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  have hlen : B≤(actualWord 714).pairs.length := by rw [actual714_signature.1]; exact hB
  have hpar : (actualWord 714).pairs.length%2=(0 : Fin 2).val := by rw [actual714_signature.1]; decide
  exact hM_pred_pointwise m hm M B hc hsafe hs hobs 0
    ((h34MGroup m hm).run (h34MGroup m hm).start (actualWord 714).pairs)
    (actualWord 714) hlen actual714_signature.2.1 actual714_signature.2.2.1 hpar rfl
    (actual_accepts_every M hc hs 714)

#print axioms hMAltExactDefect
#print axioms hMAltEdge
#print axioms hM_denied_pointwise
#print axioms hM_pred_pointwise
#print axioms actual714_pair_sum_exact
#print axioms actual714_weightedMod
#print axioms no_original_hc_mark34_weightedMod_cutoff154
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
