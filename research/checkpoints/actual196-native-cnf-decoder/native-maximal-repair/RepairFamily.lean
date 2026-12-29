import RepairCandidate
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open NativeVendor ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
theorem tail5 : Walk (regularView 1) ⟨[5],some 18⟩ ⟨[11],some 16⟩ := by
  exact Walk.more _ _ 5 _ _ (by decide +kernel : Transition (regularView 1) 5 (regularView 12))
    (Walk.stop (regularView 12) (some 18) (by decide +kernel))
theorem extend_zero (k : Nat) (u v : Word) (h : Walk (regularView 1) u v) :
    Walk (regularView 1) ⟨List.replicate k 0 ++ u.pairs,u.center⟩
      ⟨List.replicate k 0 ++ v.pairs,v.center⟩ := by
  induction k with
  | zero => cases u; cases v; exact h
  | succ k ih =>
    exact Walk.more _ _ 0 _ _ (by decide +kernel : Transition (regularView 1) 0 (regularView 1)) ih
def inFamily (k : Nat) : Word := ⟨[7] ++ List.replicate k 0 ++ [5],some 18⟩
def outFamily (k : Nat) : Word := ⟨[14] ++ List.replicate k 0 ++ [11],some 16⟩
theorem family_link (k : Nat) : Link (inFamily k) (outFamily k) := by
  apply (link_iff _ _).2
  refine ⟨0,by decide,?_⟩
  exact Walk.more _ _ 7 _ _ (by decide +kernel : Transition (initial 0) 7 (regularView 1))
    (extend_zero k _ _ tail5)
theorem run_zeros (a : Fin 54) (h : learner54.step a 0 = a) (k : Nat) :
    learner54.run a (List.replicate k 0) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,DFA.run_cons,h,ih]
theorem family_input_state (k : Nat) :
    learner54.run learner54.start (inFamily k).pairs = learner54.run learner54.start [7] := by
  have h7 : learner54.step learner54.start 7 = 4 := by decide +kernel
  have h40 : learner54.step 4 0 = 4 := by decide +kernel
  have h45 : learner54.step 4 5 = 4 := by decide +kernel
  change learner54.run learner54.start (([7] ++ List.replicate k 0) ++ [5]) = _
  rw [DFA.run_append,DFA.run_append]
  change learner54.run (learner54.run (learner54.step learner54.start 7) (List.replicate k 0)) [5] =
    learner54.step learner54.start 7
  rw [h7,run_zeros 4 h40 k]
  exact h45
theorem family_output_state (k : Nat) : learner54.run learner54.start (outFamily k).pairs = 7 := by
  have h14 : learner54.step learner54.start 14 = 10 := by decide +kernel
  have h100 : learner54.step 10 0 = 29 := by decide +kernel
  have h290 : learner54.step 29 0 = 29 := by decide +kernel
  have h1011 : learner54.step 10 11 = 7 := by decide +kernel
  have h2911 : learner54.step 29 11 = 7 := by decide +kernel
  change learner54.run learner54.start (([14] ++ List.replicate k 0) ++ [11]) = _
  rw [DFA.run_append,DFA.run_append]
  change learner54.run (learner54.run (learner54.step learner54.start 14) (List.replicate k 0)) [11] = 7
  rw [h14]
  cases k with
  | zero => exact h1011
  | succ k =>
    have hh : learner54.run 10 (List.replicate (k+1) 0) = 29 := by
      rw [List.replicate_succ,DFA.run_cons,h100,run_zeros 29 h290 k]
    rw [hh]
    exact h2911
theorem family_output_forbidden (k : Nat) : ¬ learner54.accepts (outFamily k) := by
  intro h
  change learner54.final (learner54.run learner54.start (outFamily k).pairs) (some 16) = true at h
  rw [family_output_state] at h
  have he : learner54.final 7 (some 16) = false := by decide +kernel
  rw [he] at h
  contradiction
theorem family_repair_conflict {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩) (k : Nat) :
    M.run M.start (inFamily k).pairs ≠ M.run M.start [7] := by
  intro he
  have hacc : M.accepts (inFamily k) := by
    change M.final (M.run M.start (inFamily k).pairs) (some 18) = true
    rwa [he]
  have hnext : M.accepts (outFamily k) := ((image_inclusion M).2 ⟨hc,hseed⟩) _
    ((exact_image M _).2 (Or.inr ⟨_,hacc,family_link k⟩))
  exact family_output_forbidden k ((learner_maximal M).1 hs _ hnext)
theorem family_head (k : Nat) : (inFamily k).pairs.head? = ([7] : List Nat).head? := rfl
theorem family_len (k : Nat) : (inFamily k).pairs.length = k+2 := by simp [inFamily]
/-- Arbitrary finite refinements by first letter and length residue, restricted
to the exact preimage filter skeleton, still identify a forbidden input
prefix with the seed. This does not address arbitrary DFA transitions. -/
theorem no_head_length_repair {N : Nat} (M : DFA N) (m : Nat) (hm : 0<m)
    (hobs : ∀ xs ys : List Nat,
      learner54.run learner54.start xs = learner54.run learner54.start ys →
      xs.head? = ys.head? → xs.length%m = ys.length%m →
      M.run M.start xs = M.run M.start ys) : checkSparseRepair M = false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hn := family_repair_conflict M h.1 h.2.2 h.2.1 (m-1)
    apply False.elim (hn (hobs _ _ (family_input_state _) (family_head _) ?_))
    rw [family_len]
    have he : m-1+2 = 1+m := by omega
    rw [he,Nat.add_mod_right]
    rfl
#print axioms tail5
#print axioms extend_zero
#print axioms family_link
#print axioms run_zeros
#print axioms family_input_state
#print axioms family_output_state
#print axioms family_output_forbidden
#print axioms family_repair_conflict
#print axioms family_head
#print axioms family_len
#print axioms no_head_length_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
