import RepairFamily
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open NativeVendor ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
theorem extend_five (k : Nat) (u v : Word) (h : Walk (regularView 1) u v) :
    Walk (regularView 1) ⟨List.replicate k 5 ++ u.pairs,u.center⟩
      ⟨List.replicate k 10 ++ v.pairs,v.center⟩ := by
  induction k with
  | zero => cases u; cases v; exact h
  | succ k ih =>
    exact Walk.more _ _ 5 _ _ (by decide +kernel : Transition (regularView 1) 5 (regularView 1)) ih
def fiveIn (k : Nat) : Word := ⟨[7] ++ List.replicate k 5 ++ [5],some 18⟩
def fiveOut (k : Nat) : Word := ⟨[14] ++ List.replicate k 10 ++ [11],some 16⟩
theorem five_link (k : Nat) : Link (fiveIn k) (fiveOut k) := by
  refine (link_iff _ _).2 ⟨0,by decide,?_⟩
  exact Walk.more _ _ 7 _ _ (by decide +kernel : Transition (initial 0) 7 (regularView 1))
    (extend_five k _ _ tail5)
theorem run_replicate_fixed (a : Fin 54) (q : Nat) (h : learner54.step a q = a) (k : Nat) :
    learner54.run a (List.replicate k q) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,DFA.run_cons,h,ih]
theorem five_input_state (k : Nat) :
    learner54.run learner54.start (fiveIn k).pairs = learner54.run learner54.start [7] := by
  have h7 : learner54.step learner54.start 7 = 4 := by decide +kernel
  have h45 : learner54.step 4 5 = 4 := by decide +kernel
  change learner54.run learner54.start (([7] ++ List.replicate k 5) ++ [5]) = _
  rw [DFA.run_append,DFA.run_append]
  change learner54.run (learner54.run (learner54.step learner54.start 7) (List.replicate k 5)) [5] =
    learner54.step learner54.start 7
  rw [h7,run_replicate_fixed 4 5 h45 k]
  exact h45
theorem five_output_state (k : Nat) : learner54.run learner54.start (fiveOut k).pairs = 7 := by
  have h14 : learner54.step learner54.start 14 = 10 := by decide +kernel
  have h1010 : learner54.step 10 10 = 6 := by decide +kernel
  have h610 : learner54.step 6 10 = 6 := by decide +kernel
  have h1011 : learner54.step 10 11 = 7 := by decide +kernel
  have h611 : learner54.step 6 11 = 7 := by decide +kernel
  change learner54.run learner54.start (([14] ++ List.replicate k 10) ++ [11]) = _
  rw [DFA.run_append,DFA.run_append]
  change learner54.run (learner54.run (learner54.step learner54.start 14) (List.replicate k 10)) [11] = 7
  rw [h14]
  cases k with
  | zero => exact h1011
  | succ k =>
    have hh : learner54.run 10 (List.replicate (k+1) 10) = 6 := by
      rw [List.replicate_succ,DFA.run_cons,h1010,run_replicate_fixed 6 10 h610 k]
    rw [hh]
    exact h611
theorem five_output_forbidden (k : Nat) : ¬ learner54.accepts (fiveOut k) := by
  intro h
  change learner54.final (learner54.run learner54.start (fiveOut k).pairs) (some 16) = true at h
  rw [five_output_state] at h
  have he : learner54.final 7 (some 16) = false := by decide +kernel
  rw [he] at h
  contradiction
theorem five_repair_conflict {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩) (k : Nat) :
    M.run M.start (fiveIn k).pairs ≠ M.run M.start [7] := by
  intro he
  have hacc : M.accepts (fiveIn k) := by
    change M.final (M.run M.start (fiveIn k).pairs) (some 18) = true
    rwa [he]
  have hnext : M.accepts (fiveOut k) := ((image_inclusion M).2 ⟨hc,hseed⟩) _
    ((exact_image M _).2 (Or.inr ⟨_,hacc,five_link k⟩))
  exact five_output_forbidden k ((learner_maximal M).1 hs _ hnext)
theorem five_count (q k : Nat) :
    (fiveIn k).pairs.count q = ([7] : List Nat).count q + if q = 5 then k+1 else 0 := by
  simp only [fiveIn,List.count_append,List.count_replicate,List.count_cons,List.count_nil]
  by_cases hq : q=5
  · subst q
    simp
  · have hb : (5 == q) = false := by simp [Ne.symm hq]
    simp [hq,hb]
theorem five_mods (d : Nat → Nat) (hd : 0<d 5) (q : Nat) :
    (fiveIn (d 5-1)).pairs.count q % d q = ([7] : List Nat).count q % d q := by
  rw [five_count]
  by_cases hq : q = 5
  · subst q
    simp only [if_pos rfl,if_true]
    rw [show d 5-1+1=d 5 by omega,Nat.add_mod_right]
  · simp [hq]
/-- Any observation refining just the base state by symbol count residues,
with arbitrary independent per-letter moduli, is still inadequate. -/
theorem no_parikh_mod_repair {N : Nat} (M : DFA N) (d : Nat → Nat) (hd : 0<d 5)
    (hobs : ∀ xs ys : List Nat,
      learner54.run learner54.start xs = learner54.run learner54.start ys →
      (∀ q, xs.count q % d q = ys.count q % d q) →
      M.run M.start xs = M.run M.start ys) : checkSparseRepair M = false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    exact False.elim (five_repair_conflict M h.1 h.2.2 h.2.1 (d 5-1)
      (hobs _ _ (five_input_state _) (five_mods d hd)))
#print axioms extend_five
#print axioms five_link
#print axioms run_replicate_fixed
#print axioms five_input_state
#print axioms five_output_state
#print axioms five_output_forbidden
#print axioms five_repair_conflict
#print axioms five_count
#print axioms five_mods
#print axioms no_parikh_mod_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
