import OneEdgeClone
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Fusion196.Forward
open FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {N : Nat}

theorem clone_run_snoc (S : DFA N) (src : Fin N) (letter : Nat) (xs : List Nat) (q : Nat) :
    (edgeClone S src letter).run (edgeClone S src letter).start (xs++[q]) =
    if S.run S.start xs = src ∧ q=letter then extraState N
      else embedOld (S.run S.start (xs++[q])) := by
  have hp := quotient_run (edgeClone S src letter) S (cloneQuotient S src letter)
    (edgeClone S src letter).start xs
  change edgeProject S src letter ((edgeClone S src letter).run (edgeClone S src letter).start xs) =
    S.run (edgeProject S src letter (edgeClone S src letter).start) xs at hp
  rw [clone_project_start] at hp
  simp only [DFA.run_append,DFA.run_cons,DFA.run_nil]
  change (if edgeProject S src letter ((edgeClone S src letter).run (edgeClone S src letter).start xs) = src ∧ q=letter
      then extraState N else embedOld (S.step (edgeProject S src letter
        ((edgeClone S src letter).run (edgeClone S src letter).start xs)) q)) =
    (if S.run S.start xs = src ∧ q=letter then extraState N else embedOld (S.step (S.run S.start xs) q))
  rw [hp]

theorem compact_actual_pre : compact.run compact.start [6] = 6 := by decide +kernel
theorem compact_actual_post : compact.run compact.start [6,13] = 22 := by decide +kernel
theorem compact_bad_pre : compact.run compact.start [2,17,14,4,7] = 6 := by decide +kernel
theorem compact_bad_post : compact.run compact.start [2,17,14,4,7,12] = 22 := by decide +kernel
theorem compact_bad_alt_post : compact.run compact.start [2,17,14,4,7,12,9] = 22 := by decide +kernel

theorem actual_uncloned (src : Fin 223) (letter : Nat) (h : ¬ ((6:Fin 223)=src ∧ 13=letter)) :
    (edgeClone compact src letter).run (edgeClone compact src letter).start [6,13] = embedOld (22 : Fin 223) := by
  have he := clone_run_snoc compact src letter [6] 13
  change (edgeClone compact src letter).run (edgeClone compact src letter).start [6,13] =
    (if compact.run compact.start [6]=src ∧ 13=letter then extraState 223 else embedOld (compact.run compact.start [6,13])) at he
  rwa [compact_actual_pre,compact_actual_post,if_neg h] at he

theorem bad_uncloned (src : Fin 223) (letter : Nat) (h : ¬ ((6:Fin 223)=src ∧ 12=letter)) :
    (edgeClone compact src letter).run (edgeClone compact src letter).start [2,17,14,4,7,12] =
      embedOld (22 : Fin 223) := by
  have he := clone_run_snoc compact src letter [2,17,14,4,7] 12
  change (edgeClone compact src letter).run (edgeClone compact src letter).start [2,17,14,4,7,12] =
    (if compact.run compact.start [2,17,14,4,7]=src ∧ 12=letter then extraState 223 else
      embedOld (compact.run compact.start [2,17,14,4,7,12])) at he
  rwa [compact_bad_pre,compact_bad_post,if_neg h] at he

theorem alt_uncloned (src : Fin 223) (letter : Nat) (h : ¬ ((22:Fin 223)=src ∧ 9=letter)) :
    (edgeClone compact src letter).run (edgeClone compact src letter).start [2,17,14,4,7,12,9] =
      embedOld (22 : Fin 223) := by
  have he := clone_run_snoc compact src letter [2,17,14,4,7,12] 9
  change (edgeClone compact src letter).run (edgeClone compact src letter).start [2,17,14,4,7,12,9] =
    (if compact.run compact.start [2,17,14,4,7,12]=src ∧ 9=letter then extraState 223 else
      embedOld (compact.run compact.start [2,17,14,4,7,12,9])) at he
  rwa [compact_bad_post,compact_bad_alt_post,if_neg h] at he

def qAlt (i : Nat) : Nat :=
  if i=0 ∨ i=13 then 2 else if i=1 ∨ i=12 then 17 else if i=2 ∨ i=11 then 14 else
  if i=3 ∨ i=10 then 4 else if i=4 ∨ i=9 then 7 else if i=5 ∨ i=8 then 12 else 9

theorem qAlt_adm : Admissible 14 qAlt := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    omega

theorem alt_link : Link ⟨[2,17,14,4,7,12,9],none⟩ ⟨[5,15,9,9,15,5,0],none⟩ :=
  ⟨14,qAlt,qAlt_adm,by decide +kernel,by decide +kernel⟩

theorem alt_forbidden : ¬ learner54.accepts ⟨[5,15,9,9,15,5,0],none⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [5,15,9,9,15,5,0]) none = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)

theorem alt_clash_path : checkCounter (edgeClone compact 6 12) (edgeClone compact 6 12)
    ⟨[5,15,9,9,15,5,0],none⟩
    [.row 12 3,.row 34 22,.row 23 22,.row 1 6,.row 12 6,.row 34 223,.row 34 22] = true := by decide +kernel

theorem alt_conflict {K : Nat} (M : DFA K) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩) :
    M.run M.start [2,17,14,4,7,12,9] ≠ M.run M.start [6,13] := by
  intro he
  have hi := (image_inclusion M).2 ⟨hc,hseed⟩
  have h15 : M.accepts ⟨[15],some 16⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,hseed,seed_actual_link⟩))
  have h613 : M.accepts ⟨[6,13],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h15,actual_second_link⟩))
  have hbad : M.accepts ⟨[2,17,14,4,7,12,9],none⟩ := by
    change M.final (M.run M.start [2,17,14,4,7,12,9]) none = true
    rwa [he]
  have hb := hi _ ((exact_image M _).2 (Or.inr ⟨_,hbad,alt_link⟩))
  exact alt_forbidden ((learner_maximal M).1 hs _ hb)

/-- Complete symbolic exclusion of ALL single projected source-edge
    clones of compact223, including arbitrary Nat letters (not just 19
    legal letters). A single selected edge cannot separate both virtual
    last-edge types unless it selects the actual edge; that choice has
    the separate four-link obstruction. No arbitrary 224-state bound. -/
theorem no_any_single_edge_clone_relabel (src : Fin 223) (letter : Nat) (M : DFA 224)
    (hstep : ∀ a q, M.step a q = (edgeClone compact src letter).step a q) :
    checkSparseRepair M = false := by
  by_cases ha : (6 : Fin 223)=src ∧ 13=letter
  · obtain ⟨rfl,rfl⟩ := ha
    exact edge224_no_relabel M hstep
  · have hrun (a : Fin 224) (xs : List Nat) :
      M.run a xs = (edgeClone compact src letter).run a xs := by
      induction xs generalizing a with
      | nil => rfl
      | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
    have hz : M.start = (edgeClone compact src letter).start := Fin.ext rfl
    cases h : checkSparseRepair M with
    | false => rfl
    | true =>
      rw [checkSparseRepair_eq,checkRepair_iff] at h
      by_cases hb : (6 : Fin 223)=src ∧ 12=letter
      · have hc : ¬ ((22:Fin 223)=src ∧ 9=letter) := by
          intro he
          have hbad : 9=12 := he.2.trans hb.2.symm
          omega
        have he : M.run M.start [2,17,14,4,7,12,9] = M.run M.start [6,13] := by
          rw [hrun,hrun,hz,alt_uncloned src letter hc,actual_uncloned src letter ha]
        exact False.elim (alt_conflict M h.1 h.2.2 h.2.1 he)
      · have he : M.run M.start [2,17,14,4,7,12] = M.run M.start [6,13] := by
          rw [hrun,hrun,hz,bad_uncloned src letter hb,actual_uncloned src letter ha]
        exact False.elim (third_conflict M h.1 h.2.2 h.2.1 he)

#print axioms clone_run_snoc
#print axioms compact_actual_pre
#print axioms compact_actual_post
#print axioms compact_bad_pre
#print axioms compact_bad_post
#print axioms compact_bad_alt_post
#print axioms actual_uncloned
#print axioms bad_uncloned
#print axioms alt_uncloned
#print axioms qAlt_adm
#print axioms alt_link
#print axioms alt_forbidden
#print axioms alt_clash_path
#print axioms alt_conflict
#print axioms no_any_single_edge_clone_relabel
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
