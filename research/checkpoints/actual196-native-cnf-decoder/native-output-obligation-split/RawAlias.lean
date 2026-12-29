import MaskSplit
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {K : Nat}
def activeFrom (P : DFA K) (s : List (PreCell K)) (xs : List Nat) : List (PreCell K) :=
  xs.foldl (nextSet P) s
def active (P : DFA K) (xs : List Nat) : List (PreCell K) := activeFrom P [init P] xs
theorem run_read (P : DFA K) (s : Fin (count K)) (A : List (PreCell K))
    (h : ∀ a, preRead P s a = true ↔ a ∈ A) (xs : List Nat) (a : PreCell K) :
    preRead P ((maskFilter P).run s xs) a = true ↔ a ∈ activeFrom P A xs := by
  induction xs generalizing s A with
  | nil => exact h a
  | cons q qs ih =>
    rw [DFA.run_cons]
    change preRead P ((maskFilter P).run (maskStep P s q) qs) a = true ↔
      a ∈ activeFrom P (nextSet P A q) qs
    apply ih
    intro b
    rw [maskStep_iff,nextSet_mem]
    exact exists_congr (fun a => and_congr (h a) Iff.rfl)
theorem active_iff (P : DFA K) (xs : List Nat) (a : PreCell K) :
    preRead P ((maskFilter P).run (maskFilter P).start xs) a = true ↔ a ∈ active P xs :=
  run_read P _ _ (fun a => (preRead_init P a).trans List.mem_singleton.symm) xs a
theorem maskStep_eq (P : DFA K) (s t : Fin (count K)) (q r : Nat)
    (h : ∀ a, preRead P (maskStep P s q) a = preRead P (maskStep P t r) a) :
    maskStep P s q = maskStep P t r := by
  unfold maskStep
  congr 1
  funext b
  cases b with
  | row i a =>
    have hh := h (i,a)
    simpa [preRead,maskStep,read_index] using hh
  | extra => rfl
  | seven => rfl
theorem active_alias (P : DFA K) (xs ys : List Nat) (q r : Nat)
    (h : active P (xs++[q]) = active P (ys++[r])) :
    (maskFilter P).run (maskFilter P).start (xs++[q]) =
    (maskFilter P).run (maskFilter P).start (ys++[r]) := by
  rw [DFA.run_append,DFA.run_append]
  change maskStep P ((maskFilter P).run (maskFilter P).start xs) q =
    maskStep P ((maskFilter P).run (maskFilter P).start ys) r
  apply maskStep_eq
  intro a
  apply Bool.eq_iff_iff.mpr
  have h1 := active_iff P (xs++[q]) a
  have h2 := active_iff P (ys++[r]) a
  rw [DFA.run_append] at h1 h2
  rw [h] at h1
  exact h1.trans h2.symm
theorem active_same_step (P Q : DFA K) (h : ∀ a q, P.step a q = Q.step a q)
    (xs : List Nat) : active P xs = active Q xs := by
  have hs : P.start = Q.start := Fin.ext rfl
  have hn (A : List (PreCell K)) (q : Nat) : nextSet P A q = nextSet Q A q := by
    have hm : (fun a => preMove P a q) = (fun a => preMove Q a q) := by
      funext a
      unfold preMove
      split
      · have hr : fromRow P a.2 = fromRow Q a.2 := by
          funext r
          unfold fromRow
          split
          · rw [h]
          · rfl
        rw [hr]
      · rfl
    unfold nextSet
    rw [hm]
  have ha (A : List (PreCell K)) (xs : List Nat) : activeFrom P A xs = activeFrom Q A xs := by
    induction xs generalizing A with
    | nil => rfl
    | cons q qs ih =>
      change activeFrom P (nextSet P A q) qs = activeFrom Q (nextSet Q A q) qs
      rw [hn,ih]
  unfold active
  have hi : init P = init Q := Prod.ext rfl hs
  rw [hi,ha]
theorem seed_active_alias : active learner54 [6,7] = active learner54 [7] := by decide +kernel
theorem seed_base_alias : learner54.run learner54.start [6,7] = learner54.run learner54.start [7] := by decide +kernel
theorem seed_mask_alias (P : DFA 54) (h : ∀ a q, P.step a q = learner54.step a q) :
    (maskFilter P).run (maskFilter P).start [6,7] = (maskFilter P).run (maskFilter P).start [7] := by
  have ha : active P [6,7] = active P [7] := by
    rw [active_same_step P learner54 h,active_same_step P learner54 h,seed_active_alias]
  exact active_alias P [6] [] 7 7 ha
def qFirst (i : Nat) : Nat := if i=0 ∨ i=4 then 6 else if i=2 then 18 else 7
def qSecond (i : Nat) : Nat := if i=0 ∨ i=4 then 12 else if i=2 then 16 else 15
theorem qFirst_adm : FoldedDecimal.Admissible 5 qFirst := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have hh : i=2 := by omega
    subst i
    decide
theorem qSecond_adm : FoldedDecimal.Admissible 5 qSecond := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have hh : i=2 := by omega
    subst i
    decide
theorem raw_first_link : Link ⟨[6,7],some 18⟩ ⟨[12,15],some 16⟩ :=
  ⟨5,qFirst,qFirst_adm,by decide +kernel,by decide +kernel⟩
theorem raw_second_link : Link ⟨[12,15],some 16⟩ ⟨[3,9,13],none⟩ :=
  ⟨5,qSecond,qSecond_adm,by decide +kernel,by decide +kernel⟩
theorem raw_final_forbidden : ¬ learner54.accepts ⟨[3,9,13],none⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [3,9,13]) none = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)
theorem raw_seed_conflict {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩) : M.run M.start [6,7] ≠ M.run M.start [7] := by
  intro he
  have ha : M.accepts ⟨[6,7],some 18⟩ := by
    change M.final (M.run M.start [6,7]) (some 18) = true
    rwa [he]
  have hi := (image_inclusion M).2 ⟨hc,hseed⟩
  have hb : M.accepts ⟨[12,15],some 16⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,ha,raw_first_link⟩))
  have hc' : M.accepts ⟨[3,9,13],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,hb,raw_second_link⟩))
  exact raw_final_forbidden ((learner_maximal M).1 hs _ hc')
/-- Even all one-image output predicates on the original 54-state transition
skeleton simultaneously cannot distinguish this seed alias. The next split
must use additional ordered state information beyond these first-layer masks. -/
theorem no_one_layer_repair {N : Nat} (M : DFA N)
    (hobs : ∀ xs ys : List Nat,
      learner54.run learner54.start xs = learner54.run learner54.start ys →
      (∀ P : DFA 54, (∀ a q, P.step a q = learner54.step a q) →
        (maskFilter P).run (maskFilter P).start xs = (maskFilter P).run (maskFilter P).start ys) →
      M.run M.start xs = M.run M.start ys) : checkSparseRepair M = false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    exact False.elim (raw_seed_conflict M h.1 h.2.2 h.2.1
      (hobs _ _ seed_base_alias seed_mask_alias))
#print axioms run_read
#print axioms active_iff
#print axioms maskStep_eq
#print axioms active_alias
#print axioms active_same_step
#print axioms seed_active_alias
#print axioms seed_base_alias
#print axioms seed_mask_alias
#print axioms qFirst_adm
#print axioms qSecond_adm
#print axioms raw_first_link
#print axioms raw_second_link
#print axioms raw_final_forbidden
#print axioms raw_seed_conflict
#print axioms no_one_layer_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
