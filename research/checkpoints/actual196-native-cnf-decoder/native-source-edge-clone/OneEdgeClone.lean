import Depth3CompactResult
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Fusion196.Forward
open FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {N : Nat}

def embedOld (a : Fin N) : Fin (N+1) := ⟨a.val,by have := a.isLt; omega⟩
def extraState (N : Nat) : Fin (N+1) := ⟨N,by omega⟩
def edgeProject (S : DFA N) (src : Fin N) (letter : Nat) (a : Fin (N+1)) : Fin N :=
  if h : a.val<N then ⟨a.val,h⟩ else S.step src letter

/-- One additional state remembers whether the most recent input
    transition was precisely the selected projected edge. The old source
    skeleton remains available as a quotient under every word. -/
def edgeClone (S : DFA N) (src : Fin N) (letter : Nat) : DFA (N+1) where
  positive := Nat.succ_pos _
  step a q := if edgeProject S src letter a = src ∧ q=letter then extraState N
    else embedOld (S.step (edgeProject S src letter a) q)
  final a c := S.final (edgeProject S src letter a) c

theorem project_old (S : DFA N) (src a : Fin N) (letter : Nat) :
    edgeProject S src letter (embedOld a) = a := by
  unfold edgeProject embedOld
  simp [a.isLt]

theorem project_extra (S : DFA N) (src : Fin N) (letter : Nat) :
    edgeProject S src letter (extraState N) = S.step src letter := by
  simp [edgeProject,extraState]

theorem clone_project_start (S : DFA N) (src : Fin N) (letter : Nat) :
    edgeProject S src letter (edgeClone S src letter).start = S.start := by
  have h : (edgeClone S src letter).start = embedOld S.start := Fin.ext rfl
  rw [h,project_old]

theorem clone_project_step (S : DFA N) (src : Fin N) (letter : Nat) (a : Fin (N+1)) (q : Nat) :
    edgeProject S src letter ((edgeClone S src letter).step a q) =
      S.step (edgeProject S src letter a) q := by
  change edgeProject S src letter (if edgeProject S src letter a = src ∧ q=letter then extraState N
    else embedOld (S.step (edgeProject S src letter a) q)) = S.step (edgeProject S src letter a) q
  by_cases h : edgeProject S src letter a = src ∧ q=letter
  · rw [if_pos h,project_extra,h.1,h.2]
  · simp only [if_neg h,project_old]

def cloneQuotient (S : DFA N) (src : Fin N) (letter : Nat) : SelectorQuotient (edgeClone S src letter) S where
  map := edgeProject S src letter
  initial := clone_project_start S src letter
  step := clone_project_step S src letter
  final _ _ := rfl

theorem clone_language (S : DFA N) (src : Fin N) (letter : Nat) (w : Word) :
    (edgeClone S src letter).accepts w ↔ S.accepts w :=
  quotient_accepts _ _ (cloneQuotient S src letter) w

/-- With a surjective original-state projection, any actual split of a
    fiber requires at least one additional state. No claim of minimality
    among arbitrary unprojected 196 certificates is made. -/
theorem fiber_split_extra {K : Nat} (p : Fin K → Fin N)
    (hsur : ∀ a, ∃ b, p b=a) (u v : Fin K) (hp : p u=p v) (hne : u≠v) : N+1≤K := by
  classical
  let f : Fin N → Fin K := fun a => if a=p u then u else Classical.choose (hsur a)
  have hf (a : Fin N) : p (f a)=a := by
    unfold f
    split
    · next h => exact h.symm
    · exact Classical.choose_spec (hsur a)
  have huv (a : Fin N) : f a≠v := by
    intro h
    have he : a=p u := (hf a).symm.trans ((congrArg p h).trans hp.symm)
    have hu : f a=u := by simp [f,he]
    exact hne (hu.symm.trans h)
  let g : Fin (N+1) → Fin K := fun i => if h : i.val<N then f ⟨i.val,h⟩ else v
  apply fin_injective_le (N+1) K g
  intro i j he
  unfold g at he
  split at he <;> split at he
  · next hi hj =>
    apply Fin.ext
    exact congrArg (fun a : Fin N => a.val) ((hf ⟨i.val,hi⟩).symm.trans ((congrArg p he).trans (hf ⟨j.val,hj⟩)))
  · exact False.elim (huv _ he)
  · exact False.elim (huv _ he.symm)
  · next hi hj =>
    apply Fin.ext
    have hi' := i.isLt
    have hj' := j.isLt
    omega

def edge224 : DFA 224 := edgeClone compact 6 13

theorem edge224_seed : edge224.accepts ⟨[7],some 18⟩ :=
  (clone_language compact 6 13 _).2 compact_seed

theorem edge224_image_safe : Safe (image edge224) := by
  intro L q ha hw
  exact compact_image_safe L q ha (image_mono (fun w h => (clone_language compact 6 13 w).1 h) _ hw)

theorem edge224_old_split :
    edge224.run edge224.start [6,13] ≠ edge224.run edge224.start [2,17,14,4,7,12] := by decide +kernel

theorem edge224_alias1 :
    edge224.run edge224.start [6,13] = edge224.run edge224.start [1,5,13] := by decide +kernel

theorem edge224_alias2 :
    edge224.run edge224.start [2,11,7] = edge224.run edge224.start [2,15,2] := by decide +kernel

def qEdge1 (i : Nat) : Nat := if i=0 ∨ i=5 then 1 else if i=1 ∨ i=4 then 5 else 13
def qEdge2 (i : Nat) : Nat := if i=0 ∨ i=5 then 2 else if i=1 ∨ i=4 then 15 else 2
theorem qEdge1_adm : Admissible 6 qEdge1 := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    omega
theorem qEdge2_adm : Admissible 6 qEdge2 := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    omega

theorem edge_link1 : Link ⟨[1,5,13],none⟩ ⟨[2,11,7],none⟩ :=
  ⟨6,qEdge1,qEdge1_adm,by decide +kernel,by decide +kernel⟩
theorem edge_link2 : Link ⟨[2,15,2],none⟩ ⟨[5,10,5],none⟩ :=
  ⟨6,qEdge2,qEdge2_adm,by decide +kernel,by decide +kernel⟩

theorem edge_forbidden : ¬ learner54.accepts ⟨[5,10,5],none⟩ := by
  intro h
  have he : learner54.final (learner54.run learner54.start [5,10,5]) none = false := by decide +kernel
  exact Bool.false_ne_true (he.symm.trans h)

theorem edge224_clash : checkCounter edge224 edge224 ⟨[5,10,5],none⟩
    [.row 12 3,.row 23 22,.row 1 6] = true := by decide +kernel

theorem edge_conflict {K : Nat} (M : DFA K) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩)
    (h1 : M.run M.start [6,13] = M.run M.start [1,5,13])
    (h2 : M.run M.start [2,11,7] = M.run M.start [2,15,2]) : False := by
  have hi := (image_inclusion M).2 ⟨hc,hseed⟩
  have h15 : M.accepts ⟨[15],some 16⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,hseed,seed_actual_link⟩))
  have h613 : M.accepts ⟨[6,13],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h15,actual_second_link⟩))
  have h113 : M.accepts ⟨[1,5,13],none⟩ := by
    change M.final (M.run M.start [1,5,13]) none = true
    rwa [←h1]
  have h2117 : M.accepts ⟨[2,11,7],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h113,edge_link1⟩))
  have h2152 : M.accepts ⟨[2,15,2],none⟩ := by
    change M.final (M.run M.start [2,15,2]) none = true
    rwa [←h2]
  have h5105 : M.accepts ⟨[5,10,5],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h2152,edge_link2⟩))
  exact edge_forbidden ((learner_maximal M).1 hs _ h5105)

theorem edge224_no_relabel (M : DFA 224) (hstep : ∀ a q, M.step a q = edge224.step a q) :
    checkSparseRepair M = false := by
  have hrun (a : Fin 224) (xs : List Nat) : M.run a xs = edge224.run a xs := by
    induction xs generalizing a with
    | nil => rfl
    | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hz : M.start = edge224.start := Fin.ext rfl
    have h1 : M.run M.start [6,13] = M.run M.start [1,5,13] := by rw [hrun,hrun,hz,edge224_alias1]
    have h2 : M.run M.start [2,11,7] = M.run M.start [2,15,2] := by rw [hrun,hrun,hz,edge224_alias2]
    exact False.elim (edge_conflict M h.1 h.2.2 h.2.1 h1 h2)

theorem edge224_greatest_seed_excluded : ¬ (greatestRepair edge224).accepts ⟨[7],some 18⟩ := by
  intro h
  exact edge_conflict (greatestRepair edge224) (greatestRepair_closed edge224)
    (greatestRepair_image_safe edge224 edge224_image_safe) h edge224_alias1 edge224_alias2

#print axioms project_old
#print axioms project_extra
#print axioms clone_project_start
#print axioms clone_project_step
#print axioms clone_language
#print axioms fiber_split_extra
#print axioms edge224_seed
#print axioms edge224_image_safe
#print axioms edge224_old_split
#print axioms edge224_alias1
#print axioms edge224_alias2
#print axioms qEdge1_adm
#print axioms qEdge2_adm
#print axioms edge_link1
#print axioms edge_link2
#print axioms edge_forbidden
#print axioms edge224_clash
#print axioms edge_conflict
#print axioms edge224_no_relabel
#print axioms edge224_greatest_seed_excluded
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
