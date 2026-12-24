import P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA

/-! Finite replay support for full-word prefix lower-bound certificates.
This module reuses the canonical folded word, actual column update, and DFA.
It introduces no transducer and supplies no invariant witness. -/
namespace Agent104.DFASafety.FinitePrefixCertificate
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Expand a stored folded word to its literal symmetric coefficient list. -/
def fullCoefficients (w : Word) : List Nat :=
  w.pairs ++ w.center.toList ++ w.pairs.reverse

def width (w : Word) : Nat := (fullCoefficients w).length

def columns (w : Word) (i : Nat) : Nat :=
  (fullCoefficients w).getD i 0

/-- A finite reflection of the original admissibility and fold-back premises. -/
def Ready (w : Word) : Prop :=
  0 < width w ∧ 0 < columns w 0 ∧
  (∀ i : Fin (width w), columns w i.val ≤ 18) ∧
  (∀ i : Fin (width w), columns w i.val = columns w (width w - 1 - i.val)) ∧
  (∀ i : Fin (width w), i.val = width w - 1 - i.val →
    columns w i.val % 2 = 0) ∧
  foldPrefix (width w) (columns w) = w

instance (w : Word) : Decidable (Ready w) := by
  unfold Ready
  infer_instance

theorem ready_admissible {w : Word} (h : Ready w) :
    Admissible (width w) (columns w) := by
  rcases h with ⟨hwidth, hhead, hbound, hsym, hcenter, _⟩
  exact ⟨hwidth, hhead,
    fun i hi => hbound ⟨i, hi⟩,
    fun i hi => hsym ⟨i, hi⟩,
    fun i hi he => hcenter ⟨i, hi⟩ he⟩

theorem ready_fold {w : Word} (h : Ready w) :
    foldPrefix (width w) (columns w) = w := h.2.2.2.2.2

/-- The existing all-width update, applied to a literal full coefficient word. -/
def stepWord (w : Word) : Word :=
  foldPrefix (nextWidth (columns w) (width w))
    (nextColumns (columns w) (width w))

/-- A finite reflection of the original two forbidden coefficient patterns. -/
def FiniteBad (w : Word) : Prop :=
  (∀ i : Fin (width w), columns w i.val ≤ 9) ∨
  (columns w 0 = 11 ∧
    ∀ i : Fin (width w), columns w i.val = 0 ∨ columns w i.val = 11)

instance (w : Word) : Decidable (FiniteBad w) := by
  unfold FiniteBad
  infer_instance

theorem finiteBad_sound {w : Word} (h : FiniteBad w) :
    BadWord (width w) (columns w) := by
  rcases h with h | ⟨hhead, h⟩
  · exact Or.inl (fun i hi => h ⟨i, hi⟩)
  · exact Or.inr ⟨hhead, fun i hi => h ⟨i, hi⟩⟩

def Closed {N : Nat} (M : DFA N) : Prop :=
  ∀ L q, Admissible L q → M.accepts (foldPrefix L q) →
    M.accepts (foldPrefix (nextWidth q L) (nextColumns q L))

def Safe {N : Nat} (M : DFA N) : Prop :=
  ∀ L q, Admissible L q → M.accepts (foldPrefix L q) → ¬ BadWord L q

theorem ready_step_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    {w : Word} (hr : Ready w) (ha : M.accepts w) :
    M.accepts (stepWord w) := by
  apply hc (width w) (columns w) (ready_admissible hr)
  rwa [ready_fold hr]

theorem ready_bad_rejected {N : Nat} (M : DFA N) (hs : Safe M)
    {w : Word} (hr : Ready w) (hb : FiniteBad w) :
    ¬ M.accepts w := by
  intro ha
  have ha' : M.accepts (foldPrefix (width w) (columns w)) := by
    rwa [ready_fold hr]
  exact hs (width w) (columns w) (ready_admissible hr) ha' (finiteBad_sound hb)

/-- Replay a finite list of actual full-word transitions. -/
def checkForwardChain (w : Word) : List Word → Bool
  | [] => true
  | v :: vs => decide (Ready w) && decide (stepWord w = v) &&
      checkForwardChain v vs

theorem forwardChain_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (w : Word) (ws : List Word)
    (hcheck : checkForwardChain w ws = true) (ha : M.accepts w) :
    ∀ v ∈ w :: ws, M.accepts v := by
  induction ws generalizing w with
  | nil =>
      intro v hv
      have hv' : v = w := by simpa only [List.mem_singleton] using hv
      simpa only [hv'] using ha
  | cons v vs ih =>
      simp only [checkForwardChain, Bool.and_eq_true] at hcheck
      have hr : Ready w := of_decide_eq_true hcheck.1.1
      have he : stepWord w = v := of_decide_eq_true hcheck.1.2
      have hav : M.accepts v := by
        rw [← he]
        exact ready_step_accepted M hc hr ha
      have htail := ih v hcheck.2 hav
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · simpa only [hz] using ha
      · exact htail z hz

/-- The last stored word is forbidden. It is the predecessor of the
archive's positive-time palindrome hit, not that palindrome itself. -/
def checkBadChain (w : Word) : List Word → Bool
  | [] => decide (Ready w) && decide (FiniteBad w)
  | v :: vs => decide (Ready w) && decide (stepWord w = v) &&
      checkBadChain v vs

theorem badChain_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (w : Word) (ws : List Word)
    (hcheck : checkBadChain w ws = true) : ¬ M.accepts w := by
  induction ws generalizing w with
  | nil =>
      simp only [checkBadChain, Bool.and_eq_true] at hcheck
      exact ready_bad_rejected M hs (of_decide_eq_true hcheck.1)
        (of_decide_eq_true hcheck.2)
  | cons v vs ih =>
      simp only [checkBadChain, Bool.and_eq_true] at hcheck
      have hr : Ready w := of_decide_eq_true hcheck.1.1
      have he : stepWord w = v := of_decide_eq_true hcheck.1.2
      intro ha
      apply ih v hcheck.2
      rw [← he]
      exact ready_step_accepted M hc hr ha

theorem common_suffix_distinguishes {N : Nat} (M : DFA N)
    (p q s : List Nat) (c : Option Nat)
    (hp : M.accepts ⟨p ++ s, c⟩)
    (hq : ¬ M.accepts ⟨q ++ s, c⟩) :
    M.run M.start p ≠ M.run M.start q := by
  intro he
  apply hq
  change M.final (M.run M.start (q ++ s)) c = true
  change M.final (M.run M.start (p ++ s)) c = true at hp
  rw [M.run_append] at hp ⊢
  rwa [he] at hp

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (hn : xs.Nodup) (hsub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
      have hparts := List.nodup_cons.mp hn
      have ha : a ∈ ys := hsub (List.mem_cons_self)
      have hsub' : xs ⊆ ys.erase a := by
        intro b hb
        have hne : b ≠ a := by
          intro he
          apply hparts.1
          simpa only [he] using hb
        exact (List.mem_erase_of_ne hne).mpr
          (hsub (List.mem_cons_of_mem a hb))
      have hlen := ih (ys.erase a) hparts.2 hsub'
      have herase : (ys.erase a).length = ys.length - 1 := by
        simp only [List.length_erase, ha, if_true]
      have hypos : 0 < ys.length := List.length_pos_of_mem ha
      simp only [List.length_cons]
      omega

private theorem nodup_ofFn_injective {α : Type} (k : Nat)
    (f : Fin k → α) (hi : ∀ i j, f i = f j → i = j) :
    (List.ofFn f).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨i, he⟩ := List.mem_ofFn.mp hmem
        have hfin := hi i.succ 0 he
        have hval := congrArg Fin.val hfin
        simp only [Fin.val_succ, Fin.val_zero] at hval
        omega
      · exact ih (fun i => f i.succ) (fun i j he => by
          have hfin := hi i.succ j.succ he
          apply Fin.ext
          have hval := congrArg Fin.val hfin
          simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using hval)

/-- Elementary finite pigeonhole, for the recovered state clique. -/
theorem fin_injective_le (k N : Nat) (f : Fin k → Fin N)
    (hi : ∀ i j, f i = f j → i = j) : k ≤ N := by
  have hn := nodup_ofFn_injective k f hi
  have hsub : List.ofFn f ⊆ List.finRange N := by
    intro a _
    exact List.mem_ofFn.mpr ⟨a, rfl⟩
  have hlen := nodup_length_le_of_subset
    (List.ofFn f) (List.finRange N) hn hsub
  simpa only [List.length_ofFn, List.length_finRange] using hlen

#print axioms ready_admissible
#print axioms finiteBad_sound
#print axioms forwardChain_accepted
#print axioms badChain_rejected
#print axioms common_suffix_distinguishes
#print axioms fin_injective_le
end Agent104.DFASafety.FinitePrefixCertificate

