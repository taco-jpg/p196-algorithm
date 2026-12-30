import P196.FoldedDFAMonitor.TerminalSaturation.Least

/-!
A forbidden source can lead into a forced folded cell. The direction of a
negative implication matters, even with a full physical input on both sides.
-/
namespace Fusion196.Incoming
open DecimalDigits FoldedDecimal Lychrel196 Agent107.FoldedTransducer
open Agent107.FoldedDFA Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.TerminalSaturation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def digits (n i : Nat) : Nat := n / 10^i % 10

def literal (n L : Nat) : Word := foldPrefix L (columnSum (digits n) L)

def canonicalB (n L : Nat) : Bool :=
  decide (0 < L ∧ (∀ i : Fin L, digits n i.val ≤ 9) ∧
    0 < digits n (L - 1) ∧ value (digits n) L = n)

theorem canonicalB_sound {n L : Nat} (h : canonicalB n L = true) :
    Canonical n (digits n) L := by
  unfold canonicalB at h
  obtain ⟨p, b, l, v⟩ := of_decide_eq_true h
  exact ⟨p, fun i hi => b ⟨i, hi⟩, l, v⟩

/-- Input, output, the actual growth choice, and both finite labels. -/
def physical (n L y K : Nat) (u v : Word) : Bool :=
  canonicalB n L && canonicalB y K &&
    decide (¬ Palindrome n ∧ step n = y ∧ literal n L = u ∧ literal y K = v ∧
      Ready u ∧ Ready v ∧ stepWord u = v ∧ nextWidth (columns u) (width u) = K)

def u13 : Word := ⟨[1,1,3,7], some 8⟩
def v13 : Word := ⟨[2,2,6,14], some 16⟩
def u19 : Word := ⟨[3,5,2,2,3], some 2⟩
def v19 : Word := ⟨[6,10,4,4,6], some 4⟩

/-- The two physical images at time 13 have opposite palindrome labels.
Their next ordinary values agree. -/
theorem time13 :
    orbit 196 12 = 60744805 ∧ orbit 196 13 = 111589511 ∧
    physical 60744805 8 111589511 9 ⟨[11,0,15,8], none⟩ v13 = true ∧
    physical 113740000 9 113787311 9 u13 v13 = true ∧
    ¬ Palindrome 111589511 ∧ Palindrome 113787311 ∧
    step 111589511 = step 113787311 ∧ step 113787311 = 227574622 ∧
    ¬ FiniteBad v13 ∧ FiniteBad u13 := by decide +kernel

theorem time19 :
    orbit 196 18 = 8746117567 ∧ orbit 196 19 = 16403234045 ∧
    physical 8746117567 10 16403234045 11 ⟨[15,13,9,13,2], none⟩ v19 = true ∧
    physical 35223100000 11 35223232253 11 u19 v19 = true ∧
    ¬ Palindrome 16403234045 ∧ Palindrome 35223232253 ∧
    step 16403234045 = step 35223232253 ∧ step 35223232253 = 70446464506 ∧
    ¬ FiniteBad v19 ∧ FiniteBad u19 := by decide +kernel

/-- The growth flag alone does not make the local target label exact. -/
theorem equal_growth :
    physical 9002 4 11011 5 ⟨[11,0],none⟩ ⟨[2,2],some 0⟩ = true ∧
    physical 9902 4 12001 5 ⟨[11,9],none⟩ ⟨[2,2],some 0⟩ = true ∧
    Palindrome 11011 ∧ ¬ Palindrome 12001 ∧
    FiniteBad ⟨[11,0],none⟩ ∧ ¬ FiniteBad ⟨[11,9],none⟩ ∧
    FiniteBad ⟨[2,2],some 0⟩ := by decide +kernel

def BadImage (v : Word) : Prop :=
  ∃ u, Ready u ∧ FiniteBad u ∧ stepWord u = v

theorem bad_images : BadImage v13 ∧ BadImage v19 :=
  ⟨⟨u13, by decide +kernel⟩, ⟨u19, by decide +kernel⟩⟩

/-- Index the witness by ordinary time and canonical width, starting at 1. -/
def rows : List (Nat × Nat) :=
  ([3,4,4,5,5,5,6,7,8,8,8,8,9,9,9,9,10,10,11] : List Nat).zipIdx 1

def marked : List Word := rows.map fun z => literal (orbit 196 z.2) z.1

theorem marked_edges :
    (rows.all fun z => canonicalB (orbit 196 z.2) z.1) = true ∧
      checkForwardChain seed marked = true ∧
      v13 ∈ seed :: marked ∧ v19 ∈ seed :: marked := by decide +kernel

variable {N : Nat}

/-- Both targets are forced even if no safe final assignment exists. -/
theorem forced_targets (M : DFA N) :
    Forced M (cell M v13) ∧ Forced M (cell M v19) := by
  obtain ⟨_, h, h₁, h₂⟩ := marked_edges
  have hf := forwardChain_accepted _ (least_closed M) seed marked h (least_seed M)
  exact ⟨(leastMask_true M _).mp ((accepts_setFinal M _ _).mp (hf v13 h₁)),
         (leastMask_true M _).mp ((accepts_setFinal M _ _).mp (hf v19 h₂))⟩

theorem image_edge (M : DFA N) {v : Word} (hv : BadImage v) :
    ∃ a, Forbidden M a ∧ Edge M a (cell M v) := by
  obtain ⟨u, hu, hb, rfl⟩ := hv
  have ha := ready_admissible hu
  refine ⟨cell M u, ⟨_, _, ha, finiteBad_sound hb, ?_⟩, ⟨_, _, ha, ?_, rfl⟩⟩ <;>
    rw [ready_fold hu]

theorem forced_with_forbidden_parent (M : DFA N) :
    ∃ a b, Forbidden M a ∧ Edge M a b ∧ Forced M b := by
  obtain ⟨a, hb, he⟩ := image_edge M bad_images.1
  exact ⟨a, _, hb, he, (forced_targets M).1⟩

theorem no_image_veto (M : DFA N) (hc : Closed M) (hseed : M.accepts seed) :
    ¬ (∀ v, BadImage v → ¬ M.accepts v) := by
  intro veto
  exact veto v13 bad_images.1 ((accepts_setFinal M M.final v13).mpr
    (forced_accepted M M.final hc hseed _ (forced_targets M).1))

end Fusion196.Incoming
