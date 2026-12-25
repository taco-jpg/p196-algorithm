import P196.UniformSixRelaxationProbe.RetainedFourArrowSavedFive
import P196.UniformSixRelaxationProbe.SharedPredecessorSix

/-! Exact original saved-six successor coverage. Concrete row and negative
certificates remain separate obligations. No graph or support search is run. -/
namespace UniformSixRelaxationProbe.SavedSixSuccessorCoverage
open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev NegativeId := Fin 7

structure SixPorts where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
deriving DecidableEq

def portsSix (w : Five) (a5 : Base) (k : Column) : SixPorts :=
  ⟨value w.a k,value w.b k,value w.c k,value w.d k,value w.e k,value a5 k,
   low w.a k,low w.b k,low w.c k,low w.d k,low w.e k,
   high w.a k,high w.b k,high w.c k,high w.d k,high w.e k⟩

def SupportedPortsSix (p : SixPorts) : Prop :=
  SharedPredecessorSix.Supported p.a0 p.a1 p.a2 p.a3 p.a4 p.a5
    p.l0 p.l1 p.l2 p.l3 p.l4 p.h0 p.h1 p.h2 p.h3 p.h4

instance (p : SixPorts) : Decidable (SupportedPortsSix p) := by
  unfold SupportedPortsSix
  infer_instance

/-- The original even-phase test has five source ports; the sixth inlet is free. -/
def SixSupport (w : Five) (a5 : Base) : Prop :=
  (phase w.a).val%2=0 → ∀ k : Column, SupportedPortsSix (portsSix w a5 k)

structure Rejection where
  target : SeedId
  column : Column
  obstruction : NegativeId
deriving DecidableEq

structure SixTables where
  outgoing : SeedId → List SeedId
  bySource : HistoryId → List SeedId
  rejected : SeedId → List Rejection
  cases : NegativeId → SixPorts

/-- Every original saved seed appears at its SAME original source history. -/
def StartRow (D : Tables) (S : SixTables) (q : SeedId) : Prop :=
  q ∈ S.bySource (D.seed q).source

instance (D : Tables) (S : SixTables) (q : SeedId) :
    Decidable (StartRow D S q) := by
  unfold StartRow
  infer_instance

def RejectionMatches (D : Tables) (S : SixTables)
    (s t : SeedId) (r : Rejection) : Prop :=
  r.target=t ∧ (phase (D.seed s).word.a).val%2=0 ∧
    S.cases r.obstruction=
      portsSix (D.seed s).word (D.seed t).word.e r.column

instance (D : Tables) (S : SixTables) (s t : SeedId) (r : Rejection) :
    Decidable (RejectionMatches D S s t r) := by
  unfold RejectionMatches
  infer_instance

/-- Positive adjacency is tested first; only recorded negative input matches
are used otherwise. No existential support decision occurs in this row. -/
def SuccessorRow (D : Tables) (S : SixTables) (s : SeedId) : Prop :=
  (S.bySource (D.seed s).target).all (fun t =>
    if t ∈ S.outgoing s then true
    else (S.rejected s).any (fun r => decide (RejectionMatches D S s t r)))=true

instance (D : Tables) (S : SixTables) (s : SeedId) :
    Decidable (SuccessorRow D S s) := by
  unfold SuccessorRow
  infer_instance

def NegativeRow (S : SixTables) (i : NegativeId) : Prop :=
  ¬ SupportedPortsSix (S.cases i)

structure Certificate (D : Tables) (S : SixTables) : Prop where
  starts : ∀ q : SeedId, StartRow D S q
  successors : ∀ s : SeedId, SuccessorRow D S s
  negatives : ∀ i : NegativeId, NegativeRow S i

/-- A composable saved seed with actual six-row support is an original
outgoing seed. No history-table injectivity or hidden period is assumed. -/
theorem saved_six_of_composable_seeds (D : Tables) (S : SixTables)
    (cert : Certificate D S) (s t : SeedId)
    (composable : (D.seed t).source=(D.seed s).target)
    (support : SixSupport (D.seed s).word (D.seed t).word.e) :
    t ∈ S.outgoing s := by
  have hstart : t ∈ S.bySource (D.seed s).target := by
    rw [← composable]
    exact cert.starts t
  have hrow := List.all_eq_true.mp (cert.successors s) t hstart
  by_cases hout : t ∈ S.outgoing s
  · exact hout
  · change (if t ∈ S.outgoing s then true
      else (S.rejected s).any (fun r => decide (RejectionMatches D S s t r)))=true at hrow
    rw [if_neg hout] at hrow
    obtain ⟨r,_hr,hmatch⟩ := List.any_eq_true.mp hrow
    have hm : RejectionMatches D S s t r := of_decide_eq_true hmatch
    rcases hm with ⟨_ht,heven,hinputs⟩
    have hs : SupportedPortsSix (S.cases r.obstruction) := by
      rw [hinputs]
      exact support heven r.column
    exact False.elim (cert.negatives r.obstruction hs)

def shiftFive (w : Five) (a5 : Base) : Five := ⟨w.b,w.c,w.d,w.e,a5⟩

/-- Use the current seed's SAME target history and the existing sparse
four-arrow lift to obtain an exact shifted outgoing saved-six seed. -/
theorem saved_six_of_retained_four_arrow
    (D : Tables) (L : LiftRows) (lift : SeedLiftCertificate D L)
    (S : SixTables) (cert : Certificate D S)
    (s : SeedId) (a5 : Base) (v : HistoryId)
    (current : D.four (D.seed s).target=(D.seed s).word.suffix)
    (target : D.four v=(shiftFive (D.seed s).word a5).suffix)
    (arrow : v.val ∈ D.fourOutgoing (D.seed s).target)
    (support : SixSupport (D.seed s).word a5) :
    ∃ t : SeedId,
      t ∈ S.outgoing s ∧
      (D.seed t).word=shiftFive (D.seed s).word a5 ∧
      (D.seed t).source=(D.seed s).target ∧
      (D.seed t).target=v := by
  obtain ⟨t,hsource,htarget,hword⟩ :=
    saved_five_of_exact_arrow D L lift (shiftFive (D.seed s).word a5)
      (D.seed s).target v current target arrow
  have hlast : (D.seed t).word.e=a5 := congrArg Five.e hword
  have hs : SixSupport (D.seed s).word (D.seed t).word.e := by
    rw [hlast]
    exact support
  exact ⟨t,saved_six_of_composable_seeds D S cert s t hsource hs,
    hword,hsource,htarget⟩

/-- 182 existing-style blocks cover2911 original IDs. Seven exact
negative-support proofs remain separate obligations. -/
theorem certificate_of_blocks (D : Tables) (S : SixTables)
    (starts : ∀ b : Fin 182, Block16 (StartRow D S) b.val)
    (successors : ∀ b : Fin 182, Block16 (SuccessorRow D S) b.val)
    (negatives : ∀ i : NegativeId, NegativeRow S i) :
    Certificate D S := by
  exact ⟨all_of_blocks (P := StartRow D S) (blocks := 182) (by decide) starts,
    all_of_blocks (P := SuccessorRow D S) (blocks := 182) (by decide) successors,
    negatives⟩

#print axioms saved_six_of_composable_seeds
#print axioms saved_six_of_retained_four_arrow
#print axioms certificate_of_blocks
end UniformSixRelaxationProbe.SavedSixSuccessorCoverage
