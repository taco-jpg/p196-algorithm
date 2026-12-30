import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Core
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

/-! Distinct states reached just after a common letter give a lower bound
    on the image of the associated transition. -/
namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.FortyFive
set_option autoImplicit false

def checkClique : List P → List (List Trace) → Bool
  | [], [] => true
  | p :: ps, row :: rows => testRow starts p ps row && checkClique ps rows
  | _, _ => false

theorem clique_sound {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (seed : M.accepts ⟨[7], some 18⟩) (ps : List P) (rows : List (List Trace))
    (ok : checkClique ps rows = true) : List.Pairwise (sep M) ps := by
  induction ps generalizing rows with
  | nil => simp
  | cons p ps ih =>
    cases rows with
    | nil => simp [checkClique] at ok
    | cons r rs =>
      simp only [checkClique, Bool.and_eq_true] at ok
      exact List.pairwise_cons.mpr ⟨
        Fusion196.row_sound M hc hs _ (starts_accepted M hc seed) _ _ _ ok.1,
        ih rs ok.2⟩

/-- There are `k` inputs with pairwise different images on this letter. -/
def ImageAtLeast {N : Nat} (M : DFA N) (letter k : Nat) : Prop :=
  ∃ inp : List (Fin N), inp.length = k ∧ (inp.map (fun q => M.step q letter)).Nodup

theorem image_from_prefixes {N : Nat} (M : DFA N) (x : Nat) (ps : List P)
    (h : List.Pairwise (sep M) (ps.map (fun p => p ++ [x]))) :
    ImageAtLeast M x ps.length := by
  refine ⟨ps.map (M.run M.start), by simp, ?_⟩
  unfold List.Nodup
  rw [List.map_map, List.pairwise_map]
  rw [List.pairwise_map] at h
  exact h.imp (fun {_ _} he => by simpa [sep, DFA.run_append] using he)

theorem checked_image {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (x : Nat)
    (ps : List P) (rows : List (List Trace))
    (ok : checkClique (ps.map (fun p => p ++ [x])) rows = true) :
    ImageAtLeast B.toDFA x ps.length := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  rcases pass with ⟨hone, hsafety, hhorn, hseed⟩
  exact image_from_prefixes B.toDFA x ps
    (clique_sound B.toDFA
      (horn_next_closed B.toDFA (fun s a b => rb s a b = true)
        ((checkHorn_iff B.toDFA rb).mp hhorn))
      (safety_rows_sound B raw hsafety ((checkOneHot_iff B).mp hone))
      ((checkActual196Seed_iff B).mp hseed) _ rows ok)

#print axioms checked_image
end Fusion196.TransitionImages
