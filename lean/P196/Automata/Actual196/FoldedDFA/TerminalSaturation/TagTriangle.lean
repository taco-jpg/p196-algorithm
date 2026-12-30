import P196.Automata.Actual196.FoldedDFA.TerminalSaturation.JointCut

/-! Three prefixes of the actual folded computation must reach different
states in every passing Boolean certificate. This gives a fiber obstruction
whenever a prescribed base table identifies all three prefixes. -/
namespace Fusion196.TerminalSaturation.TagTriangle
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.FortyFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def orbit112Prefix : P := [2, 17, 11, 1, 17, 15, 9, 15, 5, 14, 5, 5, 11, 17, 11, 4, 2, 4, 6, 7, 9, 3, 1, 1, 5, 14]
def lPrefix : P := [11]
def jdPrefix : P := [9, 3]

private def orbit95 : Word := ⟨[7, 16, 15, 14, 15, 14, 13, 6, 3, 8, 13, 11, 6, 8, 6, 5, 7, 11, 17, 18, 13, 10], some 12⟩
private def word5 : Word := ⟨[9, 3], some 10⟩
private def word112 : Word := ⟨orbit112Prefix, none⟩

private def after95 : List Word := [
  ⟨[15, 13, 12, 10, 12, 10, 7, 13, 6, 17, 7, 3, 13, 16, 12, 10, 15, 3, 16, 18, 8, 2], some 6⟩,
  ⟨[6, 10, 7, 4, 4, 4, 8, 11, 10, 14, 15, 10, 7, 11, 10, 4, 7, 9, 10, 16, 17, 10, 8], none⟩,
  ⟨[13, 0, 15, 8, 8, 8, 17, 3, 2, 10, 12, 1, 16, 3, 1, 9, 15, 9, 1, 14, 16, 1, 17], none⟩,
  ⟨[4, 4, 6, 14, 16, 16, 16, 11, 5, 3, 4, 4, 8, 10, 4, 11, 5, 5, 11, 6, 12, 8, 9], some 16⟩,
  ⟨[8, 8, 13, 9, 14, 14, 14, 3, 11, 6, 8, 8, 17, 0, 10, 2, 11, 11, 2, 14, 4, 18, 9], some 12⟩,
  ⟨[16, 17, 7, 0, 10, 10, 9, 8, 2, 13, 16, 17, 14, 2, 0, 6, 3, 3, 6, 8, 10, 17, 0], some 6⟩,
  ⟨[7, 15, 15, 7, 1, 2, 0, 18, 10, 6, 11, 15, 13, 7, 2, 6, 9, 6, 9, 14, 9, 9, 8, 6], none⟩,
  ⟨[15, 11, 11, 15, 2, 4, 1, 17, 1, 14, 3, 12, 7, 15, 4, 12, 18, 13, 9, 8, 9, 9, 17, 12], none⟩,
  ⟨[6, 8, 4, 8, 8, 6, 5, 9, 9, 6, 8, 6, 10, 13, 10, 7, 12, 13, 3, 18, 18, 9, 7, 11], some 6⟩,
  ⟨[12, 16, 8, 16, 16, 12, 10, 18, 18, 12, 16, 13, 1, 8, 1, 16, 5, 7, 8, 17, 17, 9, 16, 2], some 14⟩,
  ⟨[3, 10, 15, 15, 14, 10, 4, 10, 18, 12, 10, 11, 5, 9, 9, 8, 12, 12, 15, 16, 16, 8, 7, 9, 7], none⟩,
  ⟨[7, 1, 12, 12, 10, 1, 10, 1, 18, 6, 2, 3, 11, 18, 18, 17, 5, 6, 12, 14, 13, 17, 14, 18, 14], none⟩,
  ⟨[14, 3, 5, 6, 1, 4, 0, 4, 16, 13, 4, 7, 3, 18, 18, 15, 11, 13, 5, 10, 8, 16, 10, 18, 10], none⟩,
  ⟨[5, 8, 8, 11, 7, 5, 4, 4, 11, 11, 8, 11, 10, 12, 18, 15, 8, 6, 9, 6, 9, 15, 8, 10, 10], some 2⟩,
  ⟨[10, 16, 17, 2, 15, 10, 8, 9, 3, 3, 18, 3, 2, 6, 18, 11, 17, 12, 18, 13, 9, 10, 18, 1, 1], some 6⟩,
  ⟨[1, 8, 15, 10, 8, 7, 9, 17, 12, 6, 12, 12, 5, 8, 15, 11, 10, 11, 12, 13, 4, 1, 10, 10, 2, 7], none⟩,
  word112]

private theorem orbit95_member : orbit95 ∈ starts := by decide +kernel
private theorem word5_member : word5 ∈ starts := by decide +kernel
private theorem extension_checked : checkForwardChain orbit95 after95 = true := by
  decide +kernel

private def noCenter : Word := ⟨[], none⟩
private def centerTen : Word := ⟨[], some 10⟩

private theorem first_path :
    replay [(orbit112Prefix, lPrefix)] word112
      [.swap orbit112Prefix lPrefix noCenter] = true := by decide +kernel

private theorem second_path :
    replay [(orbit112Prefix, jdPrefix)] word112
      [.swap orbit112Prefix jdPrefix noCenter] = true := by decide +kernel

private theorem third_path :
    replay [(jdPrefix, lPrefix)] word5
      [.swap jdPrefix lPrefix centerTen, .forward ⟨[2, 3], none⟩] = true := by
  decide +kernel

private theorem singleton_separates {N : Nat} (M : DFA N)
    (closed : Closed M) (safe : Safe M) (a b : P) (w : Word) (moves : List JointMove)
    (check : replay [(a,b)] w moves = true) (accepted : M.accepts w) : sep M a b := by
  intro he
  apply replay_sound M closed safe [(a,b)] _ w moves check accepted
  intro k hk
  have eq : k = (a,b) := by simpa using hk
  subst k
  exact he

theorem three_distinct_prefixes {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    sep B.toDFA orbit112Prefix lPrefix ∧
    sep B.toDFA orbit112Prefix jdPrefix ∧
    sep B.toDFA jdPrefix lPrefix := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  rcases pass with ⟨hot, hs, hc, hseed⟩
  have closed := horn_next_closed B.toDFA _ ((checkHorn_iff B.toDFA rb).mp hc)
  have safe := safety_rows_sound B raw hs ((checkOneHot_iff B).mp hot)
  have seed := (checkActual196Seed_iff B).mp hseed
  have valid95 := starts_accepted B.toDFA closed seed orbit95 orbit95_member
  have valid112 := forwardChain_accepted B.toDFA closed orbit95 after95
    extension_checked valid95 word112 (by decide +kernel)
  have valid5 := starts_accepted B.toDFA closed seed word5 word5_member
  exact ⟨singleton_separates _ closed safe _ _ _ _ first_path valid112,
    singleton_separates _ closed safe _ _ _ _ second_path valid112,
    singleton_separates _ closed safe _ _ _ _ third_path valid5⟩

private theorem bool_collision (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A projection that identifies the three prefixes cannot distinguish
their refined states by one bit. No condition is imposed on the tag maps. -/
theorem no_binary_fiber {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true)
    (project : Fin N → Nat) (tag : Fin N → Bool)
    (injective : ∀ {q r : Fin N}, (project q, tag q) = (project r, tag r) → q = r)
    (first : project (B.toDFA.run B.toDFA.start orbit112Prefix) =
      project (B.toDFA.run B.toDFA.start lPrefix))
    (second : project (B.toDFA.run B.toDFA.start orbit112Prefix) =
      project (B.toDFA.run B.toDFA.start jdPrefix)) : False := by
  obtain ⟨ab, ac, cb⟩ := three_distinct_prefixes B raw rb pass
  rcases bool_collision (tag (B.toDFA.run B.toDFA.start orbit112Prefix))
    (tag (B.toDFA.run B.toDFA.start lPrefix)) (tag (B.toDFA.run B.toDFA.start jdPrefix))
    with h | h | h
  · exact ab (injective (Prod.ext first h))
  · exact ac (injective (Prod.ext second h))
  · exact cb (injective (Prod.ext (second.symm.trans first) h.symm))

#print axioms three_distinct_prefixes
#print axioms no_binary_fiber
end Fusion196.TerminalSaturation.TagTriangle
