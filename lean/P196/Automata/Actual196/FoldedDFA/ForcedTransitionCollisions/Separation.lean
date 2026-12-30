import P196.Automata.Actual196.FoldedDFA.FortyFourStateLowerBound.Orbit
import P196.Automata.Actual196.FoldedDFA.Actual196Certificate

/-! The mandatory separation used to reject the seven-step monitor.
    The transition-table identification is computational. The separation of
    these two particular words holds for any passing DFA. -/
namespace Fusion196
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def through62 : List Word := [
  ⟨[17,6,10,9,13,18,6,6,17,13], none⟩,
  ⟨[8,14,7,1,4,13,15,12,14,12], some 8⟩,
  ⟨[17,8,15,2,9,7,12,6,10,5], some 18⟩,
  ⟨[8,16,14,8,11,16,10,9,7,6,14], none⟩,
  ⟨[17,13,9,18,3,14,1,9,15,13,9], none⟩,
  ⟨[8,12,4,9,12,8,6,11,5,10,4], some 0⟩,
  ⟨[17,4,10,9,4,17,13,2,12,0,9], some 0⟩,
  ⟨[8,12,5,0,14,12,12,6,5,3,9,9], none⟩,
  ⟨[17,4,11,1,9,6,5,13,10,6,18,18], none⟩,
  ⟨[8,12,6,3,10,15,11,9,5,7,15,18], some 18⟩,
  ⟨[17,4,13,7,1,12,3,9,11,15,11,18], some 18⟩,
  ⟨[8,12,8,11,8,4,6,13,1,8,8,11,18], none⟩,
  ⟨[17,4,18,2,17,8,13,6,3,16,17,3,18], none⟩,
  ⟨[8,12,13,11,10,16,12,10,9,10,15,11,12], some 18⟩,
  ⟨[17,5,8,4,2,14,6,2,0,2,12,4,6], some 18⟩,
  ⟨[8,13,13,12,6,7,11,8,2,2,5,7,10,15], none⟩,
  ⟨[17,7,8,5,13,15,2,17,4,4,10,15,1,12], none⟩,
  ⟨[8,15,15,13,9,10,8,10,12,8,5,7,7,4], some 6⟩,
  ⟨[17,11,12,8,0,1,18,1,5,17,10,14,14,8], some 12⟩,
  ⟨[8,10,5,11,8,1,10,10,6,13,9,6,10,13,11], none⟩,
  ⟨[17,0,12,2,17,3,1,1,14,6,9,14,1,8,4], none⟩]
def intoPalindrome : List Word := [
  ⟨[8,12], some 8⟩,
  ⟨[17,4], some 18⟩,
  ⟨[8,12,13], none⟩,
  ⟨[17,5,8], none⟩,
  ⟨[8,13,13], some 16⟩,
  ⟨[17,7,8], some 14⟩,
  ⟨[8,15,15,13], none⟩,
  ⟨[17,11,12,8], none⟩,
  ⟨[8,10,5,11], some 16⟩,
  ⟨[17,0,12,3], some 14⟩,
  ⟨[8,8,3,6,8], none⟩]

theorem from41 : checkForwardChain ⟨[8,13,4,9,16,18,12,12,18,6], none⟩ through62 = true := by decide +kernel
theorem bad8409 : checkBadChain ⟨[17,4], none⟩ intoPalindrome = true := by decide +kernel

theorem required_separation_62 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.run B.toDFA.start [17, 0, 12, 2, 17, 3, 1, 1, 14, 6, 9, 14, 1, 8, 4] ≠
    B.toDFA.run B.toDFA.start [17,4] := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at pass
  obtain ⟨ho, hs, hh, hi⟩ := pass
  have hc := horn_next_closed B.toDFA (fun s a b => rb s a b = true)
    ((checkHorn_iff B.toDFA rb).mp hh)
  have hs' := safety_rows_sound B raw hs ((checkOneHot_iff B).mp ho)
  have ha := initial_accept B.toDFA hc ((checkActual196Seed_iff B).mp hi)
    ⟨[8,13,4,9,16,18,12,12,18,6], none⟩ (by decide +kernel)
  have ht := forwardChain_accepted B.toDFA hc _ _ from41 ha ⟨[17,0,12,2,17,3,1,1,14,6,9,14,1,8,4], none⟩ (by decide +kernel)
  exact common_suffix_distinguishes B.toDFA _ _ [] none ht
    (badChain_rejected B.toDFA hc hs' _ _ bad8409)

#print axioms required_separation_62
end Fusion196
