import P196.Automata.Actual196.FoldedDFA.ActualPositiveSamples.Soundness
import P196.Orbit196.Obstructions.ObservationSeparation.Orbit602Checkpoints.Part255

/-! Full folded-word acceptance at saved, already proved numerical checkpoints.
Only literal digits, their canonical value, and their fold are checked here.
No decimal trajectory is repeated; original Closed and actual seed acceptance are retained. -/
namespace Agent104.DFASafety.ActualPositiveSamples
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def digits105 : List Nat := [6, 8, 4, 8, 8, 6, 5, 9, 9, 6, 8, 6, 0, 4, 1, 8, 2, 4, 4, 8, 9, 0, 8, 1, 7, 1, 8, 9, 8, 9, 4, 3, 3, 8, 0, 4, 1, 7, 8, 6, 9, 9, 5, 6, 8, 8, 4, 8, 6]

def word105 : Word := ⟨[12, 16, 8, 16, 16, 12, 10, 18, 18, 12, 16, 13, 1, 8, 1, 16, 5, 7, 8, 17, 17, 9, 16, 2], some 14⟩

theorem digits105_canonical : Agent101.canonicalDigits digits105 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits105_value : Agent101.natValue digits105 = 6848865996871408334989817180984428140686995688486 := by
  decide +kernel

theorem digits105_fold : literalWord digits105 = word105 := by
  decide +kernel

theorem word105_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word105 := by
  rw [← digits105_fold]
  exact accepted_literal_digits M hc hseed 105 digits105
    digits105_canonical (Orbit196N228Separation.orbit105_value.trans digits105_value.symm)

def digits155 : List Nat := [7, 4, 7, 1, 0, 3, 9, 6, 1, 5, 8, 4, 7, 3, 4, 2, 8, 4, 0, 1, 4, 0, 0, 0, 8, 7, 9, 6, 6, 4, 9, 3, 8, 8, 8, 9, 4, 8, 3, 6, 6, 9, 8, 9, 0, 0, 0, 3, 0, 1, 5, 7, 1, 4, 4, 8, 4, 7, 4, 2, 7, 8, 2, 0, 2, 7, 4, 8]

def word155 : Word := ⟨[15, 8, 14, 3, 0, 5, 17, 13, 3, 9, 15, 8, 15, 7, 8, 3, 15, 9, 1, 1, 7, 0, 0, 0, 17, 15, 18, 12, 12, 7, 17, 7, 17, 16], none⟩

theorem digits155_canonical : Agent101.canonicalDigits digits155 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits155_value : Agent101.natValue digits155 = 84720287247484417510300098966384988839466978000410482437485169301747 := by
  decide +kernel

theorem digits155_fold : literalWord digits155 = word155 := by
  decide +kernel

theorem word155_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word155 := by
  rw [← digits155_fold]
  exact accepted_literal_digits M hc hseed 155 digits155
    digits155_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint155_value.trans digits155_value.symm)

def digits205 : List Nat := [5, 4, 5, 2, 1, 5, 9, 1, 0, 6, 8, 6, 4, 2, 2, 5, 5, 6, 7, 1, 3, 6, 4, 3, 0, 3, 0, 0, 9, 4, 0, 1, 4, 4, 2, 1, 5, 0, 7, 5, 9, 4, 3, 5, 2, 3, 5, 2, 5, 9, 4, 7, 1, 6, 1, 1, 4, 4, 0, 1, 5, 8, 9, 9, 2, 0, 4, 4, 5, 3, 1, 8, 6, 4, 5, 3, 3, 4, 6, 8, 5, 9, 1, 9, 4, 2, 3, 4, 3, 6, 1]

def word205 : Word := ⟨[6, 10, 8, 6, 4, 7, 13, 10, 1, 15, 13, 14, 10, 6, 5, 8, 10, 10, 13, 9, 4, 9, 9, 7, 4, 3, 2, 9, 18, 12, 5, 2, 4, 8, 6, 2, 6, 6, 8, 12, 13, 13, 8, 7, 7], some 6⟩

theorem digits205_canonical : Agent101.canonicalDigits digits205 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits205_value : Agent101.natValue digits205 = 1634324919586433546813544029985104411617495253253495705124410490030346317655224686019512545 := by
  decide +kernel

theorem digits205_fold : literalWord digits205 = word205 := by
  decide +kernel

theorem word205_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word205 := by
  rw [← digits205_fold]
  exact accepted_literal_digits M hc hseed 205 digits205
    digits205_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint205_value.trans digits205_value.symm)

def digits255 : List Nat := [6, 8, 9, 8, 2, 5, 3, 3, 8, 3, 5, 7, 0, 3, 3, 8, 4, 5, 5, 1, 1, 6, 9, 4, 1, 4, 9, 2, 7, 6, 2, 6, 4, 4, 7, 2, 7, 1, 5, 6, 5, 1, 0, 0, 6, 4, 5, 1, 8, 1, 5, 9, 5, 6, 4, 4, 4, 3, 5, 5, 9, 5, 2, 8, 1, 5, 3, 6, 0, 0, 1, 5, 7, 6, 0, 6, 2, 7, 4, 4, 7, 2, 5, 7, 2, 9, 4, 1, 4, 9, 7, 1, 0, 5, 5, 4, 8, 4, 3, 9, 6, 6, 4, 8, 2, 3, 6, 2, 7, 8, 9, 7]

def word255 : Word := ⟨[13, 17, 17, 15, 4, 11, 6, 5, 16, 7, 11, 13, 9, 6, 7, 16, 8, 10, 10, 1, 2, 13, 18, 8, 2, 8, 18, 4, 14, 11, 4, 13, 8, 8, 14, 4, 13, 1, 11, 13, 10, 2, 0, 0, 12, 7, 10, 2, 16, 3, 10, 18, 10, 11, 7, 8], none⟩

theorem digits255_canonical : Agent101.canonicalDigits digits255 := by
  unfold Agent101.canonicalDigits Agent101.digitsBounded
  decide +kernel

theorem digits255_value : Agent101.natValue digits255 = 7987263284669348455017941492752744726067510063518259553444659518154600156517274462672941496115548330753833528986 := by
  decide +kernel

theorem digits255_fold : literalWord digits255 = word255 := by
  decide +kernel

theorem word255_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    M.accepts word255 := by
  rw [← digits255_fold]
  exact accepted_literal_digits M hc hseed 255 digits255
    digits255_canonical (Orbit196N228Separation.Orbit602Checkpoints.checkpoint255_value.trans digits255_value.symm)

#print axioms digits105_canonical
#print axioms digits105_value
#print axioms digits105_fold
#print axioms word105_accepted
#print axioms digits155_canonical
#print axioms digits155_value
#print axioms digits155_fold
#print axioms word155_accepted
#print axioms digits205_canonical
#print axioms digits205_value
#print axioms digits205_fold
#print axioms word205_accepted
#print axioms digits255_canonical
#print axioms digits255_value
#print axioms digits255_fold
#print axioms word255_accepted
end Agent104.DFASafety.ActualPositiveSamples
