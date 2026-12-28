import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Core

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tracesMfkGkeeg : List Trace := [
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[11,0], some 10⟩, .f ⟨[2,2,1], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[3,7], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[2,2,6,10], none⟩, .f ⟨[4,4,13,1], none⟩, .f ⟨[8,9,6,3], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[1,5], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[4,8], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[6,10], none⟩, .f ⟨[13,1], none⟩, .f ⟨[4,5], some 2⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[7,11], none⟩, .f ⟨[15,3], none⟩, .f ⟨[6,9], some 6⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[8,12], none⟩, .f ⟨[17,5], none⟩, .f ⟨[8,13], some 10⟩, .f ⟨[17,7], some 2⟩, .f ⟨[8,15,9], none⟩, .f ⟨[17,11,0], none⟩, .f ⟨[8,10,2], some 0⟩, .f ⟨[17,0,5], some 0⟩, .f ⟨[8,8,5,5], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[9,13], none⟩, .f ⟨[10,3], some 8⟩, .f ⟨[1,4,11], none⟩, .f ⟨[2,9,3], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[13,0], some 10⟩, .f ⟨[4,4,1], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[10,6,11], none⟩, .f ⟨[1,7,8], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[1,7,10], none⟩, .f ⟨[2,15,1], none⟩, .f ⟨[5,10,3], none⟩, .f ⟨[11,0,7], none⟩, .f ⟨[2,2,7], some 14⟩, .f ⟨[4,4,15], some 8⟩, .f ⟨[8,9,10], some 18⟩, .f ⟨[17,9,1], some 18⟩, .f ⟨[8,7,11,10], none⟩, .f ⟨[16,15,3,2], none⟩, .f ⟨[7,13,9,5], some 4⟩, .f ⟨[15,6,9,11], some 8⟩, .f ⟨[6,12,16,1,10], none⟩, .f ⟨[13,5,13,4,1], none⟩, .f ⟨[4,9,9,8,5], some 2⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[4,4,4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[2,15,2], some 10⟩, .f ⟨[5,10,6], some 0⟩, .f ⟨[11,0,13], some 0⟩, .f ⟨[2,2,4,4], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[8,9,6], some 10⟩, .f ⟨[16,18,13], some 0⟩, .f ⟨[7,16,13,4], none⟩, .f ⟨[15,13,7,9], none⟩, .f ⟨[6,10,11,16], some 18⟩, .f ⟨[13,1,4,14], some 18⟩, .f ⟨[4,5,5,9,14], none⟩, .f ⟨[8,10,11,9,9], none⟩, .f ⟨[17,1,4,0,0], none⟩, .f ⟨[8,9,5,4,0], some 0⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[11,0,15], some 8⟩, .f ⟨[2,2,6,14], none⟩, .f ⟨[4,4,13,9], none⟩, .f ⟨[8,9,7,0], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[13,0,9], some 8⟩, .f ⟨[4,4,9,17], none⟩, .f ⟨[8,9,9,15], none⟩, .f ⟨[17,9,9,11], none⟩, .f ⟨[8,8,0,2], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[6,14,14,10], none⟩, .f ⟨[13,9,10,2], none⟩, .f ⟨[4,4,1,3], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[7,16,14,9], none⟩, .f ⟨[15,13,10,0], none⟩, .f ⟨[6,10,5,1], some 0⟩, .f ⟨[13,0,11,2], some 0⟩, .f ⟨[4,4,2,4,2], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩, .f ⟨[13,0,9,8,13], some 8⟩, .f ⟨[4,4,9,17,12,12], none⟩, .f ⟨[8,9,9,15,6,6], none⟩, .f ⟨[17,9,9,10,13,12], none⟩, .f ⟨[8,8,0,1,5,7], some 6⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[15,13,9,13], some 8⟩, .f ⟨[6,10,4,4,12], none⟩, .f ⟨[13,0,9,9,5], none⟩, .f ⟨[4,4,9,18,14], some 10⟩, .f ⟨[8,9,9,17,10], some 2⟩, .f ⟨[17,9,9,15,1], some 6⟩, .f ⟨[8,8,0,6,7,7], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[17,9,9,10], some 10⟩, .f ⟨[8,8,0,1,2], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[8,8,0,1,5], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.l ⟨[], some 4⟩, .f ⟨[13,9,10,2,4,13], some 10⟩, .f ⟨[4,4,1,3,6,8,5], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩, .f ⟨[13,0,9,8,12], none⟩, .f ⟨[4,4,9,17,11], some 6⟩, .f ⟨[8,9,9,15,3], some 14⟩, .f ⟨[17,9,9,10,8], some 8⟩, .f ⟨[8,8,0,1,9,16], none⟩, .f ⟨[16,16,0,3,9,13], none⟩, .f ⟨[7,14,7,3,13,3], some 8⟩, .f ⟨[15,8,15,7,6,7], some 16⟩, .f ⟨[6,14,14,13,13,13,14], none⟩, .f ⟨[13,9,10,8,8,8,10], none⟩, .f ⟨[4,4,1,9,16,16,9], some 2⟩, .f ⟨[8,8,3,9,13,13,9], some 6⟩, .f ⟨[16,16,7,9,7,7,9], some 14⟩, .f ⟨[7,14,14,16,16,14,17,4], none⟩, .f ⟨[15,9,10,14,14,10,15,9], none⟩, .f ⟨[6,6,1,6,10,6,7,6], some 0⟩, .f ⟨[12,12,2,13,0,13,14,12], some 0⟩, .f ⟨[3,6,5,6,4,4,9,8,3], none⟩])]

theorem tracesMfkGkeeg_checked :
    testRow starts [6,10,4,4,6] (excluding (basis [5,10] [12]) [[7,16,14], [16,18,14,1]]) tracesMfkGkeeg = true := by
  decide +kernel

theorem optionsMfkGkeeg {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [5,10] [12])) :
    ∃ q ∈ ([[7,16,14], [16,18,14,1]] : List P), M.run M.start [6,10,4,4,6] = M.run M.start q :=
  covers M hN _ (by decide +kernel) hb _ _
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMfkGkeeg_checked)

end Fusion196.FortyFive
