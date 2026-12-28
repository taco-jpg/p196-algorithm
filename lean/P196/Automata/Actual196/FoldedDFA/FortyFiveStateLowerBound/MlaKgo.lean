import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Core

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tracesMlaKgo : List Trace := [
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[2,2,5], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[3,8], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[2,2,6,11], none⟩, .f ⟨[4,4,13,3], none⟩, .f ⟨[8,9,6,7], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[5], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[3], some 8⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[5], some 8⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[7], some 8⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[9], some 8⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[11], some 8⟩, .f ⟨[2,10], none⟩, .f ⟨[5,1], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[13], some 8⟩, .f ⟨[4,12], none⟩, .f ⟨[9,5], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[15], some 8⟩, .f ⟨[6,14], none⟩, .f ⟨[13,9], none⟩, .f ⟨[4,4], some 0⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[9,7,0], some 10⟩, .f ⟨[1,7,11,4,17,7,1], none⟩, .f ⟨[2,15,2,10,14,15,2], none⟩, .f ⟨[5,10,6,1,10,11,5], none⟩, .f ⟨[11,0,13,3,1,3,11], none⟩, .f ⟨[2,2,4,7,4,4,5], some 4⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[10,4], none⟩, .f ⟨[1,5], some 8⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[1,6], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[4,9], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[6,11], none⟩, .f ⟨[13,3], none⟩, .f ⟨[4,7], some 6⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[7,12], none⟩, .f ⟨[15,5], none⟩, .f ⟨[6,11], some 10⟩, .f ⟨[13,3], some 2⟩, .f ⟨[4,7,5], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[8,13], none⟩, .f ⟨[17,7], none⟩, .f ⟨[8,15], some 14⟩, .f ⟨[17,11], some 10⟩, .r ⟨[11], some 10⟩, .f ⟨[1,7,11,7,3], none⟩, .f ⟨[2,15,2,15,6], none⟩, .f ⟨[5,10,6,10,13], none⟩, .f ⟨[11,0,14,1,8], none⟩, .f ⟨[2,2,5,6,9], some 16⟩, .f ⟨[4,4,10,13,9], some 12⟩, .f ⟨[8,9,1,8,0], some 6⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[9,14], none⟩, .f ⟨[10,4], some 10⟩, .f ⟨[1,5,5], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[2,15], some 8⟩, .f ⟨[5,10], some 18⟩, .f ⟨[11,1], some 18⟩, .f ⟨[2,3,10], none⟩, .f ⟨[4,7,1], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[4,5], some 8⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[8,9], some 8⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[13,1], some 10⟩, .f ⟨[4,5,2], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[17,9], some 8⟩, .f ⟨[8,7,18], none⟩, .f ⟨[16,15,17], none⟩, .f ⟨[7,13,14], some 16⟩, .f ⟨[15,7,10], some 14⟩, .f ⟨[6,13,8,6], none⟩, .f ⟨[13,6,17,12], none⟩, .f ⟨[4,10,14,11], some 6⟩, .f ⟨[9,1,10,3], some 14⟩, .f ⟨[18,3,0,8], some 8⟩, .f ⟨[9,12,3,8,16], none⟩, .f ⟨[10,2,6,11,15], some 14⟩, .f ⟨[1,3,8,8,8,11], none⟩, .f ⟨[2,6,16,16,17,3], none⟩, .f ⟨[4,13,13,14,15,7], none⟩, .f ⟨[9,7,8,10,11,15], none⟩, .f ⟨[18,14,17,1,4,12], none⟩, .f ⟨[9,14,13,9,5,7], some 6⟩, .f ⟨[10,4,9,3,15,12,13], none⟩, .f ⟨[1,5,13,12,9,9,7], some 8⟩, .f ⟨[2,11,7,5,9,9,15], some 16⟩, .f ⟨[5,2,15,11,9,9,11], some 14⟩, .f ⟨[10,5,11,4,0,0,4], some 10⟩, .f ⟨[1,6,7,6,4,0,4,5], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[10,6,12], none⟩, .f ⟨[1,7,9], some 6⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[1,7,11], none⟩, .f ⟨[2,15,3], none⟩, .f ⟨[5,10,7], none⟩, .f ⟨[11,0,15], none⟩, .f ⟨[2,2,6], some 12⟩, .f ⟨[4,4,13], some 4⟩, .f ⟨[8,9,6], some 10⟩, .f ⟨[16,18,13], some 0⟩, .f ⟨[7,16,13,4], none⟩, .f ⟨[15,13,7,9], none⟩, .f ⟨[6,10,11,16], some 18⟩, .f ⟨[13,1,4,14], some 18⟩, .f ⟨[4,5,5,9,14], none⟩, .f ⟨[8,10,11,9,9], none⟩, .f ⟨[17,1,4,0,0], none⟩, .f ⟨[8,9,5,4,0], some 0⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[4,4,5], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[2,15,3], some 10⟩, .f ⟨[5,10,8], some 0⟩, .f ⟨[11,0,17], some 0⟩, .f ⟨[2,2,8,8], none⟩]),
  (⟨[2,2,6,14], some 16⟩, [.r ⟨[14], some 16⟩, .f ⟨[1,7,11,10,12], none⟩, .f ⟨[2,15,3,2,6], none⟩, .f ⟨[5,10,7,4,12], none⟩, .f ⟨[11,0,15,9,5], none⟩, .f ⟨[2,2,6,5,15], some 10⟩, .f ⟨[4,4,12,11,11], some 2⟩, .f ⟨[8,9,5,4,3], some 6⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[8,9,7], some 10⟩, .f ⟨[16,18,15], some 0⟩, .f ⟨[7,16,15,6], none⟩, .f ⟨[15,13,11,13], none⟩, .f ⟨[6,10,6,6], some 8⟩, .f ⟨[13,0,13,12], some 16⟩, .f ⟨[4,4,4,7,10], none⟩, .f ⟨[8,8,8,15,1], none⟩, .f ⟨[16,16,17,10,3], none⟩, .f ⟨[7,14,15,9,4], some 6⟩, .f ⟨[15,9,11,9,9], some 12⟩, .f ⟨[6,6,2,2,0,3], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩, .f ⟨[1,7,11,9], some 8⟩, .f ⟨[2,15,2,9], some 18⟩, .f ⟨[5,10,6,9], some 16⟩, .f ⟨[11,0,14,9], some 12⟩, .f ⟨[2,2,5,5,3], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[13,0,10], some 8⟩, .f ⟨[4,4,1,9], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[15,13,10], some 10⟩, .f ⟨[6,10,5,2], none⟩, .f ⟨[13,0,11,4], none⟩, .f ⟨[4,4,2,6], some 8⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[0], some 10⟩, .f ⟨[1,7,11,5,1], none⟩, .f ⟨[2,15,2,11,2], none⟩, .f ⟨[5,10,6,2,5], none⟩, .f ⟨[11,0,13,4,10], none⟩, .f ⟨[2,2,4,8,5], some 2⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[6,14,14,11], none⟩, .f ⟨[13,9,10,4], none⟩, .f ⟨[4,4,1,5], some 8⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩, .f ⟨[1,7,11,6,1], none⟩, .f ⟨[2,15,2,13,2], none⟩, .f ⟨[5,10,6,6,5], none⟩, .f ⟨[11,0,13,12,10], none⟩, .f ⟨[2,2,4,7,4], some 2⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[15,13,9,14], some 8⟩, .f ⟨[6,10,4,5,13], none⟩, .f ⟨[13,0,9,11,7], none⟩, .f ⟨[4,4,10,1,9], some 14⟩, .f ⟨[8,9,0,4,9], some 8⟩]),
  (⟨[8,9,7,0], some 10⟩, [.r ⟨[], some 10⟩, .f ⟨[1,7,11,6], none⟩, .f ⟨[2,15,2,13], none⟩, .f ⟨[5,10,6,7], none⟩, .f ⟨[11,0,13,14], none⟩, .f ⟨[2,2,4,9], some 10⟩, .f ⟨[4,4,9,9], some 0⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[17,9,9,11], some 10⟩, .f ⟨[8,8,0,2,3], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩, .f ⟨[1,7,11,5], none⟩, .f ⟨[2,15,2,11], none⟩, .f ⟨[5,10,6,3], none⟩, .f ⟨[11,0,13,6], none⟩, .f ⟨[2,2,4,10], some 12⟩, .f ⟨[4,4,9,1], some 6⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[8,8,0,1,6], none⟩]),
  (⟨[10,6,14], some 14⟩, [.l ⟨[], some 14⟩, .f ⟨[13,9,10,2,4,14], some 10⟩, .f ⟨[4,4,1,3,6,9,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩, .f ⟨[1,7,11], some 10⟩, .f ⟨[2,15,3], some 2⟩, .f ⟨[5,10,7], some 4⟩, .f ⟨[11,0,15], some 8⟩, .f ⟨[2,2,6,14], none⟩, .f ⟨[4,4,13,9], none⟩, .f ⟨[8,9,7,0], none⟩])]

theorem tracesMlaKgo_checked :
    testRow starts [10,6,14] (excluding (basis [11,0] [12]) [[4,4,13,9]]) tracesMlaKgo = true := by
  decide +kernel

theorem optionsMlaKgo {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [11,0] [12])) :
    ∃ q ∈ ([[4,4,13,9]] : List P), M.run M.start [10,6,14] = M.run M.start q :=
  covers M hN _ (by decide +kernel) hb _ _
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlaKgo_checked)

end Fusion196.FortyFive
