import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Core

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tracesMlFk : List Trace := [
  (⟨[11,0,15,8], none⟩, [.r ⟨[0,15,8], none⟩, .f ⟨[11,0,2,10,17], none⟩, .r ⟨[0,2,10,17], none⟩, .f ⟨[11,0,1,5,1,16], none⟩, .r ⟨[0,1,5,1,16], none⟩, .f ⟨[11,0,1,2,10,3,13], none⟩, .f ⟨[2,2,1,3,3,4,7], some 8⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[3,10,11], some 8⟩, .f ⟨[7,1,3], some 18⟩, .f ⟨[14,2,7], some 16⟩, .f ⟨[5,7,9,14], none⟩, .f ⟨[10,15,9,9], none⟩, .f ⟨[1,7,6,0], some 0⟩]),
  (⟨[11,0,15,8], none⟩, [.r ⟨[8], none⟩, .f ⟨[11,0,17], none⟩, .f ⟨[2,2,8], some 16⟩, .f ⟨[4,4,17], some 12⟩, .f ⟨[8,9,15], some 6⟩, .f ⟨[17,9,10], some 14⟩, .f ⟨[8,8,1,6], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[6,14], some 14⟩, .f ⟨[11,0,14,9], some 10⟩, .f ⟨[2,2,5,5,1], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[4,11,11], some 8⟩, .f ⟨[9,3,3], some 18⟩, .f ⟨[18,6,7], some 16⟩, .f ⟨[9,15,13,14], none⟩, .f ⟨[10,5,10,9], some 10⟩, .f ⟨[1,6,6,1,1], none⟩]),
  (⟨[15], some 16⟩, [.r ⟨[], some 16⟩, .f ⟨[11,1], some 14⟩, .f ⟨[2,3,6], none⟩]),
  (⟨[16,16,0,2,1,17], some 14⟩, [.r ⟨[16,0,2,1,17], some 14⟩, .f ⟨[11,1,13,1,4,3,15], some 10⟩, .f ⟨[2,3,5,5,5,7,9,7], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[8,15,11], some 8⟩, .f ⟨[17,11,3], some 18⟩, .f ⟨[8,10,5,12], none⟩, .f ⟨[17,0,12,5], none⟩, .r ⟨[0,12,5], none⟩, .f ⟨[11,0,2,4,11], none⟩, .f ⟨[2,2,2,6,6], some 4⟩]),
  (⟨[18,7], some 0⟩, [.r ⟨[7], some 0⟩, .f ⟨[11,0,15], some 0⟩, .f ⟨[2,2,6,6], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[13,0,15,8], none⟩, .f ⟨[4,4,6,14], some 16⟩, .f ⟨[8,8,13,9], some 14⟩, .f ⟨[16,17,7,0], some 10⟩, .f ⟨[7,15,15,7,1], none⟩, .f ⟨[15,11,11,15,2], none⟩, .f ⟨[6,8,4,8,8], some 4⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[10,6,14,11], some 8⟩, .f ⟨[1,7,11,7,10], none⟩, .f ⟨[2,15,2,16,1], none⟩, .f ⟨[5,10,6,12,3], none⟩, .f ⟨[11,0,14,4,7], none⟩, .f ⟨[2,2,5,9,11], some 14⟩, .f ⟨[4,4,11,9,3], some 10⟩, .f ⟨[8,9,2,9,8], some 0⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩, .f ⟨[11,1,10], some 10⟩, .f ⟨[2,3,2,2], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[4,4,7,11], some 8⟩, .f ⟨[8,8,15,2], some 18⟩, .f ⟨[16,17,10,6], some 16⟩, .f ⟨[7,15,9,7,13], none⟩, .f ⟨[15,10,9,16,7], none⟩, .f ⟨[6,7,1,7,14], some 14⟩, .f ⟨[12,14,2,15,9], some 10⟩, .f ⟨[3,8,7,8,6,1], none⟩]),
  (⟨[1,7,11,10], none⟩, [.r ⟨[10], none⟩, .f ⟨[11,1,2], none⟩, .f ⟨[2,3,3], some 4⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[9], some 14⟩, .f ⟨[11,1,0], some 10⟩, .f ⟨[2,3,1,1], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩, .f ⟨[11,0,9], none⟩, .f ⟨[2,2,9], some 18⟩, .f ⟨[4,5,9], some 16⟩, .f ⟨[8,11,9], some 12⟩, .f ⟨[17,3,0], some 6⟩, .f ⟨[8,11,3,6], none⟩, .f ⟨[17,2,7,12], none⟩, .f ⟨[8,10,9,10], some 6⟩, .f ⟨[17,1,0,1], some 14⟩, .f ⟨[8,9,1,1,6], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩, .f ⟨[11,0,9,12], some 8⟩, .f ⟨[2,2,10,2,11], none⟩, .f ⟨[4,5,0,6,3], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩, .f ⟨[11,0,13,2], none⟩, .f ⟨[2,2,4,6], some 4⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩, .f ⟨[6,14,14,13,11], some 8⟩, .f ⟨[13,9,10,8,3], some 18⟩, .f ⟨[4,4,1,9,11,12], none⟩, .f ⟨[8,8,3,9,3,6], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[1], some 0⟩, .f ⟨[11,0,3], some 0⟩, .f ⟨[2,2,3,3], none⟩]),
  (⟨[4,4,13,9], some 14⟩, [.r ⟨[], some 14⟩, .f ⟨[11,1], some 10⟩, .f ⟨[2,3,2], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[1], none⟩, .f ⟨[11,0,3], none⟩, .f ⟨[2,2,3], some 6⟩]),
  (⟨[5,10,7,4], none⟩, [.l ⟨[7,4], none⟩]),
  (⟨[8,9,9,15,4,4], none⟩, [.r ⟨[4,4], none⟩, .f ⟨[11,0,9,8], none⟩, .f ⟨[2,2,9,17], some 16⟩, .f ⟨[4,5,9,15], some 14⟩, .f ⟨[8,11,9,11], some 10⟩, .f ⟨[17,3,0,4], some 2⟩, .f ⟨[8,11,3,4,6], none⟩, .f ⟨[17,2,7,8,12], none⟩, .f ⟨[8,10,9,15,11], some 6⟩, .f ⟨[17,1,0,12,3], some 14⟩, .f ⟨[8,9,1,3,6,8], none⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩, .f ⟨[11,0], some 2⟩, .f ⟨[2,2,2], none⟩]),
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩, .f ⟨[11,1,14], some 10⟩, .f ⟨[2,3,6,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩, .f ⟨[11,1], none⟩, .f ⟨[2,3], some 2⟩])]

theorem tracesMlFk_checked :
    testRow starts [5,10] (excluding (basis [11] [12]) [[17,9,9,10]]) tracesMlFk = true := by
  decide +kernel

theorem optionsMlFk {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [11] [12])) :
    ∃ q ∈ ([[17,9,9,10]] : List P), M.run M.start [5,10] = M.run M.start q :=
  covers M hN _ (by decide +kernel) hb _ _
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlFk_checked)

end Fusion196.FortyFive
