import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Core

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tracesMlaNh : List Trace := [
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[3], some 6⟩]),
  (⟨[11,0,15,8], none⟩, [.r ⟨[8], none⟩, .f ⟨[4,11,15], some 16⟩, .f ⟨[9,3,12], some 14⟩, .f ⟨[18,7,5], some 10⟩, .f ⟨[9,16,12,6], none⟩, .f ⟨[10,6,10,9], some 12⟩, .f ⟨[1,7,7,1,3], none⟩]),
  (⟨[15], some 16⟩, [.r ⟨[15], some 16⟩, .f ⟨[4,11,13,13], none⟩, .f ⟨[9,3,8,8], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[1], some 2⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[4], some 8⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[6], some 12⟩, .f ⟨[13], some 4⟩, .f ⟨[4,8], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[7], some 14⟩, .f ⟨[15], some 8⟩, .f ⟨[6,14], none⟩, .f ⟨[13,9], none⟩, .f ⟨[4,4], some 0⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[8], some 16⟩, .f ⟨[17], some 12⟩, .r ⟨[], some 12⟩, .f ⟨[4,11,10], none⟩, .f ⟨[9,3,2], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[9], some 18⟩, .f ⟨[10,8], none⟩, .f ⟨[1,9], some 16⟩, .f ⟨[3,9], some 12⟩, .f ⟨[7,9], some 4⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[13,1], none⟩, .f ⟨[4,5], some 2⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[4,11,14], some 14⟩, .f ⟨[9,3,10], some 10⟩, .f ⟨[18,7,1], some 2⟩, .f ⟨[9,16,8,3], none⟩, .f ⟨[10,6,15,11], some 6⟩, .f ⟨[1,7,12,8,8], none⟩, .f ⟨[2,15,4,17,16], none⟩, .f ⟨[5,10,10,15,14], none⟩, .f ⟨[11,1,2,12,10], none⟩, .f ⟨[2,3,3,5,4], some 2⟩]),
  (⟨[10,6,14], some 14⟩, [.r ⟨[14], some 14⟩, .f ⟨[4,11,12,10], none⟩, .f ⟨[9,3,6,2], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[4,4], some 0⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[2,15,3], none⟩, .f ⟨[5,10,7], none⟩, .f ⟨[11,0,15], none⟩, .f ⟨[2,2,6], some 12⟩, .f ⟨[4,4,13], some 4⟩, .f ⟨[8,9,6], some 10⟩, .f ⟨[16,18,13], some 0⟩, .f ⟨[7,16,13,4], none⟩, .f ⟨[15,13,7,9], none⟩, .f ⟨[6,10,11,16], some 18⟩, .f ⟨[13,1,4,14], some 18⟩, .f ⟨[4,5,5,9,14], none⟩, .f ⟨[8,10,11,9,9], none⟩, .f ⟨[17,1,4,0,0], none⟩, .f ⟨[8,9,5,4,0], some 0⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[8,9,7], none⟩]),
  (⟨[5,10,7,4], none⟩, [.r ⟨[4], none⟩, .f ⟨[4,11,11], some 8⟩, .f ⟨[9,3,3], some 18⟩, .f ⟨[18,6,7], some 16⟩, .f ⟨[9,15,13,14], none⟩, .f ⟨[10,5,10,9], some 10⟩, .f ⟨[1,6,6,1,1], none⟩]),
  (⟨[6,10,4,4,6], some 4⟩, [.r ⟨[4,6], some 4⟩, .f ⟨[4,11,11,10,10], none⟩, .f ⟨[9,3,4,2,2], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[15,13,10], none⟩, .f ⟨[6,10,5], some 2⟩, .f ⟨[13,0,11], some 4⟩, .f ⟨[4,4,2,6], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[6,14,14], some 12⟩, .f ⟨[13,9,10], some 6⟩, .f ⟨[4,4,1,7], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[7,16,14], some 10⟩, .f ⟨[15,13,10], some 2⟩, .f ⟨[6,10,5,3], none⟩, .f ⟨[13,0,11,6], none⟩, .f ⟨[4,4,2,8], some 12⟩, .f ⟨[8,8,4,17], some 4⟩, .f ⟨[16,16,9,14], some 10⟩, .f ⟨[7,14,7,5,6], none⟩, .f ⟨[15,8,15,10,12], none⟩, .f ⟨[6,14,14,7,4], some 6⟩, .f ⟨[13,9,9,15,8], some 12⟩, .f ⟨[4,4,0,6,14,11], none⟩, .f ⟨[8,8,0,13,9,4], none⟩, .f ⟨[16,16,1,6,9,9], none⟩, .f ⟨[7,14,8,7,15,18], some 18⟩, .f ⟨[15,8,17,15,11,18], some 18⟩, .f ⟨[6,14,16,14,8,11,18], none⟩, .f ⟨[13,9,14,9,18,3,18], none⟩, .f ⟨[4,4,5,5,9,12,12], some 18⟩, .f ⟨[8,8,10,11,9,5,6], some 18⟩, .f ⟨[16,17,1,3,9,11,13], some 16⟩, .f ⟨[7,15,9,4,13,1,6,11], none⟩, .f ⟨[15,10,9,10,6,3,13,3], none⟩, .f ⟨[6,7,1,1,7,9,7,7], some 6⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[8,9,7,0], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[15,13,9,13], none⟩, .f ⟨[6,10,4,4], some 8⟩, .f ⟨[13,0,9,8], some 16⟩, .f ⟨[4,4,9,17,15], none⟩, .f ⟨[8,9,9,15,12], none⟩, .f ⟨[17,9,9,11,6], none⟩, .f ⟨[8,8,0,2,8], some 12⟩, .f ⟨[16,16,0,4,17], some 4⟩, .f ⟨[7,14,7,4,12,12], none⟩, .f ⟨[15,8,15,9,5,6], none⟩, .f ⟨[6,14,14,5,15,11], some 12⟩, .f ⟨[13,9,9,12,11,4], some 6⟩, .f ⟨[4,4,0,3,5,6,10], none⟩, .f ⟨[8,8,0,6,10,13,1], none⟩, .f ⟨[16,16,0,13,1,7,3], none⟩, .f ⟨[7,14,7,4,5,8,10], some 6⟩, .f ⟨[15,8,15,8,10,17,0], some 14⟩, .f ⟨[6,14,14,14,9,9,8,5], none⟩, .f ⟨[13,9,10,9,9,9,17,10], none⟩, .f ⟨[4,4,1,1,0,0,8,9], some 2⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[17,9,9,11], none⟩, .f ⟨[8,8,0,2], some 4⟩]),
  (⟨[16,18,14,1], some 0⟩, [.r ⟨[], some 0⟩, .f ⟨[4,11,7], none⟩, .f ⟨[9,2,15], none⟩, .f ⟨[18,5,11], none⟩, .f ⟨[9,14,7], some 4⟩, .f ⟨[10,4,12,11], none⟩, .f ⟨[1,5,7,5], some 4⟩]),
  (⟨[13,7], none⟩, [.l ⟨[], none⟩, .f ⟨[8,8,0,1], some 2⟩]),
  (⟨[6,14,14,10,11,16,16], some 14⟩, [.r ⟨[16], some 14⟩, .f ⟨[4,11,14,12], none⟩, .f ⟨[9,3,10,6], none⟩, .f ⟨[18,7,0,13], none⟩, .f ⟨[9,16,7,4], some 8⟩, .f ⟨[10,6,14,11,12], none⟩, .f ⟨[1,7,11,7,5], some 6⟩, .f ⟨[2,15,2,15,10], some 12⟩, .f ⟨[5,10,6,11,2], some 6⟩, .f ⟨[11,0,14,2,5], some 12⟩, .f ⟨[2,2,5,7,7,8], none⟩])]

theorem tracesMlaNh_checked :
    testRow starts [13,7] (excluding (basis [11,0] [12]) [[17,9,9,10,9,8]]) tracesMlaNh = true := by
  decide +kernel

theorem optionsMlaNh {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [11,0] [12])) :
    ∃ q ∈ ([[17,9,9,10,9,8]] : List P), M.run M.start [13,7] = M.run M.start q :=
  covers M hN _ (by decide +kernel) hb _ _
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlaNh_checked)

end Fusion196.FortyFive
