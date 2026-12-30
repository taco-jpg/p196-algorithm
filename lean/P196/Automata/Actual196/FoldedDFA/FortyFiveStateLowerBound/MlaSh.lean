import P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.Core

namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tracesMlaSh : List Trace := [
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[3,3], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[2,2,6,6], none⟩]),
  (⟨[7], some 18⟩, [.r ⟨[7], some 18⟩, .f ⟨[9,16,14,16], none⟩, .f ⟨[10,6,12,12], some 14⟩, .f ⟨[1,7,9,6,8], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[1,1], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[4,4], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[6,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[7,7], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[8,8], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[9,9], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[13,0], some 2⟩, .f ⟨[4,4,2], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[9,16,7], none⟩, [.r ⟨[7], none⟩, .f ⟨[9,16,14], some 14⟩, .f ⟨[10,6,12,10], none⟩, .f ⟨[1,7,9,4], some 2⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[1,7,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[4,4,0], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[2,15,2], some 2⟩, .f ⟨[5,10,5], some 4⟩, .f ⟨[11,0,11], some 8⟩, .f ⟨[2,2,2,10], none⟩, .f ⟨[4,4,5,1], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[8,9,6], some 2⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[11,0,15], some 0⟩, .f ⟨[2,2,6,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[13,0,9], some 0⟩, .f ⟨[4,4,9,9], none⟩]),
  (⟨[7,16,14,6,1], none⟩, [.r ⟨[6,1], none⟩, .f ⟨[9,16,13,7], some 2⟩, .f ⟨[10,6,11,11,9], none⟩, .f ⟨[1,7,8,4,2], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[6,14,14,6], none⟩, .f ⟨[13,9,9,13], none⟩, .f ⟨[4,4,0,4], some 8⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[7,16,14,5], none⟩, .f ⟨[15,13,9,11], none⟩, .f ⟨[6,10,4,2], some 4⟩, .f ⟨[13,0,9,4], some 8⟩, .f ⟨[4,4,9,13,12], none⟩, .f ⟨[8,9,9,7,6], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[8,9,6,9], some 2⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[15,13,9,13], some 0⟩, .f ⟨[6,10,4,4,4], none⟩, .f ⟨[13,0,9,8,8], none⟩, .f ⟨[4,4,9,17,16], some 16⟩, .f ⟨[8,9,9,15,14], some 14⟩, .f ⟨[17,9,9,11,10], some 10⟩, .f ⟨[8,8,0,2,3,2], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[17,9,9,10], some 2⟩, .f ⟨[8,8,0,1,3], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[8,8,0,1,1], none⟩]),
  (⟨[18,7], some 0⟩, [.l ⟨[], some 0⟩, .f ⟨[13,9,10,2,4,13], some 2⟩, .f ⟨[4,4,1,3,6,8,6], none⟩]),
  (⟨[17,9,9,10,9,8], none⟩, [.r ⟨[], none⟩, .f ⟨[9,16], some 14⟩, .f ⟨[10,6,12], none⟩, .f ⟨[1,7,9], some 6⟩])]

theorem tracesMlaSh_checked :
    testRow starts [18,7] (excluding (basis [11,0] [12]) [[16,18,14,1]]) tracesMlaSh = true := by
  decide +kernel

theorem optionsMlaSh {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) (basis [11,0] [12])) :
    ∃ q ∈ ([[16,18,14,1]] : List P), M.run M.start [18,7] = M.run M.start q :=
  covers M hN _ (by decide +kernel) hb _ _
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ tracesMlaSh_checked)

end Fusion196.FortyFive
