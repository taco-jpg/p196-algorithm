import P196.OriginalMotifUpperClock

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget

set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L T : Nat)
    (ha : Admissible L q) (hT : 0 < T)
    (hhead : (iterPairs q L T).2 0 = q 0)
    (hequality : T+4*L = 4*(iterPairs q L T).1),
    T%4=0 ∧ ∃ k : Nat, k≤3 ∧ ∀ j : Nat,
      carry (iterPairs q L ((k+j)%T)).2
        (iterPairs q L ((k+j)%T)).1 =
          if j%4=3 then 1 else 0 :=
  @P196.OriginalMotifUpperClock.actual_quarter_window_clock

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j<t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (hequality : t=8*budgetSum x t),
    ∃ k : Nat, k≤3 ∧ ∀ j : Nat,
      carry
        (iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) ((k+j)%t)).2
        (iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) ((k+j)%t)).1 =
        if j%4=3 then 1 else 0 :=
  @P196.OriginalMotifUpperClock.motif_upper_budget_clock

#print axioms P196.OriginalMotifUpperClock.actual_quarter_window_clock
#print axioms P196.OriginalMotifUpperClock.motif_upper_budget_clock
