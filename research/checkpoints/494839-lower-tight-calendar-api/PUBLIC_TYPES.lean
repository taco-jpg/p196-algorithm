import P196.OriginalMotifLowerTightCalendar
open P196.OriginalMotifLowerTightCalendar
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent4.Saturation P196.Agent4.WholeWord
set_option autoImplicit false
example : Nat → Nat → Nat := outerGrow
example : Nat → Nat → Nat := outerNext
example : Nat → Nat := tightRank
example : Nat → Nat := tightPhase
example : ∀ (a r : Nat → Nat) (p : Nat),
    0<p → (∀ i, i<p → 0<a i ∧ a i≤18) →
    (∀ i, i<p → r i≤1) →
    (∀ i, i<p → outerNext (a i) (r i)=a (i+1)) →
    a p=a 0 → p=4*total (fun i => outerGrow (a i) (r i)) p →
    ∃ o, o<4 ∧ p%4=0 ∧
      ∀ i, i<p → tightPhase (a i)=(o+i)%4 ∧
        outerGrow (a i) (r i)=(if (o+i)%4=3 then 1 else 0) :=
  lower_tight_closed_outer_calendar
example : ∀ (q : Nat → Nat) (L p : Nat), 0<p → Admissible L q →
    3≤L → prefix3 (iterPairs q L p).2=prefix3 q →
    4*(iterPairs q L p).1=4*L+p →
    ∃ o, o<4 ∧ p%4=0 ∧ ∀ i, i<p →
      tightPhase ((iterPairs q L i).2 0)=(o+i)%4 ∧
      overflowAt q L i=(if (o+i)%4=3 then 1 else 0) :=
  lower_tight_actual_calendar
#print axioms P196.OriginalMotifLowerTightCalendar.lower_tight_closed_outer_calendar
#print axioms P196.OriginalMotifLowerTightCalendar.lower_tight_actual_calendar
