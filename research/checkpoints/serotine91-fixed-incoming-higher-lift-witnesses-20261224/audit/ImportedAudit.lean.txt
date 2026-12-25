import P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses

set_option autoImplicit false
set_option Elab.async false

example :
    P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.eighthWitnesses.length = 57 ∧ P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.eighthWitnesses.all (P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.checkWitness 8) = true :=
  P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.checked_eighth_witnesses

example :
    P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.ninthWitnesses.length = 57 ∧ P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.ninthWitnesses.all (P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.checkWitness 9) = true :=
  P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.checked_ninth_witnesses

example :
    P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.retainedHistories.all (fun ps => decide
      (ps ∈ P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.eighthWitnesses.map (fun row => row.1))) = true :=
  P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.covers_all_retained_eighth

example :
    P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.retainedHistories.all (fun ps => decide
      (ps ∈ P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.ninthWitnesses.map (fun row => row.1))) = true :=
  P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.covers_all_retained_ninth

#print axioms P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.checked_eighth_witnesses
#print axioms P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.checked_ninth_witnesses
#print axioms P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.covers_all_retained_eighth
#print axioms P196.Direct196Nongrowth.FixedIncomingHigherLiftWitnesses.covers_all_retained_ninth
