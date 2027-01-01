# Original196 motif control-phase period bound

Status: complete ordinary Lean source and imported-type driver; native entry pending.
Module: P196.OriginalMotif196PeriodBound.
Source: 8d96ee18eb0c0bd649fec058db9f5264e6021e2f.
Driver: de5fb0e6cb537c6f8b0269a72aff2f6a863ebc3e.

## Exact result

An exact MotifDynamics control-phase cycle that enters the literal original196 numeric orbit has even period. If its period is positive, it is at least eight. The supplied-row wrapper takes the original canonical digits, column sums, admissibility and foldPrefix equality, and retains the explicit fact that a represented row n evaluates to numeric row n+1.

The four public endpoints are motif_phase_cycle_states, actual196_motif_phase_period_even, actual196_motif_phase_period_at_least_eight, and supplied_actual196_motif_phase_period_at_least_eight. Every endpoint has a complete quantified imported example with an explicit @ theorem RHS and a matching qualified source/driver audit.

## Phase equality and exact offset

The hypothesis is (certificateState C i k t).1 = i. Since the transition schedule depends only on the control phase, starting at any offset gives the same phases. The semigroup law for certificateState therefore proves the exact j-cycle state
(i, k + G*j), where G is the offset accumulated over t steps from offset zero.

Equality of two Frame values at unrelated phases is never used to infer schedule repetition. No control state, edge path, terminal, true center, or layout premise is replaced.

## Mass and original numeric entry

For a Frame f, the sum of all full coefficients is
2*(sum f.left + (k+1)*sum f.motif + sum f.right) + sum f.center.toList.
Thus the three returned phases at 0,t,2*t have zero second difference in mass.

The accepted MotifEdge theorem supplies the exact original stepWord and readiness at every offset. Accepted value_stepWord gives the same numeric reverse-and-add orbit at every intermediate step. A small decimal-value modulo9 adapter transfers full coefficient mass to that numeric orbit.

The public OriginalModNinePhase interface supplies the literal original196 phase and the accepted affine-midpoint parity implication. It has no profile, stock-color, rank, Low, or recurrence premise.

## Excluding positive periods below eight

Even positive periods below eight are two, four, or six. Four and six contradict the exact current NoFour and PositiveReturn/NoSix endpoints after transferring the phase return to initial offset two. A two-step phase return repeats three times and gives a six-step return. This argument uses exact phase repetition, including all intermediate original steps.

## Scope and qualification

No safety predicate, safety-loop premise, ActualProfile, GreatestActual, stock-drift assumption, or certificate-existence claim is introduced. The result constrains any exact actual196 phase-cycle witness; it does not construct such a witness or prove the original196 conjecture.

Current authority is Root actual118/current1021 after Native7. PrefixCycle and PositiveReturn are accepted source/type suppliers. NoFour and OriginalModNinePhase have closed source/type peers and remain native pending. The new module is unentered. The 26-module cone contains 23 qualified suppliers, these two pending parents, and the new module.

The two private list-sum adapters are literal accepted Native6 parity-source reuse. Their complete donor declarations and full defining source are recorded separately from the import cone. The accepted finite modulo9 proof is called through its public extraction; no arithmetic grid is evaluated by this work.

All original source/type/provider/native/endpoint/ref executions by this author are zero.
