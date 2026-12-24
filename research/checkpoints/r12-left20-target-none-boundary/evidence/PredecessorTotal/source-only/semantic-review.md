# Same-state total predecessor interface

Status: source-only draft, not elaborated, replayed, or accepted. No native process was launched. Source SHA256: `4175c045d29904305cfbe5eff0221ab06ed0e270428ac833db001ffc508b4474`.

## Concrete obligation closed conditionally

The accepted `PredecessorTrace.Main.left20_predecessor_trace` supplies one coherent pair of functions `S : Fin 228 -> BoundaryState` 和 `N : Fin 228 -> PredecessorState`. Its `PredecessorEdge` permits a vacuous branch when either endpoint's `previous` is `none`. The accepted conditional `NineteenLiteral.predecessor_ne_none_of_empty` removes that branch for every supplied actual state, under the exact original-trajectory premise `NineteenLiteral.survivors = []`.

The new module applies these accepted results to the same `S` 和 `N`, including the final227-to0 edge. It defines only a readout `coefficient p = p.previous.getD 0`; both endpoint equations prove `previous = some (coefficient ...)`, so the default cannot alter a physical coefficient. No replacement state, carry, prefix, or coefficient is chosen.

The two public draft endpoints are:

- `NeutralNineBoundaryClock.PredecessorTrace.total_rules_of_trace_of_empty`: strengthen any supplied actual refined/predecessor trace without replacing either function.
- `NeutralNineBoundaryClock.PredecessorTrace.left20_total_predecessor_trace_of_empty`: consume the accepted actual trace constructor, retaining all original realization/edge predicates, 和 attach the total scalar rules.

## Exact scalar interface

Write `w = coefficient p`, `v = coefficient q`, `a = p.inlet`, `c = s.carry`, 和 `x = s.defect`. `TotalPredecessorRules` records both original `some` identities, both coefficient bounds18, both run bounds18, both inlet bounds1, 和 both original source/target carry equations. It retains the accepted four-edge pin on selected even defects.

For an even source it activates:

`v = (x + (w+a)/10)%10 + (w+c)%10`.

For an odd source with zero extra gain, `z.run = s.run + move t`, it activates both:

`z.defect = (x + (w+a)/10)%10 + (x+(1-c))%10`,

`v = (w+a)%10 + (w+(x+(1-c))/10)%10`.

For an odd positive-gain edge it reuses, without a new absorption proof:

`w = 4 + 10*c` 和 `a = 1-c`.

These are direct specializations of accepted `GoodPredecessor`, `PinnedPredecessor`, `PredecessorEdge`, 和 `positive_edges_of_trace`. The new proof does not evaluate transition arithmetic or perform a graph census.

## Assumptions preserved

The actual constructor keeps the original explicit odd same-carry clock:

`forall t, t < 228 -> t%2 = 1 -> leftCarry (P ((t+1)%228)) ((t+1)%228) = leftCarry (P t) t`.

The supplied-trace endpoint does not infer this clock: its existing refined boundary trace is an input. Both endpoints retain actual `LeftCaps228 P` 和 width20 hypotheses. The survivor-emptiness premise is explicit, 和 the module imports accepted conditional `Actual`, not pending `Certificate` or `Exclusion`.

There is no cap-existence theorem, projected-cycle converse, period76 identification of physical rows, or conclusion about196 membership. Actual row indices remain modulo228. The new rule does not supply a positive-gain equation for the target predecessor; that remains outside its conclusion.

## Deduplication 和 mathematical limits

Read-only source searches covered accepted `PredecessorTrace.Main`, `Data`, `Entering`, `Leaving`, `Positive`, `FourStepNeighbor`, `UnitGainState`, `UnitGainCycle`, `State`, 和 current conditional `NineteenLiteral.Actual`. No matching total same-state scalar consumer was found. The existing `Positive.positive_edges_of_trace` already handles source-none on positive edges; this proof is reused exactly. Its absorption argument is not repeated.

Once the finite certificate is accepted, the accepted no-none theorem already eliminates every actual entering, leaving, 和 saturated-target none branch. Additional special-case none proofs would then be redundant. The focused draft instead activates the retained equations globally.

No accepted theorem found in the inspected sources forces a refined trace to reach run19, so no direct contradiction from the stronger bound is claimed. The explicit accepted `UnitGainCycle` examples include code97, whose decoded run is19; those particular controls fail the new bound, but their failure does not establish absence of every refined projected cycle. No additional census was attempted.

## Source provenance 和 static audit

- Main/Data accepted snapshot: `cec82219800735eb3424bbc6d91e48f6a1e3273e`.
- Positive accepted snapshot: `8caab81499614e359f6fa0341f526c9951575a6e`.
- Conditional Actual/Domain accepted source: `8de146372a0bdedcb4528087f7d92e80eec42ac0`, CI run51648398273. The actual receipts were read: canonical build, fresh replay, 和 endpoint audit passed; unrelated workflow maintenance failed on the absent checkpoint-audit script.
- `source-closure.json` records all123 transitive P196 modules: one new source-only Total module 和122 byte-exact accepted dependency sources.
- `registry-fragment.json` is a pending raw-shaped single-project fragment with the two exact public endpoints. It has not been installed in an active registry.
- Static source inspection found no `sorry`, `admit`, or `sorryAx`. This does not replace compilation or axiom audit.

All pending files are under `evidence/PredecessorTotal/source-only`; active CI6, Certificate, Exclusion, 和 their accepted artifacts were not modified.
