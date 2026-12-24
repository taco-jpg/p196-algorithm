# Fixed five-column cycle: six-column lift obstruction

Status: COMPLETE EXCLUDED LEAN SOURCE, UNCOMPILED. Native attempts: 0.
No branch activation, workflow launch, or change to the verified source tree.

## Exact scope and result

The previously saved 21-edge five-column cycle does not admit even one
21-edge traversal after adjoining a sixth coefficient in 0..18. Its fixed
21-edge entry path from [1,7,15,11,4] also has no six-column lift.

This is an obstruction to two specified paths in the local
prefixPredecessors model. It does not exclude other paths, other cycles,
any of the five concentrated six-column roots, or any actual ordinary orbit.

The requested concentrated roots were:
[1,7,15,10,9,8], [1,7,15,10,9,9],
[1,7,15,11,4,5], [1,7,15,11,4,6], [1,7,15,11,4,7].
The frozen output preserves each root's successive state sets.

## Minimal obstruction

The cycle contains these consecutive five-column vertices:

[15,7,6,4,9] -> [7,13,12,11,14] ->
[16,15,15,5,9] -> [8,7,17,12,9].

Starting with every sixth state 0..18, the possible sixth states become
0..9, then {0}, then the empty set. A separate entry-path fragment is

[9,3,12,2,3] -> [4,11,15,10,11] ->
[13,7,8,2,9] -> [6,13,13,10,14],

with the same state-set pattern. Both fragments have three edges. The saved
path-only interval check found no empty one-edge or two-edge interval.

For the cycle fragment, the first edge is nongrowing and its source fifth
coefficient is14 with inner high port0. This forces the source sixth
coefficient below10. The next growth edge has source fifth coefficient9
and both relevant incoming ports0; a target sixth coefficient below10
therefore forces source sixth coefficient0. The final nongrowing edge has
low incoming port1 and high outgoing port0: its emitted sixth coefficient
cannot equal0. The entry fragment uses the same three scalar restrictions.

## Lean source and intended types

Module: P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction

Four public statements are frozen in endpoints.json and repeated as full
literal intended types in audit/ImportedAudit.lean.txt:

- no_cycle_fragment
- no_entry_fragment
- no_saved_cycle_lift
- no_saved_entry_lift

The six private finite lemmas quantify over Fin19 or Fin10 and use ordinary
decide after explicitly unfolding Edge. They check membership in the
original accepted executable prefixPredecessors relation, independently
of the saved JavaScript transition table. The two whole-path theorems
extract their obstructed three-edge fragments at indices8..11 and4..7.
Their full audits expand both saved path lists, every edge predicate,
the coefficient bound, and the exact path length22.

No sorry, admit, new axiom, native_decide, or replacement inverse routine
is introduced. Actual Lean compilation, official replay, and imported
type/axiom audit have not yet run; this source is not an established theorem.

## Inputs and computation boundaries

Original cycle and entry path:
eea53ce488b9568f7c1c1db82cde9e3e37325d8a,
research/checkpoints/serotine91-1715-five-column-ancestry-20261224/computations/selected_five_cycle.json.

Restricted full five-row input:
425305190c0d9e2ee46879b30f636a63b88fbbd8,
research/checkpoints/serotine91-1715-focused-six-ancestry-20261224/fixed_five_edges.json.
The copied8620-byte input has SHA256
37b61ab6308eaed694d4f2f4cca3941b391991365723ceb234c87e5fef304901.

Exactly29 distinct fixed five-edge pairs and39 original full port rows
were used. One extension pass produced741 six-column port witnesses.
Every original five-column low/high recurrence and emission was checked.
Each extension retained the whole source word, terminal carry, all seven
low ports, all seven high ports, and its original row index.

For source extension x and new high port z, the existing inner port must
equal floor((x+z)/10), and the new low port is floor((x+low5)/10).
The sixth output is:
- nongrowth: (x+low5)%10 + (x+z)%10;
- growth: (x+low5)%10 + (source4+back5)%10.

No equality between carries from different temporal rows is imposed.
No new five-column predecessor query, six-column graph expansion,
ordinary-number search, or recomputation of the saved2051-node cache occurred.
The21-edge composed relation is empty for every one of the19 initial states,
so a lift with a period that is a multiple of21 is also impossible along
this exact fixed itinerary.

## Reproduction and recovery

The complete producer, copied input, all741 extended port rows, composed
19-state relation, requested frontiers, and minimal obstructed segments
are preserved. Reproduce only this fixed-path calculation with:

node computations/fixed_six_lift.mjs computations/fixed_five_edges.json output-directory

This command needs no network, Lean process, or predecessor oracle.
The producer function was evaluated once in the session. The later interval
analysis reused those741 transitions; it did not regenerate any edge rows.

Outstanding verification: native strict compilation of the frozen four
statements, official same-object replay, and the frozen imported full-type
audit. Other six-column paths remain outside this result.
