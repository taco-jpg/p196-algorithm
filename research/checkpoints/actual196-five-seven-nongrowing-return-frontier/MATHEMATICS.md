# Complete SAME zH return inside the original branch

## Statement and present verification status

`FiveSevenNongrowingReturnFrontier.actual196_two_fourteen_fourteen_five_seven_nongrowing_return_frontier` preserves the whole original actual `[2,14,14,fourth≤1]` theorem from `FiveSevenNongrowingSelection`. Its full raw type grows from 24105 to 35416 bytes by one 11311-byte insertion. `TYPE_EXTENSION.json` contains both full types, the exact forward/inverse frame, the whole supplier conclusion and the capture-free substitution.

The source and its complete imported audit are source-only. Author checks are 67/0. Neither those checks nor the existence of a full proof term is a Lean compilation claim. Both direct suppliers remain native-pending. P196 remains undecided.

## The retained actual witness

The existing v1 nongrowing branch, after guards `bE=0` and `uH=1`, already contains a canonical `nH` at clock `k-13`. Its nongrowing alternative has `NH=L-2`, where the full parent already supplies `8≤L`. The existing selection supplies the SAME `zH` at clock `k-14`, width `NH`, prefix `[1,6,15,6+jMH]`, and `jMH≤1`.

Its admissibility, overflow-zero equation, next-width equation, complete join to `nH`, low vector `[0,0,0,1,0]`, and high vector `[0,0,1,0,1]` are all returned unchanged. Since `NH=L-2` and `8≤L`, the supplier's `5≤NH` hypothesis needs no added assumption.

The proof calls the full existing parent once, destructures only the branch to be extended, then calls `OneSixFifteenReturnFrontier.actual196_one_six_fifteen_return_frontier` on that same `zH`. The entire result is placed inside its existential. There is no new local inverse proof or numerical census.

## Complete corrected history

The added result first supplies a growing row `p1R` at `(k-14)-1`, width `NH-1`, with exterior `[10,5,9,16+jMH]`. Its next nongrowing row `p2R` at `(k-14)-2`, the same width, retains both alternatives:

| p2R exterior | Low carries | Reflected carries |
|---|---|---|
| [5,2,9,18] | [0,0,0,0,1] | [0,0,1,1,jMH] |
| [5,2,14,17+jMH] | [0,0,0,1,1] | [0,0,1,1,1−jMH] |

The first alternative retains the whole corrected wrapped return. Its `sWR=1` branch ends at SAME `[2,11,9,8]`; its `sWR=0` branch first retains `[2,11,4,9]`, then ends at SAME `[1,5,12,9]`. The second alternative forces `jMH=0` and retains all rows through `[2,11,6,18]`, `[1,5,13,8]`, `[10,4+9*aFR,18,9]`, `[5,2,9,4]`, and SAME `[2,11,9,1]`, including `aFR=0`.

| Surviving terminal | Exact formal clock | Exact width | Clock and width after retained arithmetic equalities |
|---|---|---|---|
| [2,11,9,8] | ((k−14)−2)−1 | NH−1 | k−17, W−5 |
| [1,5,12,9] | (((k−14)−2)−1)−1 | NH−1 | k−18, W−5 |
| [2,11,9,1] | (k−14)−7 | NH−2 | k−21, W−6 |

Every canonical row, admissibility fact, overflow/width equation, complete next-column join, strict-clock inequality, exterior and carry vector from the supplier is retained. The formal statement keeps nested clocks rather than silently changing arithmetic conventions.

## Scope of the extension

The entire v0 branch is returned unchanged as `hzero`. The older v1 growing arm is returned unchanged as `hgA`; the nH growing arm is returned unchanged as `hgN`; the shared remainder is returned unchanged as `hrest`. Therefore the result does not discard those alternatives or assert a complete cover by the three listed terminals.

The three surviving actual profiles do not yet form a demonstrated closed induction family. The old universal-cut draft remains excluded from the verified source tree. This packet adds a full actual-history composition, not a global exclusion of P196.

## Reproduction and provenance

Run `node reproduce.mjs` from this checkpoint to repeat the 67 source/API/composition checks. It loads the whole returned source, audit, API and type-extension record. `AUTHOR_INPUTS.json` retains both complete direct supplier sources, audits and API records, actual immutable Git bindings, and the checker-only syntax correction. The single checker correction removed an extra closing parenthesis; candidate source, audit and API were unchanged. The returned runner does not invoke Lean, native workflows or original evidence acquisition.
