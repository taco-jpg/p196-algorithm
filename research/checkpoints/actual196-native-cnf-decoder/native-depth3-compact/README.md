# Depth-three head12 selector and joint compact original repair

Parent d312084a17d63c33a09652cbbee811f21e2438dd. Scope: sparse repair
candidate refinements by the exact singleton complement of head 12 after
two and three original physical Link steps. The two depths reuse the same
preimage pipeline; no simultaneous all-head products or set-cover search.

Raw reachable subset preimages 28 -> 55 -> 101. Exact quotient targets
4 -> 11 -> 55 states. Three-layer semantics uses the preceding generic
head-set theorem; all finite table checks are kernel reductions of the
original native row tables. The third-depth selector accepts the seed
and rejects the prior all-depth-two semantic alias [7,9],some18.

Joint reachable projection product of base54, depth3 (55 states) and
depth2 (11 states) has 223 states rather than 54*55*11. Final labels
initially use the exact base54 language, while transitions record all
three component states. All reachable projection equations are checked,
including malformed letters. No Safe/Closed theorem is taken on trust.

**New obstruction.** The shortest scalar seed-blocked chain reaches
actual [15],some16 and actual [6,13],none before the first false
alias. The compact state of [6,13],none equals that of
[2,17,14,4,7,12],none, with the latter exact original physical
Link output [5,15,9,9,15,5],none. This output is forbidden by base54.
The original checkCounter path is
(.row 12 3,.row 34 22,.row 23 22,.row 1 6,.row 12 6,.row 34 22).
No relabeling of this transition skeleton can pass original repair;
also no DFA whose state is determined by the three selected projected
component states can pass, for every N. This is not a 223-state lower
bound or arbitrary all-N obstruction. No positive proof of 196.

Separate finite scalar diagnostics: base+depth3 alone 166 states,
shortest blocked chain length 2 via [12,15]/[15]. Reusing its depth2
selector gives 223 states and length 3. Alternative separate depth2
head13 observer with depth3 head12 reached 199 states but needs another
pipeline; also fails via the same length-3 alias. These counts and
shortest-chain assertions are diagnostic, independent of the exact
negative theorem. 223 product graph: 3257 reachable rows, 9412 terminal
links, 2440 blocked terminal cells. No inference from finite search
exhaustion. Depth1 singleton 13 with selected masks reaches 226 state
diagnostic but new alias [6,15] vs [6,13], not a checked candidate.

## Exact selector minimality

Depth3Minimal.lean proves all 55 exact selector states are reachable,
and 17 explicitly selected empty/one-letter terminal probes distinguish
all state pairs. A Fin injection into any equivalent DFA proves
min3_state_minimal: every DFA recognizing THIS exact depth-three head12
selector language on all words has at least 55 states. This is not a
lower bound on the original 196 certificate or a claim that this mask
is optimal among other masks.

## Verification

All 13 modules listed in verification-summary.log have strict fresh
Lean 4.19.0 compilation (-j1 -DwarningAsError=true), same-object
official lean4checker replay, and independent fresh imported
#check/#print axioms audit. 142 unique audited endpoints; 39
successful command exits for the final exact objects. Only allowed
axioms propext, Classical.choice and Quot.sound, no forbidden proof
shortcuts. Exact source and object SHA256 are in the summary log.

Preserved preliminary monolithic Layer3 timeout (source .monolithic.txt,
not checked), shared lock wait timeout, and subsequent local strict
warnings/elaboration/index proof failures in raw logs. All final checked
sources differ only by the documented partition/proof corrections;
final hashes checked independently against artifacts. No timeout is
treated as an exclusion. Run gen-depth3.py then split-layer3.py to
reproduce main tables. The selected 17 probe certificate is explicit in
Depth3Minimal.lean. Verify all final modules in listed dependency order
using the same commands/scripts, parent packet providers on LEAN_PATH
plus all-head signature and this directory first, original pinned Lean
4.19.0. Use the original official lean4checker, strict warnings, serial
lock per command. Raw logs and independently imported audit sources
included. No refs or main changed.
