# Binary fiber obstructions for the actual decimal 196 checker

**Decimal 196 remains undecided.** Two fixed base tables now have
checked obstructions to every refinement with at most two states in
each fiber. One of them has a direct Lean theorem distinguishing
three folded prefixes. The other has an arithmetic and LRAT
certificate. These exclusions concern projection to the specified
base tables.

## Three prefixes above one state

The three prefixes in the first obstruction are
`crlbrpjpfofflrleceghjdbbfo`, `l`, and `jd`. All three reach state
12 in the canonical base `k45p72/000`.

At iterate 112 the first prefix has no center. With that center,
`lA` and `jdA` produce the palindromes 121 and 9339. The checker
must therefore separate the actual prefix from each of those two
prefixes. At iterate 5 the actual word is `jdG`. Substituting `lG`
would force its successor `cdA`, whose next integer is the
palindrome 2332. Thus `jd` and `l` must also reach different
states. The three inequalities follow from the real seed and
the full safety and successor checks.

[TagTriangle.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/TerminalSaturation/TagTriangle.lean)
checks the arithmetic chain extensions, the three paths, and the
impossibility of representing the three reached states by a binary
tag over a shared projected state. The base-state evaluation is
replayed independently in this packet.

## Learned state colors and independent edge maps

The new search assigns a Boolean color to every base state. A
transition advances the base state and applies a tag map selected by
the source color and input letter. Color and tag names can be
globally relabeled to make the starting color and tag zero.
The unrestricted binary experiments allow unused colors and
identical map vectors. The restricted experiments require both
colors and distinct map vectors. In all cases the SAT input uses
full path cuts starting at exact iterates of 196.

| Trial | Base | Tag construction | Outcome |
| --- | --- | --- | --- |
| map-50 | k50p48/000 | Three tags, one arbitrary map per letter | 11 refuted, then solver timeout |
| color-perm | k45p72/000 | Three tags, permutations by source color and letter | Solver timeout |
| color-map | k45p72/000 | Two tags, distinct map vectors for two colors | UNSAT |
| color-all | k45p72/000 | Two tags, arbitrary maps by source color and letter | UNSAT |
| color-50 | k50p48/000 | Two tags, arbitrary maps by source color and letter | UNSAT |

The dependency walks of `color-all` and `color-50` isolate 3 and
70 arithmetic paths respectively. Re-encoding those paths with an
independent binary tag map on every base edge still gives UNSAT.
The archived LRAT proofs and independent RUP checker verify the
exact formulas. Pinned Lean 4.19.0 checked the two independent-edge
proofs, including the 34-action proof for the three-path triangle.

A refinement projecting to a base table with at most two states
in each fiber can always label its states within each fiber by
bits, with the starting tag set to zero. Its transition on each
edge extends to a total binary map on the unused tags. Therefore
the independent-edge exclusions rule out every refinement of
either named base with at most two states per fiber.

## Search evidence and fiber capacity

Each of the 11 saved new tables completed the full carry-product
check within 1,500,000 product vertices. Its arithmetic replay
verifies the recorded path from an actual 196 iterate through
equal-state, equal-center substitutions to a forbidden palindrome
predecessor. The tag-merging and three-tag permutation branches
remain undecided beyond these finite exclusions.

The [clique replay](fiber_cliques.py) reuses certified single-pair
inequalities from the archived paths. It checks witnessed cliques
in each fiber of each of the [24 base tables](cliques.json). The
bounds sum the clique sizes over disjoint fibers, with one state
for each remaining reachable base state. In particular the 45-state
base `k45p72/000` needs at least 63 states in any passing refinement
that projects onto it, including at least three in state 12's
fiber. This is a bound on refinements of the specified base, with
no state-count claim about other transition tables.

## Replay and continuation

Python 3.11 or newer with NumPy runs the arithmetic, CNF, LRAT and
clique replay. Pinned Lean 4.19.0 is used for the optional Lean
pass. The native replay requires a C++20 compiler. The SAT trials
use CaDiCaL 2.1.3 and the exact per-trial time limits and initial
seeds in [trials.json](trials.json). Round i uses the initial seed
plus i. Generate each LRAT proof with
`cadical -q --plain --lrat --no-binary FORMULA.cnf PROOF.lrat`.

```bash
bash run.sh
bash run.sh lean
bash run.sh native
CADICAL=cadical bash run.sh sat
CADICAL=cadical bash run.sh resume
```

The resume branch allows three tags and arbitrary maps in the
two-color construction over `k50p48/000`, up to 48 models from
seed 16500, with all saved refutations. An independent next
experiment allocates variable tag counts by the witnessed
fiber cliques, then raises the count only where a new obstruction
requires it. Any positive candidate still needs
`Agent104.DFASafety.checkBooleanCertificate196` to evaluate to true
and its original decimal-196 soundness application to pass Lean
and the repository verifier.
