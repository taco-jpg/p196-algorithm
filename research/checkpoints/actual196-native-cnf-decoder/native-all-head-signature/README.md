# Complete one/two-step head-mask semantics (native #629)

Parent: 8bc873a4cfe52432b68903ec27534c1de14b679e. Scope: exact observation
family of output **first folded coefficient** (including no coefficient)
of one and two original Link steps, independently of every selected mask.
No changes to the original DFA, Link, Closed, Safe, or seed.

## Result

The two formerly obstructing aliases **can** be distinguished:
* [7,5],some18 versus [7],some18: two-step head 5 versus 6;
  singleton-complement mask excluding head 5 separates them.
* [10,3,15],some16 versus [15],some16: two-step head 2 versus 13;
  singleton-complement mask excluding head 2 separates them.

But a NEW alias defeats the entire simultaneous semantic family,
regardless of number of masks, state budgets or terminal relabeling:
[7,9],some18 versus original seed [7],some18. The base54 states coincide;
their depth-one raw row lists are identical. Their depth-two raw lists
may differ immediately, but after ANY next coefficient (including an
invalid coefficient) they are identical. For EVERY terminal center,
including invalid ones, the exact depth-two terminal output-head lists
already coincide. Thus for every suffix and center, all one- and
two-step output-head predicate languages agree, not just selected masks.

The physical Link [7,9],some18 -> [15,9],some16 is checked exactly, and
the latter is forbidden by the maximal one-image-safe learner54.
Therefore the original checkSparseRepair M is false for every N and
M whose prefix state is determined by the base54 state plus these
semantic residuals. This applies to every product of canonical
right-language quotient observers for any choice of one/two-step head
masks, including the product of ALL masks, and arbitrary subsequent
terminal labels. It does NOT apply to a decorated/nonminimal
implementation which preserves additional state information. It is NOT
an arbitrary DFA lower bound or a proof of Lychrel196.

At depth three, the specific new alias disappears: exact output heads
are 13 (seed) and 12 ([7,9],some18). A singleton mask excluding 12
separates them. This is not a passing repair candidate.

## Proof architecture

* HeadObservation.lean: generic list-valued output observer over the
  original native stepRows/finishRows; exact Walk soundness/completeness
  and composition by List induction, including original terminal extra.
  No simulated output or finite-time approximation.
* HeadAlias.lean: arbitrary predicate masks factor exactly through
  membership of the head set. Singleton-complement probes are complete.
  Exact all-suffix residual alias and original sparse repair impossibility
  theorem no_semantic_head2_repair. Explicit old-alias distinctions.
* FiniteHeadSignature.lean: every Link output head has a Fin20 code,
  proved from original admissibility. Universal family of 20 finite
  three-state singleton head probes and one/two exact maskFilter lifts.
  RawHeadSignature is a finite product (encoded as Fin20 -> Fin(count 3)
  x Fin(count(count 3))). Equality implies agreement of all masks;
  canonical_head_signature identifies the precise semantic quotient
  with agreement of all 40 lifted singleton-complement right languages.
  The raw carrier may be larger than the quotient and NOT all raw
  representations are ruled out by the alias. No giant table built.
* HeadDepth3.lean: exact three-link extension of the observer and
  genuine next-depth separating mask, no positive repair claim.

## Verification

Lean 4.19.0 strict fresh builds of all four exact sources, official
lean4checker replay of each same SHA256 object, then fresh standalone
import + #check + #print axioms audit. All 12 command exits zero,
48 audited endpoints (11+18+12+7). Allowed axioms only propext,
Classical.choice and Quot.sound; no sorry, admit or native_decide in
the checked sources. Exact log and audit sources provided.

Use the original provider objects and parent packet objects, with
LEAN_PATH in order: this directory, native-small-selector parent
directory, native-output-obligation-split directory,
native-maximal-repair directory, native-image-product directory,
native decoder root, original pinned Lean provider objects.
Set LEAN, CHECKER, LOCK, LEAN_SYSROOT, LEAN_PATH, LEAN_NUM_THREADS=1 and
run python verify-all-head.py. Script takes/relinquishes shared serial
lock per strict compilation/replay/import. No provider rebuilds.

## Separate finite diagnostic

diagnostic-head-family.py reuses prior scalar table routines; generated
multivalued head-set signatures (bitset outputs), Moore minimized 245
raw -> 29 states at depth 1, 479 raw -> 101 states at depth 2 (using the
first minimized signature). Joint reachable product with base54 has
746 states (base+1=474); scalar terminal-obligation graph 9358 reached
product rows, 31478 terminal links, 8193 blocked cells, seed direct
blocked edge from precisely [7,9],some18 -> [15,9],some16. These counts
are computational diagnostics only; the general Lean theorem above
does not rely on numerical minimization or finite search exhaustion.
No original checker-passing candidate and no arbitrary all-N result.
