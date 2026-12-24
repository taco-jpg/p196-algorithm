# Manager88 K1 window-retention independent source review

## Status and scope

Date: 2026-12-24. Reviewer: `/root/local_verification_setup`.

Status: **SOURCE REVIEW ONLY — UNCOMPILED**. No Lean compiler, kernel replay,
native proof process, or remote write was run for this review. `#print axioms`
commands appearing in source are unevaluated commands, not axiom-audit results.
Researcher75 owns the subsequent sole verification, after the existing composition.

The review compares the actual three supplied draft files to the original
`Search::feasible` control flow, including carry seams, both length parities,
both growth branches, boundary resets, rejection guards and finite-H iteration.
The primitive norm/pairSum proofs remain under their existing owners; only their
consumer-facing signatures were inspected here.

## Exact reviewed sources

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| Scans.lean.txt | 5658 | 49968977cb9a0cf1d771ceb1940e81ab640c1520b39a419945e2996456b4388d |
| Step.lean.txt | 9282 | ac81970abf7f6b3601272e7dff67a8a19d5068923879164983d59b9d7284c887 |
| Horizon.lean.txt | 7255 | 2d1e6939a0db6dd975f671e35b12c90dfac78fa22916b377768d5efd0f777ce8 |

Original restored Horizon before the reviewed comment correction had SHA-256
`28e8845c7b3eed86264fbe4ccd15729e2b6cd9006f9c1f0cb1748c6b48bc6451`.
Replacing only the revised opening documentation block with the original block
reproduces that exact earlier hash. The definition and proof bytes are unchanged.

C++ source correspondence target:
`calculation/decimal_frontier/lattice_formats/agent4_mask_soundness/kinkdfs_mask.cpp`.
Git blob: `e84723cbd3d0d0c4321701227a2d623895af86e6`.
SHA-256: `289455f35f689c4f4eb331f987ae4fba51816c973ca5cd63e67ca2d95122ef76`.
The original source inspection used repository commit
`5e2c65788a842d3848ce9f3319e04894f2a3d1cb`.
The path `lattice_formats/code/kinkdfs_mask.cpp` at that commit is an include
redirect to the canonical translation unit, not a distinct implementation.

## Verdict

No mathematical branch/index/seam mismatch, circular desired-inclusion premise,
or finite-H off-by-one was found in this source review. The theorem scope is a
conditional retention statement for the explicitly defined scalar window model.
This receipt does not establish that the drafts elaborate or compile, does not
accept their dependencies, and does not certify execution of the C++ program.

The first Horizon header overstated arbitrary `Program` fields as exact table
lookups. The parent corrected that documentation. The revised header explicitly
leaves concrete periodic-table instantiation, the constructor-length expression,
and ordinary-word carry extraction open. This correction is included in the
reviewed Horizon hash above.

## Operation-by-operation correspondence

### Scans

- `upMaskCarry`, `upMaskDigit`, `upCarry`, `upDigit` model the ascending scan
  beginning at the supplied incoming carry (C++ lines 76-77).
- `downCount K false = K`: even length processes the last coefficient again
  on the mirrored descending side, with incoming carry `upCarry ... K`.
- `downCount K true = K-1`: odd length reuses the ascending center digit at
  index `K-1`, then descends from index `K-2` with the same terminal carry.
- `reversedPrefix` and its bounded consumed indices match the descending loop;
  the proof transfers the actual `ca[K]` membership. It does not assume an
  independent descending carry.
- `evenMask` contains the even coefficient positions from zero through
  `2*b-2`; `evenMask_retains` uses explicit legality and parity hypotheses.

The induction and scan definitions were inspected statically. Their tactic
scripts and imported theorem elaboration remain subject to the pending gate.

### Step

Here `Frame.width` means the full window size K, not the free width w.
`FrameLegal` fixes `11 <= K < 128`, `2 <= b <= 32`, binary growth and incoming
carry, and legal required frozen coefficients. These match the relevant C++
entrypoint ranges when K = w + 10.

For j >= 2 the reviewed selectors encode:

| Input length parity | Growth | Half-length shift | Output coefficient |
| --- | ---: | ---: | --- |
| even | 0 | 0 | U[j] + D[j] |
| odd | 0 | 0 | U[j] + D[j], with final center 2*U[K-1] |
| even | 1 | 1 | U[j+1] + D[j], with final center 2*D[K-1] |
| odd | 1 | 0 | U[j] + D[j-1] |

`halfShift` is the literal half-length difference. The source includes the
zero-growth and both growth-parity identities. The selection proof bounds each
consumed index, including the growth/even `i=K` branch that must reuse D[K-1].

`rawNextMask` unconditionally inserts the required singletons for j=0 and j=1.
`latticePass` checks only 2 <= j < 10. For those checked frozen coordinates,
`rawNextMask` then inserts the required singleton. Coordinates j>=10 use the
computed possible mask. `nextMask` applies the output-center parity
intersection. `oneStep` contains both original classes of rejection: a missing
frozen coefficient and an empty odd-center mask.

The reset argument uses the SAME concrete next row: `ConcreteStep.frozen`
requires `Y[j] = required[j]` for EVERY j<10. In particular, the unchecked first
two cells are not asserted to retain arbitrary future trajectories.

### Horizon

`anchor = halfLength(lengthAt t) - window` is an Int expression, preserving
signed spatial coordinates. `frame.required` uses the NEXT time's anchor and
cells, while its incoming carry uses the CURRENT anchor. `lengthAt` advances
by the supplied growth schedule.

Initialization sets exactly the first ten coefficients to lattice singletons,
then the assigned free prefix to supplied digit singletons, and all remaining
free coefficients to the full legal mask. The initial odd-center intersection
and rejection match the C++ initialization.

`run_retains` assumes the actual same sequence X at times t+k and t+k+1 for
all k<H; its endpoint is X[t+H]. The successor induction shifts both frame and
concrete-window indices together. The final theorem starts at time zero,
assumes H>=1, and retains X[H] after exactly H updates. No temporal period or
bound on a prospective period is assumed or inferred.

## Hypothesis and vacuity review

`ConcreteStep` contains scalar source/target coefficient bounds, source/target
center parity, literal numerical transition equations for j>=2, and next-row
frozen-lattice equations for j<10. `PrefixFits` contains prefix length, concrete
coefficient legality, initial frozen equations, assigned-digit equality and
initial center parity. Neither predicate mentions mask membership, mask
acceptance, `oneStep` success or `feasible=true`.

`Represents` occurs as the actual initial induction invariant in scan/step
lemmas. The final theorem derives initialization membership from `PrefixFits`;
it does not assume the desired final membership.

No syntactic circularity or contradictory global premise was identified.
Existence of admissible trajectories for any particular Program is not claimed.
Some Programs may have no admissible trajectory, which is consistent with the
intended exclusion theorem. `targetBound` and `targetEven` remain explicit
legal-state hypotheses; their derivation from a real digit trajectory belongs
to the extraction obligation. They must not disappear when the theorem is cited.

The final theorem's `hfirst` is redundant with `H>=1` plus `hlegal`; that is a
presentation issue, not a scope defect. The source-even condition is harmless
extra trajectory information even where the one-step retention proof does not
use it.

## Import interface inspection

The current local source signatures of `norm_sound` and `normDigits_sound`
accept exactly the base lower bound, coefficient bound, binary scalar carry,
coefficient-mask membership and carry-mask membership supplied by Scans.
`PairSum.pairSum_sound` accepts the two selected mask memberships and returns
membership at their scalar sum. Its lowercase `has` predicate and the
consumer's `Has` predicate both reduce to `Nat.testBit ... = true`.

This is an interface compatibility inspection only. Compilation and exact
accepted dependency identities must be recorded by the verification owner.

## Explicit unfinished bindings

1. **Concrete input/table adapter.** Instantiate Program from exact loaded
   p, m, nB, W, cu and gam, including normalized signed modulo, time modulo,
   t0=0, offset interval, and the constructor initial-length formula. The
   current abstract fields do not establish any of those equations.
2. **Whole-program machine correspondence.** Relate Nat masks to UInt64 and
   prove the mask-support and carry-mask bounds throughout every scan/update.
   Represents alone is insufficient for this bridge. Also discharge C++ signed
   arithmetic, indexing, shifts, parsing and allocation assumptions.
3. **DFS and output verdict.** These three files do not define DFS, prove
   disjoint/exhaustive prefix enumeration, prove coverage of all requested
   offsets/prefixes, or interpret numeric survivor counters. Exhaustive
   completion and absence of uint64 counter wrap are still needed for a
   zero-survivor certificate.
4. **Ordinary-word extraction.** A full digit/pair-word trajectory must supply
   the modeled scalar scan, mirrored center seam, actual incoming carry,
   actual growth, length/window relation, persistent frozen-cell equality,
   initial prefix and center legality. These are not consequences of loading
   a lattice table.
5. **Original decimal P196 connection.** No membership or eventual-entry result
   for the orbit of 196, no all-width conclusion and no P196 resolution follows
   from the current conditional window theorem.

No norm or pairSum proof was duplicated. No newly compiled mathematical result
is claimed by this receipt.
