# Row129 lookup normal form — source-only proposal

## Actual failure and limits of the diagnosis

The second row129 attempt, run 51710120308, compiled the unchanged Phase129,
Phase130 and Periods modules, then the Pilot129 process exited 134 with
“Stack overflow detected. Aborting.” The observed pilot wall time was
347.578745015 seconds and peak RSS was 3,766,702,080 bytes. The enclosing
official verifier exited 1 after 384.158509863 seconds. Its termination_reason
is null and timed_out is false. This was not the first pilot's 8 GiB RSS stop.

The exact failed source is 6269ccac30e7fddcb5059033cb83ab74fa4c850028ddea253fa5874db24b0b1c.
It gives 47 independent Array.all range goals, with at most 32 source entries
per goal. Each still uses the original full pilotCertificate. The retained
diagnostic has no private-theorem source position, so it does not establish
which range completed or which operation exhausted the native stack.

The source-level reduction concern is independently visible. In stock Lean
4.19, array notation expands to List.toArray; the logical Array representation
wraps a List. Array.size reduces to List.length, and Array.getInternal reduces
to List.get. The original findLabel repeatedly calls optional element access.
The original source row contains 1,473 entries, the target row contains 12,086,
and the period table contains 1,405. Bounding the outer Array.all range does
not shorten any of those lookup arrays. This is a specific remaining long
reduction path, not a proven stack trace.

## Proposed decomposition

The original pilotRows, pilotCertificate, pilotEntryCheck and row129_checked
declarations are byte-identical to the failed source. The original source
arrays, binary-search fuel 32, missing-key behavior, period default 1, physical
successor, root/row predicates, and all 19 × 2 witness cases are unchanged.

ReadNormalForm introduces a size-indexed read tree. Its leaves are ordinary
literal arrays of at most 32 entries, retaining the already-used source
partition width. Branch lengths are natural-number indices in the type.
An access selects a branch using that fixed length, then reads a small leaf.
It does not flatten the tree or recompute the length of a complete original
array while evaluating each read.

Three generic theorems establish:
1. tree reads equal reads of its flattened list;
2. a proved equality of that list with an original array gives exact original
   element reads, including out-of-bounds behavior;
3. original findLabel and findPeriod equal their read-parameterized normal
   forms for every key, fuel and interval.

The read-parameterized functions retain the original branch order, exact key
equality and failure branches. Their correctness is not inferred from sorting,
unique keys, the native SCC result or a source hash.

ReadData copies only the original literal pairs into balanced syntax. There
are 14,964 copied pairs, preserved in original order. This is a source-layout
operation; the renderer does not calculate a physical transition, evaluate a
checker or search the graph.

ReadBindings contains three actual Lean equality obligations back to the
original arrays, their exact sizes, and the resulting universal lookup
equations. A wrong literal, wrong ordering or wrong read implementation cannot
be justified merely by the metadata manifest; these equations must pass the
kernel.

The proposed Pilot129 first rewrites the original certificate's source-label,
target-label and period projections with those proved equalities. Its 47
numerical leaves then check the original nodeAtB on the original source
entries. The source predicate itself is unchanged. It still includes every
original physical witness and its validity, target membership, rank and color
conditions. Stock List.all_append and Bool.and_eq_true_iff join the leaves.
The original sparse-coverage theorem then gives the unchanged full rowB result.

No replacement Certificate value or alternate physical checker is introduced.
The new functions are only proved read normal forms for the original arrays.

## Honest remaining risks and next verification boundary

All four proposed Lean modules remain UNCOMPILED. No numerical leaf, generic
theorem, representation binding or axiom audit in this packet has run.

The most significant isolated risk is the three representation equalities in
ReadBindings. Their current proof is rfl. Each is checked once, outside all
physical witness reductions; nevertheless, equality checking against a large
original literal may itself require further structural proof decomposition.
This packet does not claim that those equalities or the numerical stage fit
the existing resource limits.

A future reviewed gate should first compile the generic read module, data
syntax and exact binding module. Only after those actual results should it
attempt the numerical Pilot129. That boundary identifies a binding failure
without replaying the numerical row. It does not authorize a gate, retry,
larger limit, source optimization or accepted-object substitution.

The pilot's options remain autoImplicit=false, Elab.async=false,
maxRecDepth=20000 and maxHeartbeats=20000000. No runtime/resource controller
has been changed. No original data module is claimed accepted just because
the failed job built it. All future import/object provenance remains subject
to the unchanged official verification policy.

## Packet contents and provenance

- ReadNormalForm.lean.txt: complete generic proof source.
- generated/ReadData.lean.txt: literal-preserving balanced syntax.
- generated/ReadBindings.lean.txt: exact original-array and lookup equalities.
- generated/Pilot129.lean.txt: same original endpoint, factored proof.
- render_source.py: deterministic source renderer; no proof/checker execution.
- generated/GENERATED_SOURCE_MANIFEST.json: source pins and literal inventory.
- STATIC_SOURCE_IDENTITY.json: exact original declaration and literal checks.
- STOCK_REDUCTION_SOURCE.json: exact official Lean 4.19 excerpts and full
  source/blob hashes used in the diagnosis.
- retained_api/: unchanged checker/lookup/sparse-coverage source bodies.
- failure_51710120308/: original failed source, exact verifier output and exit.

Original source packet:
ab9acfbe0d873a4b993fbe2bf6d37cdfa9057be9,
research/checkpoints/f86-original-pilot-sparse-block-repair-20261225/Pilot129.lean.txt.

The original artifact acquisition, full evidence preservation and Library
receipt remain owned by uniform_gluing. This packet uses that already acquired
copy. It makes no second artifact acquisition and no acceptance claim.
