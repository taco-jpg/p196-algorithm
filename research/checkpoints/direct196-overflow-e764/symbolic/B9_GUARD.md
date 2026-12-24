# B depth9: exact same-source FwdW3 guard

Status: source preparation for a bounded computational refinement. No new
numerical intersection has been run. Generic Lean source is separate from
concrete numerical-table certification.

## Input and language contract

The only automaton input is the COMPLETE saved B depth9 exact NFA quotient:
10985 states, 36446 labelled edges, at most two successors for each state
and coefficient, and three total outgoing labelled edges at the initial
state. The incomplete 4096-state subset cursors are preserved in the
original artifact and are not mistaken for complete DFAs.

The immutable input is
research/checkpoints/direct196-overflow-e764/symbolic/length_filtered_original_artifact.zip,
Git blob b4bb649afb33fd2337be46e06757e414aa044766, SHA256
45c3df9e778c931e6b509697e93add9945ae39f3caf3775b873f123657b2b954.
Its inner ZIP SHA256 is
7fad609d2f57afc68ebe870811444100d2420e4965c9c7b1448ab26c5c22036d.
The selected member B/depth_9_nfa_quotient.json.gz has gzip SHA256
019a831d3116443bd90d73897d25e217322439a4e962388376d856e785670331
and uncompressed JSON SHA256
92631566524b051a83fa013ea97fbc5ad95670bdf7a73a932fda5b6237fe853d.

The original B depth 2 seed is exactly the all-gap language

    secondFamily p :=
      exists m w, w in ZeroGapBSecond.language m s11 and p = 2 :: 17 :: w.

run_b.py, blob 8b3c3745662ab38b5eb1fca121e6ed71eedeaf1e, reads the
original Lean grammar b4087714ae73dab16dc2ccabca151780de2453e0.
It consumes fixed coefficients 2,17, then any finite number m of body
edges, then the two-symbol suffix of the current body state:

| State | Body transitions (coefficient, next state) | Suffix |
| --- | --- | --- |
| s00 | (4,s01) | [7,12] |
| s01 | (9,s01), (14,s11) | [17,12] |
| s11 | (14,s10) | [17,2] |
| s10 | (4,s00), (9,s10) | [7,2] |

The only accepting state is after the complete suffix. There is no sampled
gap, epsilon step, extra terminal carry equality, or full-word center
condition. Current ZeroGapBSecond fddec40fd8e327f6e93f631ee272fd0c79e8bbe4
has the same grammar. Seven further exact LongCompatible prefix inverses
give depth 9. Minimum length 8 was already applied and commutes with the
inverse relation because LongCompatible preserves length.

## Guard and actual-time scope

FwdW3_guard.json contains exactly the 4194 existing CodeTree keys from the
six pinned primary Lean sources listed in that JSON. Encoding starts at 1
and updates by 19*code+coefficient. The worker reparses the pinned tree,
checks strict key ordering and exact equality with the JSON keys, and
does not recompute the forward closure.

The refined language is the source intersection

    8 <= length p
    and Forward.Mem FwdW3.fset (take3 p)
    and iterate secondFamily 7 p.

The FwdW3 guard is applied to this source word itself. It is not moved
through inverse layers. The existing ForwardPrefix.late_prefix_mem applies
only to the SAME actual canonical ordinary source at time at least100.

Root's separate ZeroGapBDepthNine draft 8a9c15b6b0442120fb13c75ffb5609434b431912
binds a nonfull actual B target at ordinary time t>=109, gap m>=4 and width
L>=2*m+8 to a fitting prefix at t-9. Three actual predecessors retain width L;
the existing numeric_width_bounds then gives 2*L<=2*K+s for the earlier
width K, and the stated width gap pays for the fitting prefix. Its seven-step
segment ends at the actual second-family word at t-2. This draft received
a source semantic/API review in 45f1a9456e0bf36398461b59b563fd024f421bc5;
compiler acceptance is a separate gate. Draft c47c12535454b577fd129abb50b330925802516f
changes only the Std take/map lemma name in that reviewed source. Full B and earlier times are
outside that conditional bridge.

RegularPrefixGuard supplies the generic source-intersection and finite
unrolling contracts, including every representative's edge lifting.
Its four public endpoints are guard_language_iff, filtered_accepts_iff,
unrolling_accepts_iff and late_canonical_guard. Blob 7a1f0339fd7dd0f654ca503a9aa8f86a3a7d1671
repairs one private proof from Gate10 without changing those statements.
No concrete NFA instance is certified merely by these generic theorems.

## Bounded operation

guard_b_depth9.py never calls preimage generation; it replaces that
entry point with an exception. It reads only the complete saved depth9
NFA, adds the ordered first-three guard, trims, determinizes and minimizes.
It does not repeat earlier inverse layers or create a later inverse.

Before the guard has accepted, the unrolling retains the exact observed
prefix and original state. After the third coefficient it uses a native
copy of the original state. The initial outdegree 3 and maximum
per-coefficient outdegree 2 imply at most 1+3+114=118 pending states.
Thus the constructed product has at most 11103 states and 40895 labelled
edges, within the unchanged 20000/200000 limits.

The original 4096-subset cap, 30-second layer cap and 120-second total cap
remain. Previously spent B time is charged: total 1.8752351979999986 seconds
and layer time equal to that total minus filtering time 0.3612956399999945.
An exact bisimulation quotient may repair determinization of the same
complete guarded NFA; the clock is not reset and no new preimage is formed.
The original partial is saved first. Hard limits remain one CPU,
4 GiB address space and 120 CPU seconds.

A complete checked product, exact projection, original inputs, trim,
subsets, quotient/minimization witnesses and partial cursors are retained.
If the unrolling check times out after construction, its full table is
retained with a separate verification cursor. A resource limit is UNKNOWN,
not emptiness. A RUNNING receipt after a hard kill is incomplete evidence.

The preparatory worker 5b4238c4 received source-only review 018a77bca1c789d214c2237ee7ea49078d740e60.
Final worker 5889ee82 adds only the full-table timeout checkpoint described
above. No transition, filter, cap or accepted-language definition changed.

## Execution and evidence

The owner may publish the supplied workflow with the marker [guard-b9]
or dispatch it manually. No workflow was dispatched by this preparation.

    python research/checkpoints/direct196-overflow-e764/symbolic/guard_b_depth9.py \
      --archive research/checkpoints/direct196-overflow-e764/symbolic/length_filtered_original_artifact.zip \
      --out /tmp/b9_guard_run

The workflow first parses Python syntax without running automaton code,
then performs only the intersection. seal_b_guard.py archives exact
executed sources, guard pins, selected original inputs, result or partial
cursor, worker stdout and a SHA256/Git-object manifest. The outer GitHub
artifact and complete workflow log may subsequently be preserved by the
existing evidence process.

EMPTY_GUARDED_LANGUAGE_COMPUTED and NONEMPTY_GUARDED_DEPTH9_COMPUTED are
computational statuses pending concrete finite certification.
UNKNOWN_RESOURCE_CAP and FAILED_UNACCEPTED_COMPUTATION remain distinct.
None alone proves an ordinary ancestry bound, palindrome exclusion,
or a resolution of P196.
