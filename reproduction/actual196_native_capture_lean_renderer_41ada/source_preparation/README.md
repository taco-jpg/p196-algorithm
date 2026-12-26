# Native getter/append capture to Lean

**Status: unexecuted source preparation. No concrete capture or generated Lean
certificate has been accepted. P196 remains unresolved.**

This package prepares the data boundary required by
`NativeLookupClauseCapture`. It does not introduce a new semantic assignment
or a claim that the complete current encoder is equivalent to its Lean model.

## Exact mathematical output

For one authenticated successful `Learner.prefix` or `Learner.acceptance`
call, the renderer writes a fresh Lean module containing the literal captured
events and a finite final-pool projection. Its first endpoint checks:

`checkCapture finalPool expectedProgram observed = true`

with `decide +kernel`. Its second endpoint applies the existing
`checked_prefix_capture` or `checked_acceptance_capture` result to conclude
that the emitted signed clause list equals the modeled ordered delta.
No captured sample is supplied in this source package.

The stronger existing same-assignment endpoint still requires
`AcceptanceAgreement` and satisfaction of the old CNF by the same
`M, rc, x, label, pool`. This package does not choose a replacement label or
silently discharge those assumptions.

The required Lean checker source is 22,032 bytes, SHA256
`2a979c57d94c2463bb9991a340207e2ad6ce2e4b30016b59396ca74a81fdd6a5`.
Its source/API review is accepted at
`c8a6c27a2257c616aaa493c1816ad3d91f58c6d9`; actual first compilation and
FULL acceptance are still pending. A future concrete certificate must reuse
the genuinely accepted checker object after that gate succeeds.

## Source and execution boundary

The original encoder is the exact 11,588-byte `ice_sat.py` with SHA256
`63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df`.
The capture adapter is a separately owned source draft; it must receive a
review of its complete source before a real call is enabled.

The adapter uses an existing learner instance. The original getter performs
its normal lookup or allocation, and the adapter records the actual returned
ID. Pool snapshots use direct dictionary iteration and make no additional
getter calls. An emit event records the completed original CNF append after
the original solver call. Exceptions retain an incomplete receipt; partial
state is not presented as a successful capture.

The complete original module bytes, externally reviewed live method-code
hashes, interpreter identity, invocation ownership and exact resource limits
must be bound by the future reviewed runtime. This package has no network,
filesystem, solver, learner or Lean invocation.

## Data authentication and normalization

`normalize_capture.py` receives raw capture and pool-snapshot byte strings,
their externally pinned identities, the expected live-source binding and
reviewed limits. It verifies raw length and SHA256 before parsing each file.
Duplicate JSON object fields, numeric JSON tokens, nonfinite constants,
Python booleans in integer positions, noncanonical decimal strings, and
malformed key shapes are rejected.

The full raw pool preserves tuple/string/integer/None distinctions, including
unrelated key families. The normalizer checks positive distinct IDs,
unchanged old rows, exact modeled-key projection into indexed final rows,
every getter return, the complete unchanged old CNF prefix, and every appended
clause in order. The unmodified old CNF may contain unnamed auxiliary IDs;
no coverage of all old literals by obj2id is assumed. New emitted literals are
checked against the captured getters and the same final-pool projection. Request reversal occurs exactly once; the ordinary optional
center maps to terminal slot 0 or center + 1.

The top-level decimal-string `limits` object is hashed as sorted compact
JSON with `ensure_ascii=True`, `allow_nan=False`, separators
`(',', ':')`, one trailing LF, and ASCII encoding. That identity must equal
the independently supplied `capture_limits_sha256` binding. Larger inputs
are refused, never truncated into an eligible certificate.

`render_core.py` accepts the normalized immutable data and writes only
validated numeric literals and fixed Lean syntax. The final-pool projection
contains exactly the unique captured getter keys; all other keys map to 0.
The complete frozen pool remains part of the separate authenticated receipt.

## Remaining acceptance gates

The adapter, normalizer and renderer sources still require independent review.
No Python syntax validation, fixture, native call, source compilation, kernel
replay or generated-certificate audit has been run for these new components.
The exact future execution and its original evidence must have their own
reviewed binding. Successful existing proofs and consumed original logs must
not be repeated.

This is a bounded method-capture interface. It does not prove the Python
allocator algorithm, old-CNF SAT, other native variable families, whole-current
CNF coverage, existence of a suitable invariant, or the P196 conjecture.
