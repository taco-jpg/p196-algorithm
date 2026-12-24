# R70 held generic interval gate

This packet prepares one actual Lean 4.19.0 verification scope:
`P196Research70.CanonicalIntervalValue`, with exactly
`canonical_interval_digit_join` and `canonical_interval_value_join`.
It makes no claim that P196 is resolved or that the pending R13 results passed.

The exact source is 2309 bytes, SHA256
`cac15f777d7c4114cefb286a12b9e7af8d3f4675efeb003eaf20b35a072c4b19`,
Git blob `31ef435d0ef48821f80c17677b10aa556bfa038f`.

Its complete project dependency closure contains only three established modules:
`P196.Foundations.IncomingCarry`,
`P196.Agent104P620Witness.PalindromeBridge`, and
`P196.Foundations.LychrelDigitSums`.
Their source/object/trace triples retain the original R13 packet's accepted
A6 ledger keys and original artifact metadata. The unmodified helper also
validates its Gate5 transport and Gate12 report. None is compiled or replayed.

`accepted_objects.py`, `runtime_reuse.py`, and `reviewed_runner.py` are byte-for-byte
copies of the reviewed original R13 packet at the stated local intake. The small
controller subclasses its gate, retaining the artifact metadata checks, pinned
runtime restoration, native process supervision, and strict axiom-output parser.
The original helpers are unmodified. The source SHA is preserved in the receipt.
`lean_source.py` is the existing repository's nested-comment/string lexer. It
prevents the ordinary comment phrase "axiom audit" from becoming a false
forbidden-command finding. The forbidden-code tokens and actual imported axiom
audit remain enforced; the Lean source is unchanged.

The native scope is exactly one fresh compile with `-DwarningAsError=true`, one
official same-object `lean4checker` invocation, and one separate import-only
audit of both public names. All stages are sequential, use one complete object
namespace, and have 8 GiB address-space, 600-second CPU/wall and 64 MiB OS-stack
limits. Accepted dependencies are hashed again before and after the three stages.
Compiler/checker runtime identities remain pinned. Logs, source pins, partial
objects, Python errors, and final or failed receipts are exported as artifacts.

`preparation_hold` is true. Source validation is permitted while held; release
checks and native execution stop before any artifact download. The finite workflow
is prepared for `research/serotine70-middle-consumers-20261224` and is not launched
by preparing these files. Repeated workflow attempts or any previous run fail
closed; a continuation requires a separately reviewed change preserving its
actual evidence.

Repository placement is
`research/checkpoints/serotine70-middle-formalization/consumer_gate/`.
The prepared workflow belongs at
`.github/workflows/serotine70-middle-consumers.yml`.

The two consumers remain a separate held scope. Their future packet must reuse
this generic module's actual accepted object and the actual accepted R13 four
objects. The original-time residue consumer additionally needs four unchanged
legacy modules. Their exact full92af cache must be restored and validated first;
only a recorded cache miss permits their bounded recovery compilation, replay,
and imported audit. This initial generic controller does not enable that scope.
