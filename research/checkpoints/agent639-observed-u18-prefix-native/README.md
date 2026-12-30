# Verified exclusions for the three observed U18 prefixes

The original `ObservedU18Prefix` source from commit
`dd8919dffa3899454662f5236922288e4ed3e952` passed its first strict Lean 4.19
compilation, default official same-object replay, and unchanged complete
imported audit. Each theorem has five literal inputs: `q`, `L`, admissibility,
the width lower bound, and the exact supplied prefix. The only reported axioms
are `propext` and `Quot.sound`.

| Theorem | Required prefix | Minimum L | Forced high index after six steps |
| --- | --- | ---: | ---: |
| `prefix27306` | `[11,7,18,10,8,9,6,16,10]` | 9 | 7 |
| `prefix28306` | `[11,7,18,12,11,9,2,1,13,12]` | 10 | 8 |
| `prefix74286` | `[11,7,18,1,14,9,9,8]` | 8 | 5 |

All three conclusions concern the SAME `iterPairs q L 6` row at its actual
resulting width. Its head is8, its specified coefficient exceeds9, and it is
not `BadWord`. The finite-prefix abstraction covers all64 inner-carry paths;
the accepted `actual_forward_admitted` theorem places every actual whole-row
transition in that abstraction. No phase or selected-path assumption is
added. These results eliminate these prefix extensions from a six-step
terminal bad-row obligation.

The ages in the theorem names come from the separately archived decimal196
census. Their actual occurrence is computational evidence, not a proposition
proved by this module. P196 remains unresolved. The original source header
that said verification was pending is retained byte-for-byte; `RESULT.json`
and the actual stage records give its new verification status.

## Native evidence

The runner used one worker,180 CPU seconds/210 wall seconds per stage,8GiB
address space, and a64MiB stack. All three first attempts succeeded:

| Stage | Wall seconds | Scope |
| --- | ---: | --- |
| `01_compile` | 87.170599 | New source only, warnings treated as errors |
| `02_replay` | 13.316481 | Default official checker, exact emitted object |
| `03_audit` | 3.067695 | Three unchanged complete five-input contracts and axiom queries |

Every actual command, source hash, object hash, timing, and log hash is saved.
The replay's pre/post object hashes agree. All accepted provider objects are
unchanged, with zero provider compile/replay calls. No census was rerun.
The three project dependencies are exactly Foundation, PrefixInverse, and
ActualPrefix; their original source/object pins and custody metadata are in
`PREPARATION.json`. They were symlinked from the existing authenticated
exact38 cache. Standard-library files and the official runtime were reused.

The independent source review by607 is included unchanged. It predates the
native run and deliberately retains that historical verification status.
There were no source repairs or failed native attempts in this packet.

The `.olean.gz` file is a deterministic, lossless carrier of the actual new
object. Its decompressed SHA256 is recorded in `RESULT.json`. The archived
runner documents the original639 claim and must not be presented as another
agent's authorization or identity. Any later verification must preserve its
own actual command and identity; the exact three commands are already in the
stage records. No canonical source-tree or main-ref mutation occurred here.
