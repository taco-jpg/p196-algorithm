# Native transcript parser recovery

Status: the historical implementation was not found in the bounded saved locations. This is a new pure-JavaScript replacement derived from the actual saved controller, with the same stage and acceptance protocol as the unchanged six-module core.

## Invocation

Evaluate `verify_native_transcript.js` as trusted local source and obtain `verifyNativeTranscript`. Supply the existing evidence utilities factory result with `utf8encode` and `sha256`.

```js
const verify = new Function(helperText + "\nreturn verifyNativeTranscript;")();
const input = JSON.parse(inputsText);
input.log = savedTerminalText;
const result = verify(input, evidenceUtilities);
```

`INPUTS.json` contains the complete authentic frozen scope, full type inventory, original run/job metadata, expected original object bindings, checker digest and terminal digest for the saved partial run. It contains no terminal body. Obtain that body only from the immutable saved Git locator in `INPUT_MANIFEST.json`; do not request its closed original endpoint.

For a future run, the collector must supply that run's authentic terminal, independently bound original run/job metadata, exact frozen scope and full type inventory, original old-module object bindings and official checker hash. The parser itself performs no I/O. This packet authorizes no acquisition. Root remains the sole future original-terminal collector.

## Actual recovery result

One invocation against the saved run 51931467512/job 160561254940 passed 166 transcript checks. Eighteen additional comparisons match the prior immutable partial report and existing runtime bindings. The parser reproduces the original three accepted-stage receipt hashes. NineFourteenOneElevenIncomingProfile is the sole accepted module; Source35FifthColumnConstraint failed compilation; NineTwoSevenAffineIncomingProfile was unattempted. The failed Source35 output includes recovery `sorryAx`, retained only as a rejected diagnostic.

The result is `TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT`, with full-cohort acceptance false. No new Lean execution, official checker replay, theorem credit, original artifact/log request or byte-intake validation occurred.

## Exact scope and limitations

Checks cover ordered unique markers, source and object maps, fresh compilation, unchanged objects through replay/audit, exact commands and strict flags, one-CPU/8-GiB resource records, successful aggregate time at most 1200 seconds, original direct-dependency pins, accepted-module heads, complete endpoint/type inventory, compile/audit axiom agreement, standard axioms only, three original receipt hashes, null trace/key and zero old work. A failed stage is terminal and cannot supply an accepted object. Attempted but unaccepted modules are distinguished from failed-marker modules and entirely unattempted modules. Full acceptance additionally requires the caller-bound completed job's success conclusion and every frozen stage/module.

Original marker number tokens are preserved when reconstructing Python's sorted, indented ASCII JSON receipt files; converting parsed floats through JavaScript's normal serializer could change receipt hashes. Stage log file hashes remain original receipt claims: the timestamped GitHub transcript is not claimed to reproduce the exact per-stage log file. Run/job IDs and conclusion are checked against supplied original metadata; a transcript alone cannot independently authenticate a GitHub job ID. Full type equality is checked against the reviewed input inventory, not by parsing or re-executing Lean.

The single actual recovery transcript exercises partial failure only. No new full-success execution or synthetic test is claimed. Unsupported/malformed records fail closed. No inference about P196's unresolved conjecture follows from this parser work.

The fixed six-module native core 98e3c90e64851ff615541ddc94ff6f7466b965b8 and final a12bebd22ec1523df622faa75c9821e6ec2b9bc1 remain unchanged. This checkpoint adds only this recovery directory; no ref or active workflow is created.
