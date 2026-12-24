# Independent exact-value 和 padded-middle Lean gate

This reviewed release packet contains four new modules 和 19 public theorem audits. It imports 78 exact accepted P196 modules, with no pending six-row or eight-row research dependency. Every mathematical source remains uncompiled at preparation time.

| Module | Public endpoints |
| --- | ---: |
| `P196Research13.BDeltaOneFullWord` | 9 |
| `P196Research13.BDeltaOneExactValue` | 7 |
| `P196Research13.BMiddleProjection` | 2 |
| `P196Research13.BMiddleActual` | 1 |

The exact candidate sources are respectively `3dfa67221715929a722d636499dc64720bffa0eef4ef05e54eb6b1f0d80a8697`, `61d16b9d1ef87efc3f4dd19b5715a3e08e43048918858d4b628d32f1c0192fff`, `64a709919157bd1eb19cbff6040b5d1daa5a37662ac8c4d0df7d2871974ac893`, 和 `827e261b86a534bf11b8705e6c8ac18dac88ac76d38133984195f04e064431ba`. The last source includes root's single qualification of `NormalizationBridge.canonical_admissible`; the original source 和 exact correction receipt remain preserved in `source_reviews/`.

## Mathematical statements

Write `r=m+4`, `S=[5,15]++9^m++[15,5]`, 和 `B=[11,11]++0^m++[11,11]`, with repeated-list notation for `9^m` 和 `0^m`. The accepted full-B block-value formulas are reused without reproof.

For a source row carrying no overflow into the current B-prefix row, FullWord proves both shell-boundary carries are zero whenever the full width is at least `2*m+9`. It keeps the middle coefficients unrestricted. At exact odd width `2*m+9`, the same source carry 和 current center zero force the original source center to be zero. Symmetry then yields the complete source word `S++[0]++S` 和 current word `B++[0]++B`.

At positive actual196 time `t`, assume the current canonical row has width `2*m+9`, prefix `B`, carry `1`, 和 a palindrome at time `t+1`. ExactValue retains the same canonical predecessor 和 every original successor coefficient, 和 proposes the two identities

```text
orbit 196 t     = (66*10^(m+2)+55)*(10^(m+5)+1)
orbit 196 (t+1) = 121*(10^(m+2)+1)*(10^(m+5)+1).
```

Here `m` is any natural number; no first-hit hypothesis or `m>=4` hypothesis is introduced. The value formulas do not exclude actual196 membership in this family 和 do not resolve P196.

MiddleProjection consumes the existing arbitrary-interval carry theorem. For the same full source word of width `2*r+c`, zero full carry 和 zero carries at both cuts identify the complete output of the cropped coefficient word with the corresponding middle of the full output. Its cropped input is exactly the column-sum word of the same padded original middle digits.

For `0<t`, `1<=c`, 和 a canonical actual196 row at width `2*(m+4)+c` with B prefix, MiddleActual returns the same canonical predecessor at `t-1`, its complete original join, both zero shell carries, the cropped middle's unchanged width, 和 every middle successor coefficient. The middle may have leading zeroes. It is **not** asserted to be a canonical number or an actual196 orbit member. This contract does not require a current overflow or following palindrome.

The full arguments, earlier preliminary source snapshots, root's exact-value source review, frontier's middle source review, 和 the namespace correction are preserved byte-for-byte. Source reviews are not native acceptance evidence.

## Exact dependency scope

The transitive accepted closure has 78 P196 modules: 26 original A6 ledger entries 和 52 original Gate12 accepted-report entries. The exact Gate5 dependency container supplies matching source/object/trace bytes. Relative to the independent five-module gate, the two added modules are `P196.Direct196Overflow.ZeroGapBValue` 和 `P196.Foundations.IncomingCarry`; six irrelevant dependencies disappear. Every accepted tuple comes from the previously reviewed 143-module crosswalk. No new research object is reused or assumed.

The original accepted-object 和 runtime recovery helpers are unchanged. They preserve genuine original reports, source hashes, object hashes, trace hashes, 和 exact official accepted keys. No accepted dependency is recompiled, replayed, or imported-audited.

## Required verification

Each of the four new sources receives strict Lean 4.19 compilation with warnings treated as errors, official replay of that exact regular output object, 和 an independent import-only audit of every public theorem. The resulting 12 native stages execute sequentially. A stage has 8 GiB address-space cap, 1200 seconds CPU cap, 和 1200 seconds wall cap. Genuine commands, UTC times, process IDs, cwd, relevant Lean environment, exit status, source/object hashes, resource observations, 和 full logs are preserved.

The official checker is unchanged: source commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`, binary SHA256 `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`. Its sole argument is the explicit nonempty target module. A single complete object directory prevents namespace shadowing. Imported audits recognize wrapped lists 和 axiom-free output, require all exact endpoints once, reject residual output, 和 allow only `propext`, `Classical.choice`, 和 `Quot.sound`.

A failure stops the gate while preserving completed objects 和 logs. Prior executions require an explicit continuation that reuses accepted stages. No automatic repeated workflow attempt is allowed.

## Coordinated release

`preparation_hold=false` in this release; the original held packet remains preserved at `6a4d45adf682d2d6e17e1a7d706611864b1a676c`. Source validation 和 local byte-identity modes start no native proof process 和 make no network request. The separate workflow belongs to the existing root13 CI ref, with distinct `middle_value_hosted` paths. It does not expand either the frozen five-module gate or the 39-module continuation. Root owns release 和 ref updates. No native proof result or P196 verdict is claimed by preparation.

Root source/controller review passed, receipt SHA256 `b4b3cea85964d9edb622210b18649144d99463a00d3ae890566b69e34019314e`. This release changes the hold flag 和 publication metadata only; all four mathematical sources, 78 dependency bindings, runner, runtime, 和 audit files are unchanged. Native acceptance remains pending.

## Exact failed-compile continuation

Original run 51656374315 at 60538690d0c052b5c61020a3c26cb74229bbe687 failed its first strict compilation. Lean reported `no goals to be solved` at FullWord lines 35 and 40: each preceding simplification already closes the length lemma. This packet removes exactly those two trailing `omega` commands. All statements, remaining proof text, three other module sources, 19 public audits, 78 accepted dependencies, official runtime, resource caps, and native-stage controller remain unchanged.

The exact original ZIP, receipt, pins, source, and log are retained. Before any native process, the runner requires that this is the sole previous completed workflow run, downloads its pinned original artifact, verifies the preserved evidence byte-for-byte, and checks that no compilation, replay, or imported audit passed. Unknown, active, successful, or additional runs require a separate reviewed continuation. This packet has source validation only until its actual hosted gates pass.
