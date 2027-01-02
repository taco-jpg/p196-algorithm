# Signed quotient corridors, finite relays, and closure obstructions

This family preserves twelve original bodies from the frozen `d044830bb7f2f13ccb4d6e7464d893defe43b9ec` to `c5618937904040b9c93fa60519789bd2e1f90ee3` interval. The papers study signed three-lump reversal, normalized middle dynamics, physical cap compatibility, and suffix-return obstructions. Their source dates, author/committer headers, original names and exact version occurrences remain in [PROVENANCE.json](../../../docs/audit/subject-preservation/original-d044-c561/signed-quotient-corridors/PROVENANCE.json).

The finite physical relays and necessary projections do not establish a closed all-time family. The original recorded computations remain original reports. This placement has not rerun a mathematical program, compiled the historical Lean draft, or granted current kernel acceptance.

## Read by mathematical question

| Question | Original report and exact remaining boundary |
| --- | --- |
| Signed three-lump reversal and renewal certificate | [signed-three-lump-renewal--c8d23badadd9.md](reports/signed-three-lump-renewal--c8d23badadd9.md) — Paper derivation of the literal signed triple reversal, a conditional exact growing return certificate, sign locks and a middle recurrence, plus reported finite searches. No returning macro constructed and no Lean acceptance. |
| Normalized middle and finite physical return | [normalized-middle-physical-return--fe5b4a176ab0.md](reports/normalized-middle-physical-return--fe5b4a176ab0.md) — Paper normalization/scaling argument and a genuine ten-clock physical trace with an eight-clock middle return. Head and tail fail to close; the stated calendar fails at clock11. Reported finite audits/searches do not establish an invariant. |
| Precision-seven physical middle relay | [precision-seven-physical-middle-relay--115cc690a9d9.md](reports/precision-seven-physical-middle-relay--115cc690a9d9.md) — Reported projected graph and paper uniform21-clock relay (22 nonpalindromic states); its12-clock middle cycle changes sign and the exterior does not return. Embedded Lean finite-arithmetic draft explicitly uncompiled. |
| Fixed twenty-four-clock return filter | [precision-seven-period-twenty-four-return-filter--125b219059b3.md](reports/precision-seven-period-twenty-four-return-filter--125b219059b3.md) — Paper necessary projected fixed24-return filter and reported exhaustive odd precision3..19 census. Does not exclude p>=21 without a smaller presentation, longer macros or arbitrary dynamics. Embedded Lean first-two-depth draft uncompiled. |
| Bounded middle/cap product exclusion | [bounded-middle-cap-product-exclusion--b151e7d7c9ce.md](reports/bounded-middle-cap-product-exclusion--b151e7d7c9ce.md) — Paper projection/soundness reduction plus reported finite graph decisions excluding eventual effective middle precision<=6 within the nonzero opposite-sign grammar. Also excludes repetition of two fixed calendars. Larger precision and changes of representation remain outside scope; Lean fragments uncompiled. |
| Suffix charge and short stationary-return obstruction | [suffix-return-charge-and-short-renewal-obstruction--ae1ec6c887c0.md](reports/suffix-return-charge-and-short-renewal-obstruction--ae1ec6c887c0.md) — Paper suffix-charge identity and sparse stationary-suffix obstruction, a sharp finite safe two-clock family, and reported finite graph exclusions for stationary-tail periods1..7. This does not exclude Lychrel existence, periods>=8 or aperiodic tails; no Lean replay. |

The normalized ten-clock trace has an eight-clock middle return, but its head and tail do not close and the reported calendar fails at clock 11. The precision-seven construction is a uniform finite twenty-one-clock relay; its middle-cycle sign change and exterior failure prevent interpreting it as a returning macro. Read these positive finite constructions together with the cap and suffix obstruction papers rather than extending their claims to later clocks.

The fixed twenty-four-clock filter is reported for odd precisions 3 through 19 only. The bounded-precision exclusion concerns eventual effective precision at most 6 in the exact nonzero opposite-sign grammar. The stationary-tail computation covers periods 1 through 7. These are separate hypotheses and bounds; none is a global existence or nonexistence conclusion.

## Preserved programs and output

| Original role | Current preserved file | Input and qualification |
| --- | --- | --- |
| Embedded normalized-middle audit | [normalized-middle-renewal-audit--06985dfac3fd.js](reproduction/normalized-middle-renewal-audit--06985dfac3fd.js) | Standalone BigInt JavaScript; eleven literal trace rows, j from 0 through 100, two gap widths. V8 syntax construction only, with no invocation. |
| Repeated-middle calendar sampler | [repeated-middle-calendar--06722baf9966.cpp](reproduction/repeated-middle-calendar--06722baf9966.cpp) | C++17, fixed seed 20270101, two widths and both orientations, twenty million trials per case, twenty-four-clock cap. Uncompiled and unrun here. |
| Original calendar output | [repeated-middle-calendar--d44a4020b11c.txt](verification-records/repeated-middle-calendar--d44a4020b11c.txt) | Preserves the original compile command and four reported rows; maximum prefix 10 and no second complete eight-clock lap. This is not a fresh execution result. |
| Precision-seven projection | [precision-seven-projection--5f411656b9a5.py](reproduction/precision-seven-projection--5f411656b9a5.py) | Python3 with numpy, scipy and networkx; arguments 7 and 7. Writes roots in its working directory. External package versions are not recorded. |
| Focused physical search | [precision-seven-focus--c1285553adce.cpp](reproduction/precision-seven-focus--c1285553adce.cpp) | C++17, fixed seed 196; reads the generated root pairs from standard input. A nonempty valid root list is required before its random-selection branch. |

### Prepared current commands

Run these commands from the repository root. They bind the preserved source filenames without modifying the original bodies. They are prepared instructions, not evidence that the original computations have been reproduced in the current environment. The samplers and graph builder retain their original finite workload.

For the standalone normalized-middle audit:

```sh
node research/digit-carry/signed-quotient-corridors/reproduction/normalized-middle-renewal-audit--06985dfac3fd.js
```

For the original C++ calendar sampler, build its binary in a fresh temporary directory:

```sh
(
  set -eu
  p196_corridor_repo="$(pwd)"
  p196_calendar_work="$(mktemp -d)"
  g++ -O3 -std=c++17 "$p196_corridor_repo/research/digit-carry/signed-quotient-corridors/reproduction/repeated-middle-calendar--06722baf9966.cpp" -o "$p196_calendar_work/repeated-middle-calendar"
  "$p196_calendar_work/repeated-middle-calendar"
)
```

For the projection and focused search, use one fresh temporary directory. The commands stop on a failed projection, an empty roots file, a malformed pair row, or a compile failure before invoking the focused consumer. The pair check is a transport/input-format guard, not a mathematical certificate:

```sh
(
  set -eu
  p196_corridor_repo="$(pwd)"
  p196_projection_work="$(mktemp -d)"
  cd "$p196_projection_work"
  python3 "$p196_corridor_repo/research/digit-carry/signed-quotient-corridors/reproduction/precision-seven-projection--5f411656b9a5.py" 7 7 > graph.log
  test -s precision-seven-roots.txt
  python3 -c 'import pathlib,sys; rows=[line.split() for line in pathlib.Path("precision-seven-roots.txt").read_text().splitlines()]; valid=bool(rows) and all(len(row)==2 and all(token.isascii() and token.isdecimal() and 0<=int(token)<10**7 for token in row) for row in rows); sys.exit(0 if valid else 1)'
  g++ -O3 -std=c++17 "$p196_corridor_repo/research/digit-carry/signed-quotient-corridors/reproduction/precision-seven-focus--c1285553adce.cpp" -o focus
  ./focus < precision-seven-roots.txt
)
```

`graph.log` and `precision-seven-roots.txt` are generated outputs, not missing repository inputs. The C++ consumer uses exactly the latter file as standard input. Their current contents do not exist merely because these instructions are present. The [archived-source replay convention](../../../docs/reproduction/ARCHIVED_RESEARCH.md) remains available for exact original-commit environments; no compatibility copy or new replay framework is introduced.

## Inactive Lean and proof obligations

The [normalized-middle arithmetic draft](source-history/normalized-middle-renewal-draft--ffff77941abb.lean) imports `Mathlib` and explicitly disclaims compilation or physical-theorem linkage. It stays under `source-history/`, outside active `lean/P196` and the active registry. Its definitions `reversePadded` and `middle` and the two theorem names `eightClockMiddle` and `physicalMiddleTrace` remain unchanged. Embedded Lean fragments in the reports carry the same uncompiled qualification.

The [authoritative open-problems record](../../../docs/OPEN_PROBLEMS.md) remains the maintained backlog. These sources leave the following obligations explicit:

- Literal signed triple reversal and true-width correspondence under the exact admissibility hypotheses.
- Uniform finite scaling and safety arguments, distinct from bounded audit samples.
- Physical cap projection and refinement soundness, including genuine growth.
- Finite graph/exact-return exhaustion at the precisely reported bounds.
- Any all-time construction still requires actual cap closure or a different globally inductive family.

## Exact antecedents and reference timing

The related antecedent reports already have preserved current identities. They are linked below and are not counted as new contents in this placement:

- [Reflected binary-carry reduction and nonclosure](../scalar-rays/signed-quotient-corridors/reports/global-binary-carry-nonclosure--3335577b50df.md) — the exact original report is bound at cited commit `d0c384a524a19522b45249c5908c39fd1d463bca`. Its paper arguments and recorded finite computations retain their original scope; no new independent mathematical or kernel validation is implied.
- [Aggregate signed carry debt](../scalar-rays/signed-quotient-corridors/reports/aggregate-carry-debt--26f05acff803.md) — the exact original report is bound at cited commit `d35c58a15d09f34f18500199c1b4a228e2fca413`. Its paper arguments and recorded finite computations retain their original scope; no new independent mathematical or kernel validation is implied.
- [Six-digit exterior corridor obstruction](../scalar-rays/signed-quotient-corridors/global-six-digit-exterior-obstruction/reports/global-six-digit-exterior-obstruction-research-notes--db01ba81adfa.md) — the exact original report is bound at cited commit `ab8e8f8c4f91e66a97920d12c78124966c3d4a7a`. Its paper arguments and recorded finite computations retain their original scope; no new independent mathematical or kernel validation is implied.

These antecedents remain at their existing scalar-ray-era subject paths. This guide connects them to the broader signed three-lump/cap/suffix family without copying or relocating their bytes.

[REFERENCES.json](../../../docs/audit/subject-preservation/original-d044-c561/signed-quotient-corridors/REFERENCES.json) retains all 29 exact lexical occurrences: twelve immutable commit citations and seventeen source/output tokens. Two `console.log` tokens are JavaScript APIs, not file dependencies. Three generated-output mentions are classified separately. Exact companion links preserve source-version timing. In particular, the projection and focused programs were introduced at edges 507 and 508, after the precision-seven relay paper at edge 506; the maintained pipeline is not mislabeled a companion present at that paper's first introduction.

| Original filename | Preserved current counterpart |
| --- | --- |
| `repeated-middle-calendar-20270101.cpp` | [repeated-middle-calendar--06722baf9966.cpp](reproduction/repeated-middle-calendar--06722baf9966.cpp) |
| `normalized-middle-renewal-audit-20270101.js` | [normalized-middle-renewal-audit--06985dfac3fd.js](reproduction/normalized-middle-renewal-audit--06985dfac3fd.js) |
| `precision-seven-physical-middle-relay-20270101.md` | [precision-seven-physical-middle-relay--115cc690a9d9.md](reports/precision-seven-physical-middle-relay--115cc690a9d9.md) |
| `precision-seven-fixed-24-return-filter-20270101.md` | [precision-seven-period-twenty-four-return-filter--125b219059b3.md](reports/precision-seven-period-twenty-four-return-filter--125b219059b3.md) |
| `precision-seven-projection.py` | [precision-seven-projection--5f411656b9a5.py](reproduction/precision-seven-projection--5f411656b9a5.py) |
| `suffix-return-charge-and-short-renewal-obstruction-20270101.md` | [suffix-return-charge-and-short-renewal-obstruction--ae1ec6c887c0.md](reports/suffix-return-charge-and-short-renewal-obstruction--ae1ec6c887c0.md) |
| `bounded-middle-cap-product-exclusion-20270101.md` | [bounded-middle-cap-product-exclusion--b151e7d7c9ce.md](reports/bounded-middle-cap-product-exclusion--b151e7d7c9ce.md) |
| `precision-seven-focus.cpp` | [precision-seven-focus--c1285553adce.cpp](reproduction/precision-seven-focus--c1285553adce.cpp) |
| `signed-three-lump-renewal-20270101.md` | [signed-three-lump-renewal--c8d23badadd9.md](reports/signed-three-lump-renewal--c8d23badadd9.md) |
| `repeated-middle-calendar-20270101.txt` | [repeated-middle-calendar--d44a4020b11c.txt](verification-records/repeated-middle-calendar--d44a4020b11c.txt) |
| `normalized-middle-physical-return-20270101.md` | [normalized-middle-physical-return--fe5b4a176ab0.md](reports/normalized-middle-physical-return--fe5b4a176ab0.md) |
| `NormalizedMiddleRenewalDraft.lean` | [normalized-middle-renewal-draft--ffff77941abb.lean](source-history/normalized-middle-renewal-draft--ffff77941abb.lean) |

This family adds twelve original typed contents only. Its four programs remain unexecuted, the Mathlib draft remains inactive, no original-owner profile is selected, and the separate earlier repunit family's 81 replay obligations remain open.
