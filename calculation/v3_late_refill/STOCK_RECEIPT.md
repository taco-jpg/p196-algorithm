# Exact V3 stock continuation receipt

Status: **COMPUTATIONAL EVIDENCE ONLY**. These finite decimal calculations are not Lean certificates, an all-time recurrence, or a resolution of P196.

## Scope and provenance

The source definitions were frozen at `f0226331937874c910faa84d6bf48c4f426e94a3` in `taco-jpg/p196-algorithm`. The scripts read the literal B39/U20 data and use the same V3 normalization, moving-wall word, and ordinary reverse-add semantics. They do not modify Lean sources or shared caches.

This receipt continues the two source families `U0_plus_7` and `uniform_empty_A` from the prior correlated and independent-channel receipts. At time 66 both have actual inlet carries 0 and 0, neutral stock 224, and inner stock 112. The complete junction is reconstructed as `left ++ [9]*224 ++ right`. The new calculations use this identical junction with outer stock 2, 4, or 8.

Every row retains the entire source junction, entire raw next junction, actual and required LEFT tiles, both counters, exact trim counts, longest 0/9/18 runs, source nonpalindrome test, exact recut test, and direct ordinary decimal successor equality. There is no prescribed neutral or absorbing-band formula after time 66.

## Portable reproduction

Place these files in `calculation/v3_late_refill/` in the repository:

- `full_correlated_trace.py`
- `unpaired_channel_trace.py`
- `literal_template_trace.py`

The first script defaults to the repository-relative `lean/P196` directory. An alternate frozen source directory can be supplied with environment variable `P196_SOURCE_ROOT`. The output metadata records the source pin above; that field is provenance, not an automatic assertion that the checkout equals the pin. Use that exact source revision when reproducing the archived evidence.

From the repository root:

```bash
python3 calculation/v3_late_refill/full_correlated_trace.py --out /tmp/v3-correlated.json
python3 calculation/v3_late_refill/unpaired_channel_trace.py --input /tmp/v3-correlated.json --out /tmp/v3-independent.json
python3 calculation/v3_late_refill/literal_template_trace.py --input /tmp/v3-independent.json --outer 2 --limit 300 --out /tmp/v3-outer2.json
python3 calculation/v3_late_refill/literal_template_trace.py --input /tmp/v3-independent.json --outer 4 --limit 300 --out /tmp/v3-outer4.json
python3 calculation/v3_late_refill/literal_template_trace.py --input /tmp/v3-independent.json --outer 8 --limit 300 --out /tmp/v3-outer8.json
```

Archived JSON receipts are losslessly gzip-compressed. Their Git blobs contain gzip binary, not base64 text. The JSON is indented and includes all arrays; compression was used only to reduce checkpoint size.

## Recut and counter policy

At each time, compute the full original `mwNextJ`. Peel one actual `U(t+1)` tile if it is a literal prefix; otherwise use LEFT trim 0. Peel the maximal exact suffix of complete `V(t+1)` tiles. The candidate natural-number counters are

```
a_next = max(0, a + LEFTtrim - 1)
k_next = max(0, k + RIGHTtrim + pC(t) - 2).
```

The sufficient theorem margin `a >= 2 and k >= 2` is recorded separately as `formalTemplateMargin`. The computation does not stop when this margin fails. It checks the complete ordinary successor equality directly, including at outer stock 1 and 0.

The script is not a search over all gauges or all possible descriptions of the ordinary successor. A failed candidate template does not imply that the actual reverse-add trajectory terminates or reaches a palindrome.

## Results shared by both source families

| Initial outer stock at time 66 | Checked times | First loss of sufficient margin | First failed candidate ordinary equality | Outer and inner stock at last source |
| --- | --- | --- | --- | --- |
| 2 | 66 through 267 | 92 | 267 | 0, 85 |
| 4 | 66 through 300 | 268 | None in this finite interval | 1, 81 |
| 8 | 66 through 300 | None in this finite interval | None in this finite interval | 5, 81 |

For outer stock 2, every edge from time 66 through 266 passes the exact recut, source nonpalindrome, and direct ordinary equality checks. Time 267 is still a nonpalindromic source, but the proposed successor template fails equality. For outer stocks 4 and 8, every edge from 66 through 300 passes all three checks.

Actual LEFT trim 0 occurs at times **91, 179, and 267** in the recorded window. This 88-step spacing is finite evidence, not a proved recurrence. No recorded raw junction starts with two complete U tiles, so peeling the maximal U prefix would give the same LEFT trim within this window.

At time 91 the required U92 tile is

```
[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1].
```

The actual raw LEFT prefix differs only in its final coefficient, which is 0. The source junction starts `[4,5,13,12,...]`; its actual reverse normalization exit is 0. This loses one outer tile but remains an exact ordinary edge when positive outer stock is available.

The all-0 inlet pair at time 66 creates an 18-band of maximum length 223 at time 67. At time 267 an 18-band remains in both examples (maximum length 115 and 112, respectively). Its presence does not by itself restore the lost outer tile.

## Distinct barriers

The earlier phase 18 failure is a failure of the prescribed correlated absorption. Independent LEFT and RIGHT words continue exactly past it. At phase 66 the actual two inlet carries fail the neutral-channel opposition premise. The complete original junction continues past that event with an 18-band. At time 91 the physical U-prefix trim fails, but trim 0 still gives a valid ordinary edge. Time 92 is only the first failure of a sufficient formal counter margin for the outer-2 example. The first failed candidate ordinary equality there is time 267.

These distinctions prevent a representation-specific obstruction from being promoted into an all-time P196 result.

## Exact artifact identities

| Artifact | Git blob SHA |
| --- | --- |
| full_correlated_trace.py | f05546d25fdfb3bf308dd8ca25a57e1114ae7762 |
| full_correlated_trace.json | 8eee9f7fcae206a6950b5370b07916f1ea87634b |
| unpaired_channel_trace.py | 92b78d459dcc0d0be7f97cdce00ee7fe376af0f5 |
| unpaired_channel_trace.json | 799662b43c0f4b6e489021c4fd9d0735be8ba4ce |
| literal_template_trace.py | a11d38e24d7c69e95e245d1ef90c592189d76b61 |
| literal_template_trace_outer2.json.gz | b0afca9af30ab04b2518f6b1a48c901c4d715a40 |
| literal_template_trace_outer4.json.gz | f61c2c7165d0ac0ef8c361681cb514e30aac5810 |
| literal_template_trace_outer8.json.gz | 3d2835197db787d42d11d2ea38e87bd17767619d |

The outer-2 gzip is 163136 bytes and contains 202 rows for each source. The outer-4 and outer-8 gzips are 201852 and 201821 bytes; each contains 235 rows for each source.

## Lean connection and remaining obligation

The verified source construction and actual original-port links are in `lean/P196/V3LateRefill/`. Commit `f4edd9ff8d3d1ea0591d099d8f3c77f2ef14b15f` passed the isolated changed gate with 19 module builds, 19 fresh official kernel replays, and 95 endpoint audits. This was not a full main-branch gate.

The broader phase-18 modules `EighteenBarrier`, `TerminalRoute`, and `OriginalBarrier` formalize a scoped correlated-recut obstruction. Their latest verification status belongs to the publisher's gate receipt; the finite phase-66-to-300 data here have no claimed Lean endpoint.

The historical PRO-R06-d-ac36 paper argument reports a protected rec0 boundary drift of -20 cells per 88 steps. Its match to the observed trim losses is not a capture proof. Application requires source-compatible graph membership, a physical transition correspondence, and a checked closure/potential certificate up to exterior contact. Archive recovery and that bridge are coordinated separately in issue #481; no further finite stock scan is required for this receipt.
