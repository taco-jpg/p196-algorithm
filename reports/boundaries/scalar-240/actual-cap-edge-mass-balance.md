# Exact mass balance for actual W20/T240 cap edges

## Checked mathematical statement

For every original accepted edge `edgeB width t src dst = true`, with t<240, the checked physical adapter gives

```
S' + H + g*d + a*b + 9*K = 2*S + L + g*p + 2*a*d.
```

S and S' are the sums of the actual source and successor coefficients. L and H are the actual left low/high carry ports; d is scalarDigit(t); p is leftHighDigit(t,cut(t)+19); a is advance(t); g is clock(t); b is the actual next W20 coefficient consumed by a moving crop. K is the sum of the two carry masses from normalizing src at L and reverse(src) at scalarCarry(t). Every quantity is defined by the original physical source, with no free inward-carry witnesses.

The formal natural-number equation is `dst.sum + massDebit t + 9*edgeCarryMass t src = 2*src.sum + massCredit t`. Keeping both sides balanced avoids truncated natural subtraction. Its modulo-9 consequence is valid at every actual cap row, including the literal 239-to-0 edge. No shorter temporal period is imposed on the 240 cap words.

Canonical module: [Mass.lean](../../../lean/P196/ScalarCapChecks240/Mass.lean).

- `W20ScalarT240.edge_mass_exact`;
- `W20ScalarT240.edge_mass_mod9`;
- `W20ScalarT240.caps_mass_mod9`.

The edge theorem has no additional width restriction beyond the positivity contained in the original acceptance predicate. This is not an assertion that a width-one cycle exists.

## Reused proof ingredients

The underlying normalization ledger is the existing `PaperMultiBand.norm_sum_exact`, applied to both actual directions. Scalar boundary carries cancel, producing

```
sum(low) + sum(high) + H + 9*K = 2*S + L.
```

The already checked `W20ScalarGauge.rawR_window` gives raw-window mass sum(low)+sum(high)+2*d when g=0 and sum(low)+sum(high)+d+p when g=1. The already checked `edge_raw_eq` retains the physical crop: a moving edge removes b; a stationary edge removes scalar(next)=2*d, supplied by the existing Tail facts. Combining these exact equations gives the displayed balance.

This is constructive_research's narrow original-row adapter from issue [481/8024308902](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8024308902). The generic conservation theorem, gauge list representation and Tail facts are reused directly. The canonical migration changes only two import lines.

## Source-bound verification

The isolated accepted source is [126d1af27b0a0df49976840e290d69d65f539442](https://github.com/taco-jpg/p196-algorithm/tree/126d1af27b0a0df49976840e290d69d65f539442/research/checkpoints/4363-w20-t240). Source SHA256: 3d5e0a1d0084784b399d2ee17b268a0d220e20a1481af4a58d9e490b582387f8; object SHA256: 4970d9b1ce77770fd259a0ad733ff3ccdd09e94d69f7c95ea577be8b0b5c8802. Lean 4.19 compiled in 11.2572 seconds and unchanged official replay passed in 5.2513 seconds. The three endpoints use only propext, Classical.choice and Quot.sound. Exact evidence is [isolated-verification.json](../../research/W20ScalarT240Mass/isolated-verification.json).

The original 13-module source/object closure, successful logs and failed first source/log are preserved in receipts/mass-verified-closure.zip on that source branch, SHA256 e4623388deeabef37df18aa72383e13d34c18a25b0a68153a445438974ddf621, 3,430,281 bytes. The only mathematical-draft repair was a missing List.length_nil simplification; no statement changed.

The canonical source SHA256 is ae5efec6b71262bf349e53dbc8bec29016041b26ec2cea00eba8fa5cc540a894. Only Penult and GaugeLists imports are changed to their existing canonical paths. [source-migration.json](../../research/W20ScalarT240Mass/source-migration.json) binds this identity and the independent physical-sign review. The unchanged-project gate passed at source `7f7ee8c4e4e95a67b3e7d21afeed406eb9cee0cc` in [run51532268972](https://github.com/taco-jpg/p196-algorithm/actions/runs/51532268972); its [canonical receipt](../../research/W20ScalarT240Mass/verification.json) records that separate execution. This is changed-source verification, not a full repository build claim. The historical draft comment in Mass describes its initial checkpoint; the source-bound receipts record its accepted status.

## Construction significance and limits

The theorem supplies sound full-row modular constraints for the existing producer, with coherent residue transitions across all 240 rows. It does not produce a modular contradiction, cap witness, ordinary return or P196 decision. The aggregate ledger was already compatible with this target. The producer owner separately measures the nine possible coherent initial-residue tracks without replacing the retained actual search frontier. The distinct alternating modulo-11 adapter remains its owner's work; this integration introduces no new search or generic mass proof.
