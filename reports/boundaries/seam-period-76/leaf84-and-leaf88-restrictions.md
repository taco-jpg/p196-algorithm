# N76: physical restrictions from Leaf84 and Leaf88

Label: LEAN-VERIFIED.

## Exact conclusions

Let `Q : Nat → List Nat` be the seam sequence used by the existing
`N76AssemblyMod11.edge` fixture. Assume every `Q t` for `t < 76` is of
length 18 and every original `mwedgeOK 10 (edge Q t)` for `t < 76` is accepted.
The two new necessary restrictions are

```text
Q28[16] = 11  →  Q28[15] ≥ 9
Q30[16] = 5   →  Q30[17] ≥ 9.
```

Indices are zero-based. These entries are raw pair coefficients in 0..18,
before ordinary decimal normalization. The root heads, bands, seam
displacement, centre pieces and trimming rules are the original fixed N76
definitions. The statements do not concern arbitrary decimal digit strings.

The public endpoints are
`N76LocalRestrictions.phase28_eleven_requires_large_previous` and
`N76LocalRestrictions.phase30_five_requires_large_last`.

## Mathematical gap closed

The saved Leaf84 certificate assumes 19 finite domains, eight interval
rows and two branch assignments. Leaf88 assumes 11 domains, three interval
rows and two branch assignments. Their historical Lean statements remain
unchanged; this package supplies their actual physical premises.

The published physical bridge supplies every needed domain and all but
two interval rows. The additional rows are derived directly from actual
normalization laws:

| Row | Literal interval expression |
|---|---|
| 4923 | `-x538 + x556 + 10*x4658 ∈ [0,9]` |
| 5257 | `-x556 - x557 + x592 - x4713 - x4769 + 10*x4714 + 10*x4768 + 10*x4879 ∈ [0,9]` |

Here `x` is the complete actual coefficient/carry valuation `fullVal Q`,
not an independently assumed integer model. For row 4923, the phase 29
column 41 transition rewrites the target into the actual low normalized
digit plus high carry `x4659`; the existing physical proof gives that
carry as zero. For row 5257, the phase 30 column 42 transition eliminates
the previous-phase expression, and the phase 31 column 42 transition
leaves its low normalized digit plus `x4880`, also physically zero.

Applying the saved leaf certificates then gives

```text
coefficientAt Q 28 41 = 11  →  highAt Q 28 40 = 1
coefficientAt Q 30 41 = 5   →  highAt Q 30 42 = 1.
```

Each zero-carry branch is impossible. All domains and rows are discharged
inside these proofs. No saved propagation outcome, narrowed-domain
assumption, projected-row hypothesis, or solver verdict is used as an
additional premise.

## Translation to seam coefficients

Both phase 28 and phase 30 junctions are of length 21. Historical column
`c` means junction index `c−22`, with the seam beginning at index 3.

At phase 28, `Q28[16]=11` forces high carry 1 at cut 19, independently
of the next binary carry. The high carry at cut 18 is then 1 exactly
when `Q28[15]≥9`. At phase 30, the actual high inlet at cut 21 is 1,
so the high carry at cut 20 is 1 exactly when `Q30[17]≥9`.
These are proved through the original normalization recurrence, including
the conversion from the extended `J ++ V` carries to the original cuts.

## Provenance and scope

The two original finite certificates come from
`P196_N76_IntervalCertificates_Private_2026-12-22.zip`, SHA256
`3ea0d2912936cf828749a464c72e9c46c1c2920070ba530b82d5ab4a15a50f1f`.
Their proof bodies are preserved; packaging changes import paths only.
The physical row audit matched the five original rows 4923, 4925, 5257,
5259 and 5094, together with all 17 referenced original variable names,
against the pinned original model.

This is a local necessary-condition theorem for the fixed N76 fixture.
It supplies no accepted assembly, exhaustive N76 partition, globally
impossible N76 model, returning junction, positive decimal Lychrel
witness, or conclusion about the particular orbit of 196. The remaining
historical leaves are separate obligations; their presence in a proof
dependency graph does not make them an exhaustive partition.

## Verification

All six private modules compiled and passed independent pinned
`lean4checker` replay. The two recovered certificates, two additional
rows, four physical carry endpoints, three carry-interpretation lemmas
and two coefficient conclusions account for 13 registered endpoints.
Their axiom dependencies are contained in
`{propext, Classical.choice, Quot.sound}`.

Independent source reviews checked the exact row identities, all domain
and row arguments, coordinate translations, literal coefficient
conclusions and import-only packaging. The initial ExtraRows build failure
is preserved privately; its repair removed two redundant simplification
commands without changing any statement or physical input law.

The unmodified official public gate

```sh
python3 tools/verify.py --changed 476636a4f1fc77ba4677c1f76d3e483622a713c9
```

passed the repository rules check, six public-module builds, six independent
kernel replays and 13 registered endpoint axiom audits. The gate took92.925
seconds, with725196 KiB peak child RSS. Each process retained one CPU, an8 GiB
address-space cap and a1200-second CPU limit; each checker invocation also
had a1200-second wall limit. Public source hashes matched the frozen,
independently reviewed import-only candidate at both ends of the gate.
The published physical bridge dependency is commit
`476636a4f1fc77ba4677c1f76d3e483622a713c9`.
