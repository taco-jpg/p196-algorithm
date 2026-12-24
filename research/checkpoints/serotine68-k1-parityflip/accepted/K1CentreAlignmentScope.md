# Complete K1 coefficient alignment at the arithmetic centre displacement

## Exact result

For either stored rec0 or rec1 lattice, every natural starting length `n`, every starting phase `t`, and every positive advance `d`, define

```lean
delta = (n + L.G t d + 1) / 2 - (n + 1) / 2
```

The complete coefficient-row equation

```lean
∀ j, j < L.m →
  (L.row (t+d)).getD ((j+delta)%L.m) 0 + (L.row t).getD j 0 = 18
```

holds if and only if

```lean
(n%2 = 0 ∧ d%80 = 18) ∨ (n%2 = 1 ∧ d%80 = 62).
```

There is no odd-overflow hypothesis. The old even-overflow exclusion and the newly verified odd-overflow classification are both used. For the stored rec2 and p12/m9 lattices the displayed row equation is impossible for every natural `n,t` and every positive `d`.

The two-stage theorems retain the exact second starting length `n + L.G t a`, phase `t+a`, and growth `L.G (t+a) b`. Two consecutive coefficient complements require `(a+b)%80=0` and `80≤a+b`, for either initial parity.

The displacement identity is proved for every natural `n,g`, including zero:

```lean
(n+g+1)/2 - (n+1)/2 = (g+1-n%2)/2.
```

These are coefficient-row statements at the specified arithmetic displacement. They do not prove a physical finite-centre-to-periodic-row implication, a realization of either transition, steady-carry compatibility, or an actual orbit property of 196. P196 remains unresolved.

## Endpoints and dependencies

`P196.K1Finite.ParityFlipRows` supplies ten endpoints in namespace `K1Twist`: `cntC_zero_iff_common_prefix`, `cntC_zero_iff_left_prefix`, `double_drop_getD_eq_mod`, `mis_zero_iff_pointwise`, `oddComplement_iff_pointwise`, `row_length_of_shape`, and the four concrete `*_pointwise_oddComplement_all_d*` endpoints. The generic counter theorem preserves truncation exactly; full-row coverage requires positive width and both original row lengths. No missing coordinates are silently ignored.

`P196.K1Finite.CentreDisplacement` supplies ten further endpoints: `centre_displacement_eq`, `even_centre_shift`, `mis_zero_iff_oddComplement_of_even_excluded`, `pointwise_centre_iff_oddComplement`, the four concrete `*_centre_complement_all_d*` endpoints, and the rec0/rec1 coherent `*_centre_two_stage_lower_bound` endpoints.

The four accepted project imports are the unchanged original `K1Twist` and the already accepted `ParityFlipReduction`, `ParityFlipScan`, and `ParityFlipClassification`. Their actual object/trace pairs are reused. The original finite tables, shape proofs, and all-positive even exclusions are not reproved.

## Actual verification

Source commit `a820aaed07e4bd31dfc903f1cc07e55c4c4ee275`, run `51660873981`, job `159689513732`, passed every stage on the first native attempt:

| Stage | Exit | Seconds |
| --- | ---: | ---: |
| Canonical source rules | 0 | 1.718 |
| Accepted dependency freshness, official `lake --no-build` | 0 | 0.416 |
| Strict new two-module build, `lake --wfail build` | 0 | 2.370 |
| Unchanged canonical changed-only verifier | 0 | 4.874 |
| Ten explicit Rows endpoint types/axioms | 0 | 0.416 |
| Ten explicit Centre endpoint types/axioms | 0 | 0.567 |

The canonical scope is exactly two new module roots and twenty registered endpoints. All four accepted imports remain byte-identical. Both new objects are identical across strict build, official replay and imported audits. Axioms remain within `propext`, `Quot.sound`, and `Classical.choice`.

Actual run receipt SHA256: `22fba357cf465b788b04d26e6bacbaf126d04ad6431f1348969f7c056b7a95ba`. Canonical report SHA256: `003c53473452f83f1baccfdb9ea926c70bc195edddb513ababccbf22bb344b88`.

The original artifact upload omitted hidden `.lake` product paths despite the successful runtime checks. Its raw proof receipts and logs are retained unchanged. A separate zero-Lean recovery exports the exact already accepted six-module cache, checking all original product hashes before copying them to nonhidden artifact paths. No new proof or replay is needed for that packaging repair; the product-recovery status is recorded separately from mathematical acceptance.

## Exact compiled-product recovery completed

Recovery run `51661715647`, job `159692329941`, at commit `138ecd17bb7db49b42b928ee28db47994509a967` passed. All 55 retained files, six accepted module object/trace pairs, and actual C/IR facets matched the original proof-run hashes. The recovery executed zero Lean builds, zero kernel replays, and zero proof checkers. The recovered ZIP is 1762638 bytes with SHA-256 `42f7cbe4097edef9a8430179164011ffe1d136747b49208fd1a4eae91ff0b1c1`; the actual recovery receipt has SHA-256 `e2eef5c08bc6e132b7bcb9140e87c2c28a0b49541e89cc2558e99d5d6e673da0`. It supplies the products omitted by the original artifact upload, without changing the already accepted proof result.
