# Three-growth amplitude contact birth

This checkpoint proves a genuine seven-clock **finite** birth of one amplitude tile into two adjacent amplitude tiles in the original folded reverse-and-add model. It is not an infinite recurrence or a decimal Lychrel existence proof.

## Exact statement

For every independent `u,v : Nat`, the source of `P3AmplitudeContactBirth.lean` is the raw ordinary word

```
[15,11] · (10,8,9)^(u+4) · [12,6,9] · (10,8,9)^(v+4), center = 10.
```

The seven genuine physical clocks are G,F,G,F,F,G,F. Their target is even, with raw ordinary word

```
[10,16,8,8,6,0,3,9]
 · (16,2,9)^(u+2) · (11,7,9)^2
 · (16,2,9)^(v+2)
 · [16,1,17,2,11], center = none.
```

The seven `CompleteStep` theorems use full original carry walks and exact terminal emission, with independently repeatable three-column loops at cuts 8 and 20. `safe_row` supplies a genuine raw high nonexceptional digit in every row 0–7, including every choice of both exponents. The source/target shape endpoints are axiom-free.

A concrete positive decimal realization at `u=v=0` is
`99989989989989969989989989989500100100100100300100100100126`.

## Verification and scope

- Source blob: `587569e21e014b0324f59ebea34a0cb9785d8c79`.
- Native Lean 4.19 strict replay: 10 endpoints passed. Seven step endpoints use only `propext`; `safe_row` uses `propext, Quot.sound`.
- Independent root strict replay and official kernel checker: PASS10, exit 0.
- Imported exact existing module: `SingletonRelay` in `research/checkpoints/centered-stock-relay` (blob `094db366945652bf40a87d6d6115d0d86435de61`), with its existing original physical dependencies.
- `receipt.json` is the exact numerical generator, witness, raw rows, port loops, and scoped failed continuation tests.

The paired contact is genuinely nonlinear: a single input amplitude tile produces two output tiles, whereas the same three-return macro on two independently separated sharp walls has no matching sharp-wall recurrence in the tested amplitude alphabet. All eight immediate destination species fail the next fixed three-return mosaic recurrence in that alphabet. Hence the birth does **not** yet replenish a proven all-time growing resource.
