# Historical T240/J24 width audit

**Status: source/hash audit PASS.** This is deduplication evidence, with no new Lean theorem or solver result. Historical J24 counts **24 junction coefficients**, with scalar stock separately appended. The retained W23 frontier counts **23 junction coefficients**. The old UNKNOWN result decides neither width.

## Immutable recovery

Library item `libfile_e0e35902d1b0819181472291e81bc62e`, backing file `file_00000000611c81f5beae9deffa8ce967`, version 0, resolved to `P196_P8UniversalPump_Private_2026-12-22.zip` (33,123,717 bytes).

Archive SHA256: `6d59b165bd35aa799da71a30cffaf0f66719db6671cc03f699f47303869b546a`.

All 43 members listed in `MANIFEST.json` were streamed through SHA256 和 byte-count verification. Every entry matched. Large CNF/SMT members stayed compressed on disk; no formula was rebuilt. The original scripts were read as text, never imported or executed. The complete source/hash receipt is `SOURCE_HASH_VERIFICATION.json`.

The exact public builder is [moving_scalar_seam.py at 7f404a15](https://github.com/taco-jpg/p196-algorithm/blob/7f404a15d8aca252db56b4bc6b7b2e763bea10c1/calculation/renewal_synthesis_20261221/resume_certificate/moving_scalar_seam.py), blob `0e04842b5065f5ac92fd7e3898fc34c0ab9dffd9`, SHA256 `6292207bb07eb45feba5ee0127d70ee41a1c6d3774a0922eff4a23e784eb625a`. Its bytes match the archived run manifest.

## Exact width evidence

The builder allocates the following at lines 101–103:

```python
    X = [[z3.BitVec(f'x_{t}_{i}', bits) for i in range(width)] for t in range(period)]
    C = [[z3.Bool(f'c_{t}_{i}') for i in range(width + 1)] for t in range(period)]
    H = [[z3.Bool(f'h_{t}_{i}') for i in range(width + 1)] for t in range(period)]
```

Both scalar-side exits occur **after** these `width` entries, at lines 113–114:

```python
        S.add(C[t][width] == bool(val(RB, 'low', t, cut + width)))
        S.add(H[t][width] == bool(val(RB, 'high', t, cut + width)))
```

The separate terminal scalar cell supplies the final guard at lines 123–126:

```python
        z = cut + width
        partner = V[t][-1] if g else bv(val(RB, 'dh', t, z))
        target = X[nt][-1] if a else bv(val(RB, 'rows', nt, z))
        S.add(target == bv(val(RB, 'dl', t, z)) + partner)
```

The independent whole-word checker makes the convention explicit, at lines 181–182:

```python
                left = B[t % len(B)] + [L['rows'][t][j % 20] for j in range(q)] + X[t]
                P = left + R['rows'][t] * scalar_length + left[::-1]
```

Thus `X[t]` contains 24 cap entries in the historical query. The scalar reserve contributes additional central cells. Its recorded minimum initial length is 2.

The retained `capCSP` at [126d1af2](https://github.com/taco-jpg/p196-algorithm/blob/126d1af27b0a0df49976840e290d69d65f539442/research/checkpoints/4363-w20-t240/csp.js), blob `ec1811adda888d0f2542803305cd5d14826c1fdc`, uses the same convention:

```javascript
 const X=Array.from({length:T},(_,t)=>row('x',t,K,(1<<19)-1));
 const U=Array.from({length:T},(_,t)=>row('u',t,K,(1<<10)-1));
 const V=Array.from({length:T},(_,t)=>row('v',t,K,(1<<10)-1));
 const C=Array.from({length:T},(_,t)=>row('c',t,K+1,3));
 const H=Array.from({length:T},(_,t)=>row('h',t,K+1,3));
   domains[C[t][K]]=1<<right.low[t][0];domains[H[t][K]]=1<<right.high[t][0];
   con([fixed(right.dl[t][0]),g?V[t][K-1]:fixed(right.dh[t][0]),a?X[nt][K-1]:fixed(right.rows[nt][0])],sum,'right_'+t);
```

| Quantity | Archived J24 | Retained W23 |
| --- | ---: | ---: |
| Junction entries per phase | 24 | 23 |
| Junction entries over 240 phases | 5,760 | 5,520 |
| Low carry entries per phase | 25 | 24 |
| High carry entries per phase | 25 | 24 |
| Separate scalar stock included in width | No | No |
| Clock | [1,0] | [1,0] |
| Translation mask | [1,0,0,0] | [1,0,0,0] |
| Scalar start | 8 | 8 |
| Closing edge | 239→0 | 239→0 |

Direct source comparison preserves the same finite equations at a common width K: coefficients 0..18, digits 0..9, binary carries, both fixed exits, the W20 predecessor digit, moving/stationary target crops, separate scalar guard, 和 actual modulo240 return. In the old 5-bit formulas, all bounded arithmetic here is at most19, so this comparison does not discard modular overflow.

## Why scalar-tail rigidity does not identify W24 with W23

The existing scalar-tail theorem supplies the last coefficient, but removal requires the actual low carry entering that last coefficient. The source-reviewed `W20ScalarT240.caps_scalar_remove` in `ScalarSuffix.lean` retains:

```lean
theorem caps_scalar_remove (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true)
    (hL : ∀t,t<240 → tailLow width t (rows.getD t [])=scalarCarry t) :
    capsB (width-1) (trimScalarRows width rows)=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq]
```

This is an all-phase premise. Existing odd-phase matching leaves the actual even-phase pre-tail exits to be checked. No unconditional W24→W23 implication follows from the known tail coefficients alone. Compiler/replay/publication of ScalarSuffix remains with its owner; this audit neither reproves it nor claims a new Lean result.

## Historical result 和 encoder reuse

The original scalar8 query produced:

- Z3 UNKNOWN after 243.65079175899973 seconds; SMT SHA256 `b6590baf893b6610f93ce01943d3a24ceecb69ba0032803b78ed1022b1dde986`.
- CaDiCaL UNKNOWN after 302.1620179369993 seconds, exit0; CNF SHA256 `8aa857e47c4b30a280fcd8e840b7f773e239ef2442bcc9a215d9813f1bbf1f73`.

These are two backends for the same historical K24 predicate. Neither is a mathematical exclusion or a witness.

The archived backend uses the saved SMT formula, then Z3 `simplify`, `bit-blast`, `tseitin-cnf`, followed by external CaDiCaL. Its source does not implement capCSP semantic-ID preservation, retained DFS-frontier blockers, or native learned-state restoration. Its original SAT decoder was unused because the executed run returned UNKNOWN; the archive separately preserves the later decoder fix. It is consequently not a direct continuation adapter for the current W23 cursor.

The unchanged, already published `pinned_bits.py`, `compact_encoding.py`, 和 `finite_encoding.py` packet is pinned at [047f3be3](https://github.com/taco-jpg/p196-algorithm/tree/047f3be3f05ba1b7ac1a3da9c4b441bdad446b2b/research/checkpoints/4363-sat-encoder-reuse). The owner can reuse its Bits arithmetic 和 generic finite-table method while retaining all original capCSP IDs, tables, ports, closure, root domains, 和 completed-prefix cursor semantics. The 456-specific constructor/runner is not a drop-in W23 query.

No solver, propagation, formula reconstruction, new branch decision, production edit, automation change, or Lean compilation occurred during this audit. P196 remains unresolved.
