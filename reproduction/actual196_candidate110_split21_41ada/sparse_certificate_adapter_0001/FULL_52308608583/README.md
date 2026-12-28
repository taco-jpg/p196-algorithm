# Sparse certificate adapter: verified Lean result

**P196 remains unresolved.** This verified module proves the conditional implication

```lean
checkSparseCertificate196 M productRows safetyRows = true
  → Lychrel196.Decimal196Conjecture
```

[SparseCertificate0001.lean](SparseCertificate0001.lean) contains the complete source. [SparseCertificate0001.olean](SparseCertificate0001.olean) is the exact serialized object that passed the kernel check. [Root_FULL_adoption.json](Root_FULL_adoption.json) records the complete acceptance evidence.

## Certificate obligations

The product support contains the two initial carry states, is closed under every matching canonical transducer edge, 和 satisfies every terminal acceptance implication. Its input 和 output DFA states remain independent. The optional extra output pair is consumed exactly once; centers remain separate from pairs.

The safety support contains the initial DFA/monitor pair, closes under all allowed pair symbols, 和 rejects applicable bad centers. The empty-pair convention 和 the distinction between `none` 和 `some 0` are preserved. The literal seed uses pair `7` 和 center `some 18`.

The verified endpoints are `sparse_horn_to_checkHorn`, `sparse_safety_to_checkSafetyRows`, `boolean_encoding_eq_alphabetDFA`, `sparse_certificate_to_boolean`, 和 `sparse_certificate196_sound`. They connect stored finite supports to the existing Boolean certificate, avoiding explicit enumeration of every DFA-state pair 和 the dense encoded successor search. No performance bound is claimed for list membership.

## Actual verification

Candidate `fc79bb638c7ee2d95b049e63da3b6a4feced6729`; run `52308608583`; job `161773203735`; push attempt `1`.

| Stage | Return code | Seconds |
|---|---:|---:|
| Strict source compilation | 0 | 0.621321 |
| Same-object kernel check | 0 | 0.166870 |
| Fresh imported five-endpoint audit | 0 | 0.266603 |

Lean 4.19.0 used one thread, stack `262144`, fatal warnings, 8 GiB address space, 和 time limits `120 / 120 / 60` seconds. The first four endpoint reports contain `[propext, Quot.sound]`; the final implication also contains `Classical.choice`. No `sorryAx`, `Lean.ofReduceBool`, or unknown axiom appears.

Source: 10805 B, SHA256 `46e9d91b76947aa525186b46c7fed6618c02c915a2e4736334359723fbeeae89`. Object: 350888 B, SHA256 `4e3eda1fbcaf2faa08533dd58b57a7c1e49ffdd3ad15500c704654d218088f23`. The context contains 22 accepted imports 和 the target. All 49 compiler protections 和 91 official protections remained unchanged.

Complete diagnostics 和 34 exports are preserved at `a10c9d611641c88eee2267fc31d88d10a6b5007f`. Root verified 209 actual comparisons; independent review verified 1012 evidence comparisons 和 215 consumer comparisons; Root then verified 173 acceptance bindings. Accepted imports were not recompiled during review.

## Remaining mathematical obligation

This adapter supplies no transition table, final-state labeling, product support, safety support, or successful certificate evaluation. A concrete complete certificate 和 its Lean-checked success remain necessary for a P196 proof. A partial search graph does not satisfy that requirement.
