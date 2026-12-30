# Rooted phase-one modulo-11 applications

## Exact claims

**LEAN-VERIFIED.** Let `alt` denote `Agent2Exterior.alternatingSum`: the first coefficient has positive sign, with signs alternating thereafter. Both endpoints quantify over arbitrary lists `B0 B1 : List Nat` with `B0.length = 64` and `B1.length = 64`.

| Endpoint | Initial band | Initial `rho` | Next band | Conclusion |
|---|---|---:|---|---|
| `RootedPhaseOneMod11.r6_phase_one` | `[18,12,6,6,12,18]` | 0 | `[18,12,9,12,9,12]` | `alt B1 % 11 = 2` |
| `RootedPhaseOneMod11.v3_phase_one` | `[10,10,4]` | 2 | `[5,2,5]` | `alt B1 % 11 = 7` |

In each row the dynamical hypothesis is exactly `LatticeBand.ledgeOK 10 ⟨B0, initialBand, rho, B1, nextBand⟩ = true`. No clock, growth bit, output congruence, or orbit identity is an additional hypothesis.

## Existing laws and the checker bridge

The modular law and alternating-word algebra already appear in [`AlternatingCharge.lean`](../../../lean/P196/Bands/Complementary/AlternatingCharge/AlternatingCharge.lean): `normalize_alternating_mod11`, `alternatingSum_append`, `alternatingSum_reverse`, and `alternatingSum_zip_add`. The current repository also has the broader folded-word treatment in `P196.PaperMod11`. This package supplies two exact checker applications of those laws.

The proof uses the existing `ledgeOK_sound`, `LatticeBand.pairs_tm`, absorbing-block normalizer, and `digits_of_norm`. The checked next-band equality forces final carry 1 in each case. For sufficient stock, choose source central lengths 12 and 8 respectively; each raw symmetric coefficient word has even length and alternating sum 0. Normalization preserves that residue, including the appended carry. Its canonical digit pair-word therefore also has residue 0.

The existing exact pair-word theorem identifies that normalized pair-word with the checked target. Expanding its alternating sum gives `2 * alt B1 + 18 = 0 (mod11)` in the first case and `2 * alt B1 + 8 = 0 (mod11)` in the second, yielding residues 2 and 7. The even length belongs to the raw coefficient template; the carry 1 gives canonical digit lengths 141 and 137, respectively. No false even-width claim about those canonical digits is used.

## Use and limits

The missing application supplied here is a proved implication from the full accepted-edge predicate to the exact prefix residue needed by constructive searches for these two templates. Every accepted certificate edge in the stated scope satisfies the corresponding filter without adding any mathematical assumption. The theorem is conditional: this package supplies no accepted edge, complete cycle, numeric seed, or decimal Lychrel witness. It also supplies no proof that a particular SAT or bitvector formula implies `ledgeOK`; such encoding claims require their own bridge.

The source is [`PhaseOne.lean`](../../../lean/P196/Boundaries/PeriodicCaps/RootedPhaseOneMod11/PhaseOne.lean). Only the two application endpoints are registered in [`RootedPhaseOneMod11.json`](../../../lean/registry.d/RootedPhaseOneMod11.json). Verification uses Lean 4.19.0, `python3 tools/verify.py --changed`, independent `lean4checker` replay, and endpoint axiom audits. The allowed endpoint axioms are `propext`, `Classical.choice`, and `Quot.sound`.
