# Conditional nine, ten and eleven profiles

**P196 remains UNDECIDED.** This subject preserves one conditional theorem about four consecutive nongrowing steps at the same column index. It does not assert that the required profile occurs on the decimal196 orbit or close a global branch.

## Exact statement and source

The theorem has 22 ordered arguments: `k`, `j`, `c`, `b`, `f`, `N`, `i`, `hk`, `hj`, `hc`, `hb`, `hi`, `hKNG`, `hJNG`, `hCNG`, `hBNG`, `hKJ`, `hJC`, `hCB`, `hBF`, `hLow`, `hBack`. It retains admissibility for `k`, `j`, `c`, and `b`, the guard `i < N`, four same-index column joins, four nongrowth hypotheses, the low-carry tuple `(0,1,1,0)`, and the reflected-carry tuple `(1,0,0,1)`. The `k i = 11` branch additionally requires `backCarry k N (i+1) = 0`.

The [canonical source](../../../../../lean/P196/Orbit196/NongrowthWindows/OlderHigh/FourNongrowingNineTenElevenProfiles.lean) is byte-identical to the original 11,297-byte source. Its public namespace remains `P196.Direct196Nongrowth.SevenFourNextOlderProfiles`, and its single public endpoint is `P196.Direct196Nongrowth.SevenFourNextOlderProfiles.four_nongrowing_nine_ten_eleven_profiles`. The [literal imported audit](../../../../../reproduction/orbit196/nongrowth-windows/older-high/four-nongrowing-nine-ten-eleven-profiles/FullTypeAudit.lean) changes only its first import line. The complete theorem statement, 22-argument call, and axiom query remain exact.

## Preserved original result

[ORIGINAL_ADMISSION.json](ORIGINAL_ADMISSION.json) records the exact original compile, default official kernel replay, and full imported audit as PASS, with 24.978494265000336 active seconds and 0.002336626006581355 cleanup seconds across three native calls. The admitted axioms are `Classical.choice`, `Quot.sound`, and `propext`. These results retain the conditional eleven guard and do not establish actual orbit occurrence.

[ORIGINAL_NATIVE_CUSTODY.json](ORIGINAL_NATIVE_CUSTODY.json) preserves all 105 original members literally, including source, audit, controls, history, complete streams, and four compressed binary products. The product bodies are carried inside that JSON; no standalone binary-object publication is claimed. [ORIGINAL_PLACEMENT_CROSSWALK.json](ORIGINAL_PLACEMENT_CROSSWALK.json) retains the earlier source-placement proposal. [PROVENANCE.json](PROVENANCE.json) binds every original and canonical identity and keeps all current runtime outcomes null.

## Canonical reproduction boundary

The canonical source imports `P196.Foundations.LychrelDigitSums`. The current Foundation differs from the original admitted source in two usage comments only; that exact source correspondence does not transfer original binary acceptance.

After the final canonical candidate and existing verification allocation are bound, the imported type audit is:

```bash
cd lean
lake env lean -j1 -DwarningAsError=true -DElab.async=false ../reproduction/orbit196/nongrowth-windows/older-high/four-nongrowing-nine-ten-eleven-profiles/FullTypeAudit.lean
```

This command is recorded for reproduction and has not been run for this placement. Fresh canonical compilation, official kernel replay, the complete literal type/arity/hypothesis audit, and axiom checks remain required under the existing verification controls. Final census, generated catalogs, global accounting, FULL and Final11 obligations remain separate. The registry entry is explicitly pending.

The original24/global caller attachment, universal selected-prefix supplier or complement discharge, seven coarse global False obligations, and the original decimal196 conjecture remain open in the retained admission.
