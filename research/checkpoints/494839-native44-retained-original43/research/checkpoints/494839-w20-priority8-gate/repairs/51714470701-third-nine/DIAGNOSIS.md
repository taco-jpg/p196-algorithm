# ThirdNine equality14 proof correction

Status: complete source; independent source/API delta review PASS (20b38f1c4bc1eed578c2299461972ba057a9ec44). Both replacement sources are uncompiled 和 unreplayed.

## Actual failure

Original run51714470701, attempt1, job159866076631 executed source commit a395d2f674952f6683209b4faff962208407651b. The exact original Terminal32ThirdNineBound source was7682e9d4d0b2ecdf62c91581d7430d03313b7f30. Its complete saved stdout reports exactly two omega errors, at113:18 and113:27, in phase30_ten_third_bound. Runtime authenticated the original prebuild/resource records; the failed invocation cost4.266216973000013 seconds, emitted no .olean, 和 performed no official replay. The canonical verifier was never invoked.

## Preserved statement 和 correction

The helper still proves T≤14 和, when T=14, a=4, z=9 和 c=1. In the a=4 branch the existing normalization gives

```text
z%10 + (4 + (z+c)/10) = T,
z≤18, c≤1, (z+c)/10≤1, z%10<10.
```

The corrected equality14 proof splits the SAME quotient j=(z+c)/10 into0 or1. If j=0 the left side is at most13. If j=1, the remainder must equal9. The original bound z≤18 then gives z=9. Rewriting this value into the same quotient equation gives (9+c)/10=1; c≤1 forces c=1. All other branches, hypotheses 和 conclusions remain unchanged.

This correction explicitly normalizes the quotient before the linear arithmetic calls. It does not introduce a selected inlet, replace an actual carry, enumerate a variable domain, raise a proof budget, or change any theorem statement.

## Exact scope

ThirdNine successor1feac959190aafd3458f60375961387bf486db6c changes one proof span only. Its13 declaration signatures, imports, options 和 all other bytes are unchanged.

Later Terminal31TenThirdBounds successorc0d92e1372e284f33b25a69bbeee4362e1fc9c5d applies the identical proof span to its exact copied helper. Its only other source edit updates the helper-credit short pin from7682e9d4 to1feac959. All seven credited helper declarations now match the repaired source exactly. The original source86494, full mathematical reviewfa11 和 descriptorc3d4 are preserved. This later module is outside the frozen priority8 and43 cohorts.

The original mathematical arguments remain valid source-review results. Neither the repair nor its copied-helper successor has been compiled, replayed or accepted. No compiler, checker, census, solver, cache installation, ledger mutation or ref mutation occurred during this repair.
