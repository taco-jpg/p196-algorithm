# Five-clock mixed-precision Pal8 residual relay

For E>=2, P=10^E, original reverse-add gives the following exact integer chain. The actual clock is G F G F G.

| age | actual integer | true width |
|---:|---|---:|
|0|90P-1|E+2|
|1|190P-3|E+3|
|2|990P-22|E+3|
|3|1870P-33|E+4|
|4|9570P-352|E+4|
|5|18040P-693|E+5|

All six literal integers are nonpalindromic. The proof uses actual numeral widths and reverses precisely the true decimal blocks.

At the second G, the growing cap 187 cannot simply be divided by ten while holding a fixed two-digit cap. The exact decomposition is 18*10^(E+2)+7*10^(E+1)-33: the emitted residual 7 survives as a real middle coefficient. Regrouping with a two-digit low cap 67 gives middle width E and middle 7*10^(E-1)-1. After the next F the cap pair is 95/48, with middle 7*10^(E-1)-4. After the next G the pair is 18/7, middle width E+1, middle 4*10^(E-1)-7. This is actual finite residual transport, not an invariant under repetition.

The three growth endpoints also have true Pal8 trailing-rank-one aliases, respectively:
- P1 = 8 followed by E nines followed by 8,
- P3 = 86 followed by E-1 nines followed by 68,
- P5 = 803 followed by E-2 nines followed by 308.

The proof establishes that these literal P_i are palindromes, their multiples 10P_i are nonpalindromic, and the original step of 10P_i equals the original step of the corresponding endpoint at ages 1, 3, 5. The last equality is a common-next identity, not a claim of further finite or infinite safety beyond the six listed actual rows.

## Verification
Exact [ResidualPal8Relay.lean](ResidualPal8Relay.lean) blob bbc0b6e1dab991cfccbc3ff52b15384212d95888; strict Lean 4.19 and official lean4checker independently passed. Endpoints five_steps, actual_relay, pal_alias and n5_width depend only on propext and Quot.sound. No sorry, admit or native_decide. The role change has **no verified parameter-increasing return** or unbounded safe component.
