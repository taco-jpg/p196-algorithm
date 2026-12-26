# ParentBitZero measured compile repair 1

Exactly five private proof sites change. Both public statements 和 complete proof bodies, all other declaration bodies, imports, resource options 和 full imported audit remain unchanged. The new pair is source-only until strict compile, official replay 和 full audit succeed.

## Width fact

Original line 133 asked omega for `1 ≤ L`, while positivity remained inside `ha : Admissible L p`. The direct term `ha.1 : 0 < L` is definitionally the required successor inequality. The separate quotient transport already contains `Nat.sub_zero` 和 is unchanged.

## Scalar normalization

Each of the four scalar lemmas retains its original bounds `x ≤ 18`, `b ≤ 1`, `c ≤ 1`, actual quotient `b = (x+c)/10`, emission equality 和 conclusion. The repair splits the two supplied carry bits into four cases, then uses `change` to expose constant offset remainders 和 quotients. Ordinary omega receives only the resulting constant-divisor arithmetic.

| Helper | b=0,c=0 | b=0,c=1 | b=1,c=0 | b=1,c=1 |
|---|---|---|---|---|
| five_six_second_scalar | x=1 | x=1 | x=10 | x=10 |
| one_six_second_scalar | x=5,a=0 | x=5,a=0 | x=14,a=1 | x=14,a=1 |
| five_fourteen_third_scalar | x=9,c=0 | inconsistent | x=18 | x=18 |
| fourteen_fourteen_third_scalar | inconsistent | inconsistent | x=18 | x=18 |

The table describes symbolic implications, not a numerical census. The critical third-helper correlation `x = 9 ∧ c = 0` is preserved. No independent carry bit, width assumption, time assumption, or weaker conclusion is introduced.

## Exact preservation 和 status

The two complete trimmed public types remain 253 和 312 bytes, with 10 和 17 explicit arguments. Their whole proof bodies 和 the 1408-byte audit remain exact. SOURCE_DELTA.json contains all five complete substitutions 和 their inverse. AUTHOR_CHECKS.json records 49 actual structure/API checks, not Lean execution.

The first imported SixZero module already passed original compile, replay 和 full-two audit in run 51911750729. It must be restored from that accepted original object; it must not be rebuilt for this repair. Root owns the later native retry 和 original evidence. This source packet invokes no native process, original endpoint, artifact acquisition, accepted-proof repetition, or branch-ref mutation.
