# Epsilon1 G: two forced zero bits with the SAME actual incoming row

Status: SOURCE_ONLY_UNCOMPILED. The first native compile, same-object replay 和 imported full audits have not run for these two modules.

## Actual selector

`Earlier000OlderFifteenFourActual.actual_fifteen_four_family_zero_bits` has 11 inputs: t,L,a,b,x,d; width L>=5; a<2; b<2; actual canonicality; current four-prefix [15,3+9*a,4+9*b,x].

It proves a=b=0 和 retains one SAME actual predecessor e at t-1, width K=L, nextWidth= L, every pointwise nextColumns equality, flat carry, 和 the original NoOverflow four-column relation. Its first three coefficients are [7,11,11]. The current witness d is never replaced. The fourth coefficient x remains arbitrary.

The accepted private actual_fifteen_nongrowing_relation from module P196.Actual196FourteenSourceEighteenOneGrowing is consumed by its exact Lean4.19 mkPrivateNameCore name. Its implementation is not copied. The public nongrowing_inverse_unique is applied at the first three columns; no scalar inverse proof is reconstructed.

Writing the first three incoming coefficients as A,B,C and the second reflected carry as v, those accepted inverse equations give
A=7,
B=10+(3+9*a)/2,
v=(3+9*a)%2,
C=10*v+(3+9*b)/2.

The four bit cases are:

| a | b | Incoming first three |
|---:|---:|---|
| 0 | 0 | [7,11,11] |
| 0 | 1 | [7,11,16] |
| 1 | 0 | [7,16,1] |
| 1 | 1 | [7,16,6] |

The accepted actual_seven_high_third_bounds gives third<=14 after [7,11], 和 third>=8 after [7,16], at the incoming row's SAME own width>=5. Thus only the first case remains. The stronger [7,11] third<=13 theorem from source5bca1099 is not needed as a dependency.

The a,b here are the reflected G bits in the eventual consumer; they are not the S12 parameter or epsilon itself.

## RawG consumer

`Earlier000OlderZeroThetaEpsilonOneActual.actual_zero_theta_epsilon_one_leading_zero_bits` has six inputs: t,L,d, width L>=5, actual canonicality, 和 the complete `SixNineZeroThetaGrowingPorts (columnSum d L) L 1` predicate.

It retains that whole raw growing profile as its first conclusion. With a=backG1 和 b=backG2, ordinary admissible carry bounds supply a,b<2. Applying the selector yields backG1=backG2=0; the retained raw profile then yields lowG2=lowG3=0. The SAME actual G begins [15,3,4], 和 its SAME flat incoming H begins [7,11,11], retaining every clock, width, map, carry 和 normalized NoOverflow relation.

The raw profile's fourth/fifth coefficients 和 later reflected carries remain unaltered. The consumer does not assert c=0, d=0, epsilon=0, a palindrome, or a closed descent.

## Exact suppliers 和 separation

Accepted high source649185b0625d07ba282f6d14d43538ba9ce94b79, original gate8ebb79a6d47724bd373bb0f50b8fc71d92fc3898, historical logical object1d7a7d3d4afe5f101849743ae5323ec6f24c7581. Root owns custody restoration.
Accepted inverse source712f5034370d4aa45ecdaa613e20390ced9992e4/object70edbcd7b8aa9fe98fa2eb2fe03064f210ee464f is present in legacy158 custody.
Pending rawG source1ac7081ced82f1a0719f5f6831715a5be2a52e2c is owned by native_route.

The selector imports only Lean 和 the accepted high module. It can be verified before rawG. The separate consumer imports the selector 和 pending rawG. Root owns the further E/F/S12 assembly; this work adds no duplicate actual ancestor extraction in that chain.

## Deduplication 和 verification

The accepted high source's existing fifteen_terminal_zero_bits treats a different third coefficient6+9*b. Exact-name code/issue queries, all2500 archived481 comments, 和 the examined current505 discussion did not identify this actual4+9*b interface; observed prefix hits were unrelated finite rank/source lists. Root95's broader actual[15,3] third-bound lane remains separate.

Twenty author source/interface observations pass. Four complete source/audit blobs were hash-checked locally 和 reread from GitHub exactly. Both public results have complete imported audits; the consumer audit expands the entire rawG predicate in both input 和 output. There is no sorry, admit, native_decide or custom axiom. This is not a kernel acceptance; independent review 和 first native gates remain pending.

P196 remains OPEN.
