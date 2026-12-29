# S12 fifth-column B4=12 obstruction

Status: SOURCE_ONLY_UNCOMPILED. Native compilation, official same-object replay, imported full audits, and independent peer completion remain pending. The source-level argument below is not Lean acceptance. Operational timestamp: 2026-12-29 09:37:45 UTC.

## Exact mathematical objective

In the retained SAME canonical history E -> C -> R -> B, E grows from width K to width L=K+1; C and R do not grow. The existing S12ForcedThreeOlderPorts gives R3=C3=9, ordinary R4=C4=1, reverse R4=C4=0, E3=3+9*reverseE3, and ordinary E4=reverseE3. The retained older-E history also gives E0=12. Prove B4 != 12 without adding a premise to the existing full12 actual endpoint. The complete B4 != 10 parent remains the first conjunct.

## Scalar matching

The first new full12 scalar endpoint uses the exact reverse and ordinary emission equations for R4 and C4. For B4 in {12,14,15,16}, it returns the following SAME-row profiles:

| B4 | R4 | C4 | reverse R5 | reverse C5 |
| --- | --- | --- | --- | --- |
| 12 | 5 | 2 | 1 | 0 |
| 14 | 6 | 2 | 1 | 1 |
| 15 | 7 | 3 | 0 | 0 |
| 16 | 7 | 3 | 1 | 0 |

Both ordinary fifth carries for R and C are zero. This is proved by two named small-emission lemmas and exact linear alternatives, without a new enumeration.

The second new full12 scalar endpoint binds c=C4, a=E4, eps=reverse E3=ordinary E4, back=reverse E4, and inner=reverse E5. Its exact equations are
back=(a+inner)/10 and c=(a+eps)%10+(3+9*eps+back)%10, with c in {2,3} and the actual bit bounds. It returns either a=0,c=3,back=0,ordinary E5=0, or a=9,eps=1,inner=back,c=2+back,ordinary E5=1. It reuses accepted TerminalElevenNineThirdScalar.bit_cases.

Consequently B4=12 forces C4=2, reverse C5=0, E4=9, ordinary E5=1, and reverse E4=reverse E5=0. All these bits are the actual carries of the supplied rows.

## All-width induction

Define the state at n:
E_n=9, ordinary E(n+1)=1, reverse E(n+1)=0, reverse C(n+1)=0.
Here reverse E(j)=carry e (K-j), while reverse C(j)=carry c (L-j). The two widths are not interchanged.

Suppose 4 <= n and i=n+1<K. The delayed high digit of growing E at i is
(E_n+reverse E(n+1))%10=9.
Thus the SAME E->C map gives C_i=(E_i+1)%10+9.
The reflected C transition at i gives
0=(C_i+reverse C(i+1))/10.
Therefore C_i<=9; the emission already gives C_i>=9, so C_i=9 and (E_i+1)%10=0. Admissibility gives E_i<=18, hence E_i=9.

The reflected E transition is
0=(E_i+reverse E(i+1))/10.
With E_i=9 this forces reverse E(i+1)=0. The reflected C transition with C_i=9 forces reverse C(i+1)=0. The ordinary E transition gives ordinary E(i+1)=(9+1)/10=1. This proves the next state using a named scalar step.

Ordinary Nat induction propagates the base n=4 to n=K-1. K>=5 guarantees that endpoint is active. For K=5 the base itself is the endpoint. Admissible symmetry gives E0=E_(K-1)=9, contradicting the retained E0=12. No central-parity argument or assumption about the eventual palindrome row is used.

## Full physical and actual contracts

Earlier000S12FifthTwelveObstruction.growing_nine_tail_obstruction has all15 inputs, including the SAME E->C map, the exact width equality, and the base carries. It returns False.

Earlier000S12FifthTwelveObstruction.physical_s12_fifth_ne_twelve has the original17 physical B10 inputs plus E0=12. Its result is the entire physical B10 result first, followed by B4!=12. The new head premise is discharged from the old actual result.

Earlier000S12ActualFifthNeTwelve.actual196_s12_fifth_ne_twelve keeps exactly the original12 inputs. The entire 14682-character old source conclusion is retained literally as its first conjunct; the entire 16639-character expanded old audit conclusion is likewise retained literally. The proof extracts the SAME final tuple from hOld.1.2.2. After the existing width substitutions, hEPorts.2.2.1 is E0=12. Existing hMapE and hMapC bind the growing and nongrowing physical rows; hMapR transports the final exclusion to columnSum d H 4. No separately chosen row, bit, or map is introduced.

## Scope and dependencies

The existing B10 source/audit, ForcedThreeOlder source/audit, and accepted Foundation APIs are used directly. No accepted theorem is reproved or recompiled here. The new scalar source also supports the other three values, but this packet claims only the B12 exclusion at physical and actual levels. It does not exclude S3=12, does not exclude U3=14, and does not claim any surviving profile occurs on orbit196.

The earlier proposed width refinement is superseded in priority, not refuted: E4 in {0,9} and reflection already suggest K>=9; the B14 branch has additional carry restrictions. No unformalized width result is claimed as established by this packet. Root owns composition with the full22 global four-profile endpoint.

## Verification and recovery

Author first structural observation: 31/31, blob 9934b158f3006a5b3e2681d668ef366ea7a3ddb9. It checks all five public endpoints, full binder counts 12/12/15/18/12, complete expanded source/audit headers and conclusions, exact old-parent preservation, SAME witness projection, exact readbacks, and absence of placeholders/execution directives. These checks are source inspection only.

No Lean/compiler/checker/parser execution occurred in this child. No failed native observation exists for these selected bodies. Independent peer review is assigned to canonical_predecessors. Root alone selects and activates native gates.

Selected artifacts:
- scalar_source: f53e8004332ea87dc5530eb62c208b15c67506d6; 5585 bytes; SHA256 3fbba3f578b596d7dd9ff958a2122f18edd54b626a449e66b5dd479664c5aa81
- scalar_audit: eb5f4e85c4916d4c440ddd212bb11ca93932d3eb; 1678 bytes; SHA256 793f62ee2286c99d49fe8e22db7e14f768b4a98262f3c6739750e5399e206c49
- physical_source: ef967024548da8f20b4177211bd4781130a3dd7c; 10162 bytes; SHA256 4d9b47bbdf81424710f6050fad82cda8824e020f9ea8aa004c926bc449e466bc
- physical_audit: 34fe5e93e93cd2c3a640bfb8371a1a908b991752; 2267 bytes; SHA256 2531ac07da28371d8308bad2af76459fe1e2334608cfc0bc5b947104241dbe8c
- actual_source: 4b0d8b39ff42d74fac55b63caa6bad2e83c0713b; 17776 bytes; SHA256 2671447f2b66a93e4c143ee8ff43f01812ff9734a131b7a557dfac1420e8a875
- actual_audit: a5deda295208ff0c19cd71f01147c9247067b2de; 18593 bytes; SHA256 60ae02920b089778cedfa4b1506368fb30cecb6b88aff972a0f93096359b9654
- first: 9934b158f3006a5b3e2681d668ef366ea7a3ddb9; 11595 bytes; SHA256 c82158a63a34bd385e4c8542152f32a00ffd1d443ba593380f9d6c12003256b4
