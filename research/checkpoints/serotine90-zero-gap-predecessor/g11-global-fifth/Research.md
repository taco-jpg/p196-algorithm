# G11 global fifth-coordinate restriction

Status: source-only Lean formalization with complete imported audits. Author text/API and finite arithmetic comparison passes 30/30. Independent review and all native gates remain pending.

The original23 actual endpoint retains the entire original22 G11 result and adds only the supplied next-palindrome hypothesis. The existing all-low terminal interface supplies D4≤9. The same G→E→B→D history then has

- G4 in {0,2,3,4,5,9,11,12,13,14};
- D3=8 if and only if G4=0 or G4=9;
- all exact matched E4/B4/D4 and reflected carries from ElevenGlobalFifthScalars.

The result does not eliminate the G11 branch.

## New source endpoints

- P196.Direct196Nongrowth.TerminalElevenGlobalFifth.eleven_global_fifth_scalars: full18 scalar statement.
- P196.Direct196Nongrowth.TerminalElevenGlobalFifth.physical_terminal_eleven_global_fifth: full15 physical statement, whole prior terminal ports retained.
- P196.Direct196Nongrowth.Earlier000Terminal100ElevenGlobalFifth.actual196000_terminal100_eleven_global_fifth: original23 statement, whole original22 parent retained.

## Carry derivation

Head10/9/9/11 fixes ordinary G4=1. The folded reverse transition at3 gives Gback3=1. The delayed digit following G2=9 is0, so E3=2. E3 and bounded ordinary carries give ordinaryE4=0. Existing Eback4=0 then gives B3=4+ordinaryE3, hence ordinaryB4=0.

Writing g=G4, x=Gback5, y=Eback5, z=Bback5 and w=Bback4, the exact same-row equations are

```text
e = (g+1)%10 + (11+(g+x)/10)%10
0 = (e+y)/10
b = e%10 + (e+y)%10
w = (b+z)/10
d = b%10 + (b+z)%10
d <= 9
```

These leave54 scalar states among152 bounded inputs. The Lean source performs this new finite classification with the existing public bit_cases API. The original computational file is preserved as design evidence; physical realizability is not inferred.

## Dependency and interruption state

All actual source and audit bytes are remotely saved. The earlier incomplete checkpoint remains immutable. The existing original22 G11 packet is854e8f67a6617a5072937eda724b5334c7f0c936; canonical_continuation reserved its independent review. The existing global interface is4042864bb116ab4ed00c0f053ff4bf8f07789fa2 with full auditbba4787ef12bdc38aaa22502e6ab1d3cb37654a4. No original acceptance is invented for it. The already-custodied bit supplier e1d465fea6c200aff712f8459d71cd8beddb75c7 and object3a5c577646586a0d1e913818c9600f5c600849bc require no reconstruction.

Root owns native admission and all branch writes. No Lean parser/compiler/checker was called by this author. Incoming_review owns the distinct G10 global23 continuation; this lane retains the G11/SAME-ancestor refinement.
