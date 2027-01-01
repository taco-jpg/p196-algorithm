# Alternating-five to sparse relay

Exact original-folded one-clock F bridge. For any natural a and any finite list of pairs (u,v), start with ordinary pairs

`[5,4] ++ 9^a ++ concat_{(u,v)} ([14,14] ++ 9^u ++ [4,4] ++ 9^v) ++ [14]`,

and true doubled center 8. Original CompleteStep gives

`[10] ++ 9^(1+a+sum(4+u+v)) ++ [8]` with true center 18.

All parameters are independent (including zero). No anti-reflection premise. Both rows contain an original strict high witness different from 11. The proof uses actual leading state, exact low/high carry loops, appendWalk/repeatWalk, and the true Terminal/terminalCenter; it does not modify the original operation.

## Verification

- Exact source blob 39fee1696023f396f936160792f373663a77bca4.
- Native strict Lean 4.19.0 warningsAsError and independent root strict Lean + official kernel replay: PASS on bridge, safe_source, safe_target; propext only.
- Imports the unchanged SingletonRelay. Verified local dependency source SHA 094db366945652bf40a87d6d6115d0d86435de61 (imports MultiwallCutMacro and MultiwallRechargeEndpoints).

For a=0 and empty list, one canonical decimal realization is 5494500, whose actual reverse-add yields 5549445. The next original value is 10998900. This finite bridge enters the sparse anti-factor trajectory. It is not an all-time recurrence or Lychrel proof; the return from the later guard-7 family remains open.

## Genuine G ancestor

`AlternatingSingletonsToFive.lean` proves an additional all-parameter bridge:

`[14,9] ++ 9^a ++ concat_{(u,v)} ([4,9] ++ 9^u ++ [14,9] ++ 9^v) ++ [4]`, true even center

goes by one original G step to exactly the source of the F bridge above. Equivalently: alternating singleton raw 14/4 markers with arbitrary positive q9 gaps. Both endpoints are safe by genuine high witness. The physical incoming/outgoing Opp carry states, first cells of each gap, and actual even terminal are checked. Exact source blob af1ac0d878d5626b275d69a3f375256295c6867e; independent root strict Lean 4.19 and official kernel replay PASS3, propext only.

Thus any actual return into the singleton family or directly into the alternating-doubleton guard-5 family yields a further genuine path to the sparse guard-10 factor. The return into these families from guard 7 remains unproved.
