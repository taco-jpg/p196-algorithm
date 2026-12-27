# One surviving H1 physical history

Status: SOURCE_ONLY_UNCOMPILED. This is one finite physical witness, with no asserted orbit196 occurrence and no counterexample to P196.

The exact reverse-add chain is

4106765003 -> 7112441017 -> 14213883134 -> 57352714375 -> 114694439750.

The primary seed7112441017 has the displayed canonical immediate predecessor4106765003. The first five widths are10,10,11,11,12. The first four final carries are0,1,0,1. The source also preserves the next numeric equality step114694439750=172628936161, without asserting another profile.

| Role | Number | First four columns | Low carries | High carries |
| --- | --- | --- | --- | --- |
| Growing source | 7112441017 | [14,2,1,3] | [0,1,0,0,0] | [1,0,0,0,0] |
| Earlier F row | 14213883134 | [5,7,3,4] | [0,0,0,0,0] | [0,0,0,0,1] |
| Surviving E row | 57352714375 | [10,14,6,9] | [0,1,1,0,0] | [1,1,0,0,0] |
| H1 row | 114694439750 | [1,6,11,15] | [0,0,0,1,1] | [0,0,1,1,1] |

The F row's complete central block is [11,16,11]; its three central carries are1. These interior values are essential for the retained high carry1 at the fourth reverse port. This is a full-word history, not a relaxed exterior-row example.

A contemplated NG-only continuation from the shared h1/a1/b0/c0 arm would pass through [5,7,3,4]. The displayed history shows that its incoming step can grow, even with the stated F ports and complete future E/H1 words. Consequently a universal physical inference forcing that incoming step to be nongrowing is false. A theorem using actual membership in orbit196 could still exclude the branch; this witness does not address that stronger hypothesis.

The single closed Lean theorem local_high_second_survivor_has_growing_older_history has39 explicit conclusion fields: five Canonical digit functions, all admissibility statements, every full column list and whole carry trace, branch carries and widths, five exact numeric step equalities, and four complete nextColumns maps. Its imported audit repeats the entire2289-byte type and uses zero explicit callers.

The concrete digit functions are finite pattern matches. Canonicity is certified by finite digit bounds, positive leading digits, and exact value evaluation. Numeric transitions use the accepted Foundation theorem step_eq_word_value; no evaluation of reverseAux or decimalLength is needed. Closed finite-word checks use decide, with no native_decide, sorry, admit or new axiom.

Author62/0 checks all literal source/audit bindings, the complete statement, each numeric value, all exterior and central columns, whole carry arrays, full next-row maps and the critical surviving ports. The accepted Foundation is reused directly. No existing census or accepted native module is rerun.

Only this concrete witness is preserved. The active research continues on guarded actual H-family transitions, with both incoming alternatives retained where required. Strict Lean compilation and independent review remain pending.
