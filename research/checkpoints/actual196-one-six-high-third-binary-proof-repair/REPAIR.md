# Task16 binary carry proof repair

P196 remains UNDECIDED. This is complete repaired Lean source awaiting independent review and native compilation.

The original strict attempt52224972507/job161499370511 failed in exactly three private declarations before any module was accepted. The actual failed transcript and the75-check parser result are preserved at d77b47599e2ddc99e47886164531cf28776eff1c. Both original and parser channels are closed.

The repair renames the unused private assumption ha to _ha in one_six_second_scalar. The mathematical assumption remains in its exact position and type. For one_six_third_cap it explicitly splits a and b into zero/one cases before omega. For one_six_third_maximal it explicitly splits a, b and c before proving all four conclusions. No hypothesis, public theorem type, imported audit, print command, import or linter option changes.

The bound follows because (5+9a+b) mod10 is one of5,6,4,5; adding a decimal remainder gives at most15. Equality15 requires a=0 and b=1, then x=9 and c=1 follow from x≤18 and the backward carry equation. These mathematical claims were already in the original source; this change supplies complete proof case splits to Lean.

REPAIR_DELTA.json contains the three exact reversible replacements. AUTHOR_INPUTS.json contains the complete original and repaired source, literal audit and full type maps. check_repair.mjs reproduces all author source/API checks without Lean, original requests or external downloads. No source-only check is treated as native acceptance.
