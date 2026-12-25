# IncomingEleventh: complete nonperiodic branch transport

Status: source-only, pending independent source review and original native
acceptance. The sole direct import is the frozen IncomingTenth module.
This implements the existing bounded AFTER_TENTH_INTERFACE argument, whose
separate arithmetic assessment passed twelve checks; that assessment does not
replace the review of this Lean source.

## Entry and exact branch table

The SAME incoming rows remain `f/F -> a/A -> e/E -> U` under three growths,
with `A=F+1`, `E=A+1`. The complete IncomingTenth conclusion is retained.
The only new public hypothesis is the SAME `U9=9`; prior `U6=U7=U8=9`
and all earlier premises are unchanged.

The parent gives `9<=e9<=12` and `U9=e9%10`, so `e9=9`.
Actual recurrence gives `low_e(10)=0`, `back_e(10)=1`.
The second growth becomes `output_a(9)+back_a(9)=6`, together with
`output_a(9)+10*low_a(10)=a9+1` and the reflected recurrence.
With the correct parent corridor `5<=a9<=16`, this yields the disjoint
alternatives `a9=14` and `a9=5`.

| Case | a9 | f8 | f9 | low_f(9) | low_f(10) | back_f(9) | back_f(10) | low_a(10) | back_a(9) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A1 | 14 | 6 or 15 | 8 | Retained actual carry | 0 | 0 | Retained actual carry | 1 | 1 |
| A2 | 14 | 6 or 15 | 17 | Retained actual carry | 1 | 1 | Retained actual carry | 1 | 1 |
| B | 5 | 15 | 9 | 1 | 1 | 0 | 0 | 0 | 0 |

The source's public branch object contains every fixed entry in this table.
It does not independently select any carry or claim global realizability of
a branch. In A, the first-growth balance is
`f9+back_f(9)=8+10*low_f(10)`, giving the exact alternatives eight/seventeen.
In B, `f8=6` would give `a9>=6`; hence `f8=15`.
The first growth then forces `output_f(9)=back_f(9)=0`, which yields all
four fixed f-carry facts shown in the B row.

## Room and the next coefficient

All possible `f9` values are eight, seventeen or nine, and differ from `f0=18`.
Width `F=10` therefore contradicts reflection. The source proves exactly
`F>=11` before using the index-ten interior equations. It does not claim
`F>=12`; the current-only width conclusion is correspondingly `L>=14`.

In A, the first growth gives `7<=a10<=18`; the second is
`e10=(a10+1)%10+4+back_a(10)`. Splitting at eight/nine/ten yields the
upper bound fourteen. In B, the actual zero reflected f cuts give
`a10=output_f(10)+9`, hence `9<=a10<=18`. The second growth is
`e10=a10%10+5+back_a(10)`, whose upper bound is fifteen.
The public common upper bound is therefore fifteen, retaining B.

The actual cut `back_e(10)=1` gives the common lower bound nine.
The delayed high term in the third growth is
`e9+back_e(10)-10*back_e(9)=9+1-10=0`; with `low_e(10)=0`,
this gives `U10=e10%10` and `U10<=5 or U10=9`.
No premise or conclusion excludes `U10=5`.

## Full audit and SAME actual witnesses

The physical and supplied-canonical endpoints retain the entire parent
conclusion as their first conjunct and append nine top-level conjuncts,
including the complete three-case branch object. The actual rows are still
the supplied `f,a,e,d` at `t-3,t-2,t-1,t`. The three private transport helpers
and the canonical-transport block are copied byte-for-byte from the parent.
The accepted ThirdGrowth API supplies widths/growth bits/outer coefficient;
the qualified width API derives the time-subtraction room internally.

The current-only wrapper constructs just those three predecessor rows.
No public age, future clock, palindrome, first-hit or additional actual width
premise is introduced. All three intended imported-audit types are fully
expanded and regenerated from source signatures.

No inverse query, orbit evaluation, new finite census, periodic-state claim,
unbounded induction or native process occurs in this authoring step.
