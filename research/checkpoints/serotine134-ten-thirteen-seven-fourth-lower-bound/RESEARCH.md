# Actual [10,13,7] fourth-column lower bound

Status: complete source-only Lean and imported audit; not compiled or accepted. The imported Task30 module has separately recorded Std compatibility obligations. This packet does not conceal that dependency status.

## Exact new claims

For a canonical actual row of orbit 196 at any clock and width W >= 5, first columns [10,13,7] imply fourth >= 12. A second endpoint excludes fourth 2+9*c for a retained bit c <= 1. These are local necessary conditions, not a proof that either row occurs and not a global P196 resolution.

Assume the fourth U is at most 11. A growing incoming row with first two emissions [10,13] is impossible by the literal existing helper. The same actual nongrowing predecessor p has [5,6,13,X], low carries [0,0,0,1], high [0,0,1,1], and NgCell X 1 1 U. The linear cell equation yields X <= 15; the X=9 wrap is retained.

The same p has a same-width actual predecessor q. Growing [5,6] with third13 is excluded by the existing high-third helper. Its nongrowing row is [2,13,6,Y], low [0,0,1,0], high [0,1,0,0]. NgCell Y 0 0 X and X <= 15 give Y <= 7.

The same q has a same-width actual predecessor r. Growing [2,13] is excluded by the existing helper. Nongrowing r is [1,6,13,Z], low [0,0,0,1], high [0,0,1,0]. NgCell Z 1 0 Y and Y <= 7 give Z <= 3. The potential Z=9 wrap emits9 and is excluded by Y <= 7, rather than silently dropped. The existing actual [1,6,13] theorem on this exact r gives Z >= 7, a contradiction.

All canonical witnesses, three earlier clocks, unchanged widths and complete nextColumns joins originate in actual_predecessor. The main proof establishes all four index bounds before opening predecessor existentials. Every fourth inequality is rewritten through its same-witness join. Terminal contradiction uses explicit Nat.le_trans and a closed decidable inequality, without running omega on the large existential context.

## Reuse and limitations

Nineteen private declarations are byte-literal from b25413a6; three local scalar proofs are byte-literal from the saved partial c923ca60. Three incoming profiles retain each donor's complete first-three-cell proof and replace only the exact fourth-cell specification with an upper inequality. No existing public [10,13,7,9] caller is used as a general fourth bound. The public [1,6,13] lower-bound theorem is reused, not reproved.

The actual imported Task30 source is 8c71b5b, with genuine report18d790/final3f519. It remains SOURCE_API_PASS_NATIVE_PENDING and contains four known by_contra compatibility sites outside this packet. This new source contains no by_contra, native_decide, admitted proof or new axiom. Dependency compilation must be repaired separately before native candidacy.

Root's initial route suggestion is disclosed in PROVENANCE.json. No scalar census, numerical orbit suffix, old proof/checker replay, native/parser/original/archive/opaque/ref operation was performed. The structural checkpoint0ed362 remains an escape cover with an unclosed return condition. This cut eliminates only its third-seven high-second fourth2/11 exit; V1's third-sixteen and low-second branches are separate.
