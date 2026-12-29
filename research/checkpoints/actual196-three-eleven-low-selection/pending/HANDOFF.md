# SAME three-eleven continuation

Status: SOURCE_ONLY_UNCOMPILED. No new native Lean acceptance is claimed.

## Four intended public statements

1. An actual [3,11,11,2] row at its own width>=5 is impossible.
2. Preserve the complete two-SAME-step14-family history and force c=1, in addition to the existing b=0. The earlier three cases001/010/011 become010/011.
3. An actual [3,11,13,5+2z] row at its own width>=5, z<2, has the SAME growing predecessor [12,17,5+9b,2z+9c]. The original canonical row, admissibility, whole next-column map, width relation, seven carry cuts and OverflowTail are retained. Its width K>=7; z=0 implies b=c; K=7 implies c=0.
4. Starting from actual [11,3,5,9] without extra width/time assumptions, retain the original SAME11359->511129->14-family maps and both SAME nongrowing descendants, then attach that SAME growing12-family parent. Current W>=9 and k>=8 follow. This is exactly five reverse steps, with two width decreases.

## Why the branch removal works

The original inverse of [3,11,11,2] is [1,15,15,0], [12,8,12,9], or [12,17,12,9]. Accepted OuterOne excludes the first. Every relevant [12,8,v], v=5/12/14, has a nongrowing predecessor [6,4,2/6/7], excluded by the existing accepted ThreeTwoObstruction.actual_six_four_bounded_impossible. The high [12,17,12,9] alternative has SAME nongrowing predecessor [6,8,16,4/9], then [3,4,8,2/4], whose only predecessors begin [1,12]; accepted OuterOne excludes them. Each actual predecessor uses its own width; the width4 reflection is checked before a width5 lemma is applied.

For the surviving [3,11,13,5+2z] family, nongrowth again forces first two source entries1,15. Original growing balance gives first source entries12,8+9a,5+9b. The accepted SixFour exclusion removes a=0. A new ordinary-Nat cell with original emission and reverse-carry equations gives fourth2z+9c and the low4 carryc; for z=0 it first gives c<=b. The remaining b1/c0 case would be actual [12,17,14,0], whose exact predecessor list is empty. Physical reflection gives K>=7 and center parity gives K7=>c0.

## Exact reuse and boundaries

Parent14 sourcee10cb928 at4df03293, distinct genuinee923558b, and transitive11359 sourcea4b3725f remain pending. The accepted external context is the previous122 union plus one existing module, P196.Actual196ThreeTwoObstruction. Its source395e57ea/object430a2b9f/resulta4cd435d are original CP162 attempt021 acceptance; original compile/replay/imported audit all passed. The original gzip-base64 carrier8dfb913d was read whole and pinned; the raw object was not locally decoded or replayed here. ACCEPTED_THREE_TWO_REUSE.json supplies exact source/object/transport metadata and all four original public headers.

All55 scoped finite diagnostic rows have ordinary Lean-by-decide statements in the actual source. They assert only exact local inverse lists, never occurrence or full-word realizability. The new ordinary-Nat cell is also formalized, with13 satisfying finite diagnostic assignments observed.

The generated final composition initially chose row-name i, which collided with the imported map's bound column index i. This was corrected before publication to row p and index i; complete parent payloads and raw public types are preserved in API_BINDINGS. No compiler failure is imputed. No source contains sorry, admit, native_decide or custom axioms.

Remaining actual branch: [12,17,5+9b,2z+9c] with z0=>b=c. No global cycle, descending invariant, actual occurrence or resolution of P196 follows yet.
