# Actual [10,4,17,10] return obstruction — source only

The candidate theorem excludes an actual canonical row of the decimal reverse-and-add orbit of196 with width W>=5 and folded prefix [10,4,17,10]. It is the remaining a=0,b=1,c=1 arm of Task29's predecessor family. No occurrence, complete descent invariant, First228 witness, original196 entry or P196 resolution is claimed.

## Argument retained in the Lean source

An incoming [1,5,11] row must grow because a nongrowing outer output is at least2. On its same source row the first columns are10,4+9a,7+9b, with a,b and the next reflected carry in{0,1}. The fourth reflected summand is (7+9b+c)%10<=8; its other summand is a decimal remainder<=9. Thus the fourth output is at most17. The actual-orbit endpoint obtains the genuine predecessor once, preserving the complete column join.

An incoming [10,4,17,10] row cannot grow: growing outer10 forces source9, the second output4 forces source14, and the third output is at most14. Its nongrowing source is exactly [5,2,8,15].

The same actual [5,2,8,15] row cannot have a growing predecessor: the reused five-two helper gives nongrowth. Paired carry equations give [2,11,3,17].

The same actual [2,11,3,17] row again forces nongrowth by the reused two-eleven-small-third helper (T=3<=7). Its source prefix is [1,5,11,18], contradicting the bound17. Every actual step uses canonical orbit196 at k-1, proves nextWidth=W from the actual no-overflow equation, and transports the entire current row through the full canonical successor join before applying the next theorem. All three widths stay W; no independently selected local row is substituted for an actual predecessor.

## Exact interface and reuse

Three public endpoints have raw type lengths198,212,220 and7,8,9 explicit callers. The imported audit preserves each full raw type byte for byte and prints all three axiom sets, as does the source.

Seventeen private declarations are copied literally from independently reviewed Task33, Task26, Task25 and Task29. Those donor modules are not Lean imports and no new credit is claimed for their proofs. The only Lean imports are the accepted Foundation and Prefix modules. The exact original bodies and all donor pins are in AUTHOR_INPUTS.json and DEPENDENCY_BINDINGS.json.

## Verification status

74 source/API checks,21 literal-origin checks, and9 bounded checks of the new scalar steps pass. The original five core files were whole-read and the source/API checker reproduced74/0 on those returned bodies. These are source and arithmetic checks, not Lean compilation. R134 is assigned the independent source review; actual native compilation and axiom acceptance remain pending. Source and audit contain no sorry, admit, opaque declarations or new axioms. No completed original log or archive was requested, no accepted module was rebuilt, and no inverse graph census was run.

Source core: 7161255334411a5c8239d800dee1976094778c4f
Source tree: bd1e070d3669e0ec448ea8b0cf74e9c9c4c68d88
