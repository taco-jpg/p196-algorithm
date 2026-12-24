# EightEighteenFifthOutput static binding review

**PASS_STATIC_BINDING.** Source remains **SOURCE_ONLY_UNCOMPILED**. No concrete binding, specification, or evident elaboration defect identified. No Lean/checker invocation or source edits occurred.

Source: `EightEighteenFifthOutput.lean.txt`, 13606 bytes, SHA256 `ff34be5b2c1cdfc1bd5cf7b9507b2b6e97fc635f110b0782f2b4ab866d098726`.

Audit: `EightEighteenFifthOutput.expected-audit.lean.txt`, 3428 bytes, SHA256 `0020cdfb97f8da21946ee7a48cf9a4e92a491ecda12a0940c6fb5fb536f3508b`.

## Imported contracts 和 branch selection

The accepted Fourth correlations select exactly the Q3=8 branch (C3,D3,E3,F3)=(17,16,13,3), or Q3=18 branch (18,18,18,8). Both give carry F(W−3)=1; their D inward cuts at W−4 are respectively0 和1. Low carries at index4 are C=D=E=1,F=0. Q's low carry at4 is respectively0 和1.

The unchanged accepted Fifth header supplies C4 in[10,13] for Q3=8 和[14,18] for Q3=18. Its source hash `810f22743d26a5bebdd4c1f666a4f33631a09696c387233663a59f1f3760be89` matches the local run51682554079 receipt's accepted target. Only the imported statement 和 receipt status were checked; no dependency proof or native stage was repeated.

## Original physical binding

The same four edges retain widths W,W,W,W+1,W+1. W≥5 suffices for every index4 access 和 the E→F growth emission at input3; overlapping reflections remain original indices.

At index4, C/D/E high quotients use outputW−4/inletW−5. F 和 Q, each of widthW+1, use outputW−3/inletW−4. The E→F emission correctly combines E4 with E3, using E's inletW−4 for the latter. F→Q uses F's actual low carry0.

The scalar mapping is (X,Y,Z,U,V)=(C4,D4,E4,F4,Q4), (a,b,c)=(C,D,E cuts atW−5), d=Fcut(W−4), e=Ecut(W−4). All premise positions 和 five returned families match. c receives no fixed value. d remains bounded by1, with d=1 only in families1/3.

All four Q4 exclusions remain explicit hypotheses of the refined conclusion. The family table yields C4≠12 和 Q4∈{1,2,3,6,7}. Q's original inlet atW−4 is bounded by1, so its displayed high quotient atW−3 is0. No independent Q carry or future profile is introduced.

## Audit

Both private helpers are verbatim. The entire expanded public type matches the audit example after whitespace normalization; all22 named arguments are applied in the correct order. Actual elaboration, kernel acceptance, axiom output, 和 resource sufficiency remain the separate native gate's responsibility.
