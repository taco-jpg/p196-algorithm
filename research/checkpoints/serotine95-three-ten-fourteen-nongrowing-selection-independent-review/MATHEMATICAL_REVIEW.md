# ThreeTenFourteen conditional nongrowing selection

Status: SOURCE_API_PASS_NATIVE_PENDING. P196 remains UNDECIDED.

## 1. Complete public contract

The sole public endpoint retains all nine original caller arguments. Its 16,463-byte raw statement is exactly the 16,422-byte parent statement plus one 41-byte r7 nongrowing conjunction. Removing only that insertion restores the entire parent type, including every clock, width, actual row, column map, carry port and conditional arm.

## 2. Witness identity

The wrapper calls the parent once and destructures its existing a=1, u=0, e=1 history. The contradiction uses the same s14, r14 and q14, with widths M-1, M-1 and M and clocks k-6, k-5 and k-4. No new canonical representative or orbit occurrence is chosen.

## 3. Retained nongrowing alternative

When the original r7 alternative is nongrowing, the wrapper returns its existing mode proof and original complete disjunction without projecting away any history.

## 4. Growing alternative fourth bounds

The parent growing-r7 arm supplies 5 <= s14[3] <= 9. The consumer obtains these bounds from the retained fourth-profile conjunction; it does not add them as new public hypotheses.

## 5. First forward transition

For L=M-1, s low carry at 3 and reflected carry at L-3 both vanish. The low carry recurrence and s[3] <=9 force low carry at 4 to vanish. The nongrowing emission identity therefore gives r[3]=2*s[3]+carry(s,L-4), hence r[3]>=10.

## 6. Physical middle bounds

Admissibility gives r[3]<=18 and bounds carry(r,L-4)<=1. The reflected carry recurrence at column3 therefore forces carry(r,L-3)=1. These bounds also justify the later constant-modulus simplification.

## 7. Delayed digit index

The delayed update at column2 has index L-(2+1)=L-3. With r[2]=18 and the newly forced reflected carry1 it yields delayed digit9. The helper explicitly normalizes L-1-2=L-3 and uses the same row r.

## 8. Second forward transition

The growing emission at column3, low carry(r,3)=1 and delayed digit9 give q[3]=(r[3]+1)%10+9. For 10<=r[3]<=18 this equals r[3], so q[3]>=10.

## 9. Contradiction

The retained q reflected carry at W-3 is zero. The reflected recurrence at column3 then gives floor((q[3]+a nonnegative carry)/10)=0, forcing q[3]<=9, contradicting the derived lower bound10.

## 10. Boundary and API use

The helper retains L>=4 and L+1=W; every column2/3 API side condition follows without truncated natural-number subtraction assumptions. All five foundational API signatures were read from the exact accepted foundation source and matched literally.

## 11. Dependency and independence

The accepted foundation is reused by its existing accepted key and object pin. The direct parent has a genuine source/API review but is still native pending. Root95 authored that parent; R126 independently authored this new closure. Root95's current review is of R126's consumer and discloses the parent authorship and prior symbolic discussion.

## 12. Limits

This source removes the growing-r7 alternative inside the selected conditional [3,10,14+2*a] history. It does not prove a global FiveNineNine obstruction, construct an orbit occurrence, establish a descent recurrence, or resolve P196. Neither this source nor its pending parent is represented as Lean-verified.

No source or imported audit edits were requested. The full source/audit pair remains at e632d07a308126c984793fafeb13c0d225ca4a2a. Run `node reproduce_review.mjs` from an available checkout to reproduce the independent source/data checks; this command does not compile Lean.
