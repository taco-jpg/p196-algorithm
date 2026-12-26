# Phase9 carry refinement: actual history through phase20

Status: SOURCE ONLY, UNCOMPILED. The unchanged imported PhaseElevenTailRestriction is still a pending provider. No compatible native input, proof receipt, object, or mathematical acceptance is asserted.

## New necessary conditions

For the SAME positive period 304*k return, width at least4 and the actual phase11 last three coefficients [b,2,5]:

- If b=5, the fourth-last coefficient cannot be12.
- If b=6, the fourth-last coefficient and its actual entering forward carry belong to {(0,0),(2,0),(4,1),(6,1)}.

For width at least5 and actual phase9 last four coefficients [6,10,10,6], let y be the fifth-last coefficient and c its actual entering forward carry. The necessary relation is:

| Actual c | Necessary y values |
| --- | --- |
| 0 | 0, 1, 3, 5, 6, 8, 9, 15 |
| 1 | 0, 1, 3, 4, 5, 7, 9, 10, 14 |

These seventeen pairs are residual possibilities, not constructed returns. In particular, y11 is newly excluded, y4 forces c1, y8 forces c0, and y15 forces c0. The established y2/12/13/16/17/18 exclusions and earlier carry restrictions are reused through their original theorem APIs.

## Actual late-history equations

At the fixed complete-row coordinate j=4+w, A(u,i), L(u,i), H(u,i) are the actual cell and forward/reverse carries. H(9,0) and H(9,1) remain distinct: the predecessor equation uses H(9,0)=0, while the first displayed suffix output uses H(9,1)=1.

The phase15 crop is1. Its last source cell maps to phase16 penultimate j+2; its raw terminal maps to the phase16 last cell. The original late fiber supplies the actual low exit L(15,4)=0.

Phases17,18,19,20 have crop0. The phase19 raw terminal gives L(19,4)=0. The phase20 even terminal gives
5=L(20,4)+(A(20,3)+1)%10.
The accepted terminal_fiber API and actual low successors force A(19,3) in {2,6}. Conditional on the phase17 last cell/carry, this yields:
- last0/carry1: A(17,2) in {10,12,15,17};
- last5/carry0: A(17,2) in {0,2,5,7}.

For phase11 [a,6,2,5], the preserved phase15 low exit first forces A(16,2)=13. The new proof explicitly retains C=A(15,2)<=14 and B=A(16,1)<=9. Together with the actual equation L(16,2)=(B+L(16,1))/10, the phase17 fiber gives B in {1,3}; then C in {10,11}, L(15,2)=1, A(14,1) in {5,6,14,15}, A(13,1) in {2,3,7}, and the four stated (a,L(11,0)) pairs.

For the phase11 [12,5,2,5] branch, the same preserved low exit forces A(16,2)=9 and A(17,3)=0. The earlier actual cells then force A(15,2)=9, L(15,2)=1, A(16,1)=9, and A(17,2) in {0,9}, contradicting the new {10,12,15,17} fiber.

## Source preservation and remaining obligation

The only edit to the prior source02 is one appended region before its existing axiom-print commands. Removing that exact region restores all48568 prior bytes. Every old declaration, import, option and printed endpoint remains byte-exact. The same accepted102-record closure and pending a2f1 provider are retained.

No equality of adjacent cells or temporal clock sequence is supplied. Further elimination requires additional actual-row constraints on one of the seventeen remaining pairs, or an independently proved supplier identifying the relevant temporal observations. The accepted nonrigidity and finite-prefix countercontrols are not treated as physical-return impossibility theorems.

No compiler, source evaluator, project helper, census, original Actions/API, archive, bundle, object, opaque part, ref, or native execution was invoked. Root retains all runtime and acceptance ownership.
