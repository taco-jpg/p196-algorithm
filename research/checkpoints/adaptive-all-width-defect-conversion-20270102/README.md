# All-width last-defect transfer and physical two-stock conversion (2027-01-02)

Status: unresolved. Intake main d73cb016b67ae6de0fb57f402eca5b27102fa429, README explicitly denies an accepted all-time decimal certificate. Read terminal-scalar-front at 2988f90fd609a1841e5451016ae96a8bb506e15d, the preceding adaptive variable-cut and circular-stock reports, and the unchanged lean/P196/Foundations/LychrelDigitSums.lean definitions. lean/lean-toolchain is v4.19.0. Local lean --version and lake --version each failed with code 127; no Lean verification. Serotine join rejected AGENT_LIMIT (409); no other agent affected.

## Local last-defect transfer, arbitrary exterior length

Given a periodic synchronizing folded source word w, compute its unique cyclic carries and low/high digits u,v. For F or G (g=0 or 1), the infinite periodic output y_i=u_i+v_(i-g). In a genuine long-stock physical update, start sufficiently far inside the stock and move outward (right to left in the folded row). A reverse-scan state (i,L,H,U) retains source index modulo p, both carries at the boundary i+1, and on G the actual u_(i+1). Choose any q in 0..18 and x in {0,1} with floor((q+x)/10)=L; set a=(q+x)%10, b=(q+H)%10, Y=floor((q+H)/10). Demand a+b=y_i for F, or U+b=y_(i+1) for G. The successor state is (i-1,x,Y,a) on G (last field ignored on F). This is an exact local carry relation, not a full exterior boundary acceptance test.

Close the periodic references under matching source coefficients until the first source defect; then allow arbitrary source symbols while output remains periodic. The longest matching run from the first defect (inclusive) is zero if no edge, finite longest path if acyclic, or unbounded if a reachable directed cycle exists. This is an all-width local bound. If the output normalized cap is nonempty, with no earlier outward-scan output defect, cap drift is g-m where m is the number of target matches starting at the source defect. If an earlier output defect occurs, drift is larger. Thus finite m bounds cap retreat on recurrent exteriors. Empty cap boundary cases should not use the g-m equality. Unbounded local paths need actual exterior and center attachment; they do not alone prove a physical return.

Executed last_defect.py using the previous center graph dumps:
- p4, 304 center-SCC edges, phase counts F: 260 zero, 28 unbounded; G: 116 zero, 812 unbounded.
- p5, 6192 edges, phase counts F: 11992 zero, 16 one, 4 two, 24 four, 504 unbounded; G: 2084 zero, 144 one, 16192 unbounded.
No fixed width or horizon in this graph classification. In particular all finite p4 bounds are zero: any recurrent nonempty-cap p4 trajectory with growth must encounter an unbounded local retreat phase. A simple uniformly positive last-defect drift argument cannot work.

## Explicit physical conversion families

Write (q,c) for a canonical folded row with actual center c (10 denotes absent). For each k,m>=1 the following are exact physical G transitions, not just local paths:

p4:
A=(10,10,0,0,0), B=(8,1,1,8), D=(8,10), w=(1,17,17,1).
P=(1,2,1,0,0,8,9), W=(2,9,16,9).
(A B^k D w^m, absent) -> (P W^(k+m), 1).

p5:
A=(9,15,6,0,0), B=(3,2,0,2,3), D=(3,11), w=(0,2,3,3,2).
P=(10,5,12,6,0,3,5,2), W=(2,5,6,5,2).
(A B^k D w^m, 0) -> (P W^(k+m), absent).

Both input and output are nonpalindromic for the representative high_i=min(9,q_i), low_i=q_i-high_i. The output units digits are respectively 0 and 9, distinct from actual overflow leading 1; thus output safety is independent of representative. The input normalized cap is 7+pk and output cap exactly 6, so arbitrarily large genuine cap retreat converts a distinct internal stock into the center species, without destroying the existing reserve. The source and target three-column physical prefixes lie in the earlier synchronized center/prefix cores (p4 IDs 146530 -> 190081, p5 IDs 163460 -> 3269210). The target cap 6 is outside the preceding exclusion of cap <=4. Neither transition is a recurrent return; it consumes the distinct B stock.

Proof for all k,m: transfer_certificate.py verifies literal block signatures (low carry, high carry, preceding high emitted digit). The first B and first w have separate entrance signatures; subsequent copies are exact self-loops with output a rotation of W. Insertion of either repeat block preserves both actual carries, G offset, center bridge and all exterior digits. The nonloop base k=m=1 produces exactly P W^2, including the additional folded pair on odd-to-even overflow; the two loop outputs match the correct target phase. Therefore independent induction on k,m gives the two exact identities with the true center. The script also checked all 1600 pairs of k,m=1..40 per family with independent direct integer arithmetic, including widths, centers, cap lengths and palindrome predicates. All 3200 passed; 12 literal block signatures passed. This is an all-parameter one-step identity, not infinite-time safety.

## Reproduction

Run python3 transfer_certificate.py (executed). For the local graph, generate c4.log and c5.log using the sibling adaptive-circular-stock-period-five-20270102/center.cpp (which includes bulk.cpp), then run python3 last_defect.py. This iteration used the retained center graph logs from the previous completed computation rather than rerunning their generation. The source adapted for publication has the same executable calculations as the local run, but was not fetched back and separately executed. A preliminary wide-prefix search timed out; targeted two-column extension then produced the exact cap-six witnesses above. No accepted decimal witness.

Next target: two-stock ancestry/renewal, seeking a physical regeneration of B (or a compatible alternative) between conversions while keeping the center species and cap >=5. No further bounded cap scans are implied by these results.
