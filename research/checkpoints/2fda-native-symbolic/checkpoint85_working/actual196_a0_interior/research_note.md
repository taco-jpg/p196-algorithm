# Actual A0: first interior carry island

Status: authored Lean source and static/API evidence only. No Lean compilation, proof replay, axiom audit, helper invocation, new acceptance or gate activation occurred. The existing two-target A0 gate is unchanged.

## Exact files

- P196.Actual196AZeroInterior: b2f0ca796640b5fcdfc7b0086eefcb5db2f8639d; SHA256 b739229e81c9439aef8139a894f951530e22e92865252ff3d71a0809085f1e11; 15020 bytes.
- Public-interface successor P196.Actual196OverflowPredecessor: 2023d5a1284620e6183d0f1d6fe8004332515fe2; SHA256 ae2a7f8701595fe4188dc9da77efdae9d970c3993927464dbca77a41f0e89ad4; 18494 bytes.
- Complete provenance: cf2b149290c85725605d802d1b554e7a624a042f; SHA256 b468488066b9ae458985479a7bf1c28734b16eb948afb10d8529a7a90292d2cc; 10794 bytes.

## Actual-history statement

Let d be the canonical decimal digits of orbit196 at time t. Assume t>=104, m>=1, L>=2m+9, the actual A0 prefix, the final overflowing addition, no palindrome at any time s<=t, and a palindrome at time t+1.

The theorem retains the actual canonical predecessors e,f,g,h at times t-1,t-2,t-3,t-4. Their widths are L,L-1,L-1,L-2 and their outgoing carries are 0,1,0,1. Every computed successor-row equality is included in the conclusion.

Set N=L-1, p=columnSum(f,N), q=columnSum(g,N). The entire e word is ShortBlocks. The earlier Port proof therefore restricts every coefficient of p to0,5,9,14. The initial returned prefix of p is14,14,0^(m+1),14,14.

The first-hit assumption excludes p being fully even: the accepted actual-even/high-head theorem would make the earlier value at t-2 a palindrome. There is therefore a first odd coefficient at some i>=m+5.

At that first defect the same actual source q has exactly one of:
- p_i=5, q_i=2;
- p_i=9, q_i=4.

All carries through the preceding even prefix are zero on both sides. At the defect, the low outgoing carry is0 while the reflected incoming carry is1. Since these are positions in one actual carry sequence, a later index j must turn the low carry from0 to1. The theorem retains i+1<=j<N-1-i and exactly one of:
- q_j=10, p_j=0;
- q_j=12, p_j=5;
- q_j=14, p_j=9;
- q_j=17, p_j=14.

Canonical uniqueness identifies f with the actual output digits of g. Thus the first unequal reflected digit pair of f is(2,3) or(4,5), with every preceding reflected pair equal. No independent realization of the folded coefficients is substituted.

These positions imply L>=2m+14. This improves the prior conditional2m+12 bound, but the correlated actual carry transition is the substantive condition. The first defect is before the centre; this endpoint only places j before the reflected first defect, not strictly before the centre.

## Attribution and difference from earlier work

The0/5/9/14 alphabet and equal shifted carries are not claimed as new mathematics. They were implicit in the old private Port invariant. A single insertion exposes that exact information through one public endpoint, preserving every old source byte and old endpoint.

The new file does not copy the minimum-width proof. It reuses NineRun's exact actual fourteen-return witnesses and the accepted even-profile palindrome implication. Earlier global7,7 or7,7,4 results are not applied to internal shifted substrings. The old complete nine-filled-word theorem is not treated as a theorem about an arbitrary larger interior.

The new conclusion is an explicit derived restriction on actual first-hit A0 history. It leaves all four interior transition cases open, as well as the B route. It does not prove that a finite local model occurs on orbit196, and it does not resolve decimal196.

## Verification and remaining readiness

The author audit binds37 exact API excerpts to9 full defining source bodies, performs101 data/source checks, records12 mathematical source dispositions, and independently enumerates304 bounded scalar cases for the two local implications. These are source and data checks, not a Lean kernel result.

The exact historical136 accepted-module metadata is reused. This proposed later dependency union additionally needs the already accepted modern Image pair, plus pending Blocks, Predecessor, NineRun and the new Interior source. Earlier121 and GrammarExact are not direct dependencies. Original Blocks' local carry-normalization failure remains preserved; a current independently reviewed repair must be pinned before any new strict source cut.

The published first Interior draft has a separate documentation-only successor correcting an overstrong centre sentence. Every mathematical declaration and proof byte is identical between those two versions. The original draft remains preserved.

## Next unresolved step

A genuine exclusion must rule out the surviving carry-island alternatives using further constraints of the same actual fourth predecessor h, the complete ShortBlocks word and reflected centre. A global prefix theorem cannot be transferred to an internal position without a new argument. This remains the active mathematical bottleneck.
