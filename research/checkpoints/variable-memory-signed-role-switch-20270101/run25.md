# Run 25 — third overlap pump and exact true-center gate

2027-01-02. Recovered main README/check.py and Run24. Issue506 remains OPEN; latest inspected comment 8313229476 explicitly says no existence claim. Public references remain unresolved. Run24 local certificate has since passed independent strict Lean 4.19.0 and lean4checker, per current README (not a proof of the original-word adapter). Serotine registration AGENT_LIMIT; no local Lean/lake.

## A. Finish the previously untreated third traversal

Use Run24's lambda5 folded family, s=2h+4, h=5+4k, u=s+1, L=3s-2, k>=1. Let b_j=14-a_j at even j and 13-a_j or 4-a_j at odd j depending on the signed mask, a_h=b_h=2. Write a=(a_0,...,a_h,b_(h-1),...,b_0). The positive-product tape p=a|(4,14,4)|reverse(a), q=(1+x^u)p. The EXACT low half of the symmetric q, up to and including its true last pair, is

    a | (4,14,4,b_0) | (a_i+b_(i+1))_(i=0..h-1).

This follows by reading q_j=p_j for j<u and q_(u+i)=p_i+p_(u+i)=a_i+b_(i+1). Length 2h+1+4+h=3h+5=L/2. Thus a port loop on the first a tape is not sufficient: there is a third stock-dependent traversal after the central p-only triple.

The Run24 high word U=(12,10,10,1), paired complements (2,3,4,3), generates overlap word O=(15,14,13,3) between complete repeated U blocks. In the exact G automaton, with S all compatible triples and H={(9,1,0)}, the local identities are

    {z in S : G(z,U) nonempty} = H,
    {z in S : G(z,O) nonempty} = H,
    G(H,U)=G(H,O)=H.

Therefore both high and overlap traversals have a UNIQUE admissible inlet, not just a preserved charge. Repeating O does not widen the set of possible inlet states.

## B. True-center closure, unique paired correction

Vary the final even coefficient A=a_(h-1) in [0,14] while retaining a_h=2 and b_(h-1)=14-A. The middle triple of the first traversal is (A,2,14-A). In the third traversal the last U and the last even symbol give (15,14,13,15-A,A+2). For a real growing predecessor of a width-L number, the predecessor width is L-1 odd. The last G transition reaches its single central raw symbol r, which must be even (twice a physical digit), with the two outgoing inward carry labels equal, c=d. This condition is exactly the actual center check, not the earlier complementary folded center.

For all 15 local choices, the intersection of those allowing the first middle triple from H and those allowing the true center suffix from H consists of A=12 alone. In detail, the first triple survives only at A in {10,11,12}; true center fails for 10 and 11. At A=12, G(H,[12,2,2])=K (the Run24 low port), and G(H,[15,14,13,3,14]) after center filtering is exactly {(4,0,0)}. The last overlap word is now O itself followed by 14; hence arbitrary repetition gives exactly the same true center, conditional on the inlet H. This resolves the true-center incompatibility of the old A=10 pump for any repetition count. It does not construct a complete G path.

Physical finite-support integration survives A=12: only the terminal even and central lanes change to (12,3,3) and (2,14,2), respectively. Both sum18 and have t=9 inside the exact digit capacity. Relevant new overlap sums remain high+low, between10 and18, or two low terms of sum<=8; no 9 coefficients, so the exact binary retention remains valid in both directions. All earlier split intervals and modulo9 alias shift at residue4 are unchanged. Executed original integer checks at s22 and s30, both aliases, verify actual rank+1, width+1, quotient growth, positive retention, signed borrow normalization, recentered transfer, changed mod9 and four nonpalindromic rows. The original exterior still rejects G.

## C. Universal short entrance obstruction, not an enlarged seed grid

The required unique high inlet permits an analytic elimination of the entire 3-coordinate prefix a1=x,a2=y,a3=z, if U starts immediately at a4, keeping a0=10, lambda5 and the Run24 endpoint bits. Run24's exterior theorem forces x in {6,7,8}, y=14-b2, 0<=b2<=8-x. Let t=p-10a+b be G charge. Start t=10. After x,y,z the charge is z-y+x-10 mod11; H has t=-1. Hence z=12-x-b2 mod11. As 0<=z<=13 and 6<=x+b2<=8, necessarily z=12-x-b2 in {4,5,6}. If e3=1, then b3=13-z=1+x+b2 and actual overlap y+b3=15+x>18, impossible. If e3=0, z<=4 forces z=4 and x+b2=8. The only reflected exterior caps are then (0,2,7,4), (0,1,6,4), (0,0,5,4). Each kills K by exact local transfer. This excludes the whole immediate-U entrance with the dual-center solution, for every k>=1, without a seed grid. A longer exterior pair-word or different pump is necessary. The true-center result alone is not a growing predecessor, let alone a regenerative forward orbit.

Next task: synthesize an exterior word using the simultaneous high/low and third-overlap inlet constraints, allowing a longer exterior pair-word or changed folded mask (rather than revisiting the excluded three-coordinate prefix). Keep A=12 or rederive the coupled true-center condition for a new pump. Require the FULL actual G path and then a genuinely recurrent forward macro with growing rank/width/quotient. No all-time claim.

Evidence: run25_check.js commit 9a366a75bfb285cb4e1dbe0b19148845dde3b635, local state assertions and two selected actual BigInt groups executed and remote readback reexecuted. Run25Center.lean commit f3146b780b60cee1ce89c25d9a51aba371abbf34 is source-only, not compiled; no claim of kernel acceptance. No expanded finite seed grid. Serotine AGENT_LIMIT; no post.
