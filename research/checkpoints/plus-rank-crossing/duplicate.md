# Disjoint plus-source repick for the safe minus-6s crossing

The preceding PlusRankCrossing proof verified a safe two-clock original
edge from minus rank 6s to an image carrying both the old minus6s and new
plus7s factors. Here we replace that endpoint's ancestry by another
genuine nonpalindromic source that has the plus7s factor but **does not**
have the original minus6s factor. This is a finite actual common-future
edge, not a proved recurrent rank renewal.

Let s≥2, T=10^s, B=T−1, C=B(1+T²+T⁴), P=C(1+T⁷). For arbitrary padded
s-digit H, use the literal 5s-digit word

`V = 9^s H 9^s comp_s(reverse_s(H)) 9^s.`

Then M=(T⁷+1)V is two disjoint copies of V separated by 2s zeros. Since
H and the reflected complementary block cannot agree digitwise, V and
M are not palindromes. The actual first reverse-add is M1=(T⁷+1)S,
where S=V+R(V) and

`S=2B(1+T²+T⁴)+B(T³+T)`.

The raw base-T entries of S, low first, are [2B,B,2B,B,2B], with outgoing
carry 1 at every position. Thus its true block tape is
[T−2,0,B,0,B] with a single leading decimal 1. Its width is 5s+1,
leading digit1, units8. M1 has two such copies separated by 2s−1 zeros,
so it too is nonpalindromic and has original width12s+1.

In the genuine reversal of S, the head single digit gives a factor10
on its reversed full blocks. Writing Lr=9T/10−1, the unnormalized
second sum is [T−2+10B+1,0,11B,0,B+10Lr,1]. Its final pair differs from
[11B,0] by a single signed carry (−1 canceled by the next block);
hence S+R(S)=11C, exactly. The original second clock of M is
11P, the same integer as the preceding minus-source second iterate.
The source M has true width12s and both first clocks are safe.

For old factor exclusion note the exact identities
(T+1)C=T⁶−1 and (T+1)(1+TC)=T⁷+1. We have C<V<2C: C is the pal
word 9^s0^s9^s0^s9^s, V has extra nonnegative guard blocks and is not
that palindrome, and V<T⁵≤2C. If T⁶−1 divided M, cancel T+1 to get
C | (1+TC)V, and hence C | V, contradicting C<V<2C.

This establishes a safe common-future connection between two actual
distinct arithmetic source roles at the **same physical width**. It
does not establish an unbounded component or growth from the same
source family. The next missing link is an actual component edge to a
larger parameter.

The Lean module `lean/P196/Foundations/PlusRankDuplicateSource.lean`
uses the original numerical definitions and the previous exact
block normalization helpers. The regression `duplicate_check.js`
checks the literal equations on 28 instances (112 original evaluations).
