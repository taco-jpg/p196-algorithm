# Double physical growth into arbitrary zero-stock families (2027-01-01)

Status: unrestricted paper identities and executed JavaScript regressions; no Lean kernel verification, no decimal Lychrel existence witness. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence unchanged. Read main foundations (blob 8a865176625283648a8a20dd2411ed77670eb0a2), [affine-run checkpoint](../affine-run-existence-20261231/README.md) (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), [adaptive zero-stock checkpoint](../adaptive-zero-stock-contact-20270101/README.md) (blob a1b06082f4ee8cef9a2bd0eae9b0393c8fa7dd5f), current issue summaries including #506 and #555, and recent commits including c5e1d28d06e884f19d77201e3d293939ea979dde. This is a different ancestral mechanism from the preceding flat-flat stock birth.

## 1. Exact growth inverse grammar for a constant 9 stock

Index folded pairs from the exterior inward. At a source pair with raw reflected sum q in [0,18], let l,k be incoming carries on the low and high sides. Put u=floor((q+l)/10), v=floor((q+k)/10), x=(q+l)%10, y=(q+k)%10. In a genuine growth step the emitted leading extra 1 shifts the high-side output alignment by one pair. If p is the previous high-side output digit, the new folded sum at the current low-side index is p+x. Thus a target run of 9 has exactly the transition

    (l,v,p) --q--> (u,k,y),   p+x=9.

This records the actual two carry boundaries and the one-digit shift. At the outer boundary of a growth clock p=1, l=0, v=1. At the true center of an even-width source the remaining inner carries must be equal (u=k); y is the genuine center of the odd-width output. No padded fake center is used.

Define z=p+l-v. On an edge z'=y+u-k, direct substitution gives

    z+z'=9+11(u-v).

If q != 9, u=v; the same holds for q=9 and equal incoming carries. In these cases z'=9-z exactly. The only remaining case is q=9 and l != k: u=l,v=k, p=y, and the edge is an identity loop at (0,1,0) or (1,0,9). Their respective z values are -1 and 10. Consequently a path starting at any z=a in {1,2,3,4} never enters either exceptional loop, and its z alternates exactly between a and 9-a. These four sectors are disjoint for arbitrary path lengths. This is an algebraic statement for all legal paths, not an inference from finite enumeration.

## 2. Exact two-growth constructive birth

Fix a in {1,2,3,4}. Begin with the source raw prefix [18,a]. At q=18 take l=k=0, u=v=1, x=y=8, so the new first sum is 9 and the next cut is (1,0,8). At q=a take l=1,k=0, u=v=0, x=a+1,y=a, so the new second sum is 9+a and the next cut is (0,0,a).

Append any nonempty path q_1,...,q_L in the above 9-run grammar from (0,0,a) to a cut with equal carry bits and final p=9-a. Every such path has odd L by the z identity. Arbitrarily large odd L are possible: take the alternating raw word (9-a,a) repeated, ending in 9-a, with both carries zero. Nonalternating paths are also admitted by the exact grammar.

Choose a physical even-width source with left digits min(9,q), reflected right digits q-min(9,q), and no center digit. The leading digit is 9 and the source pair a is asymmetric, so the chosen source is nonpalindromic. The given carry path is the actual full addition path by the exterior boundary and equal inner carry conditions. The first original step grows by one and has folded row

    [9,9+a] 9^L, true center 9-a.

It is nonpalindromic (outer digit sum 9 is odd). For the second clock, the low q=9 emits 9 with zero carry, q=9+a emits a-1 with carry 1, and each stock q=9 emits zero with carry 1. The true center emits 9-2a with carry 1; the upper stock also emits zero, then q=9+a emits a, q=9 emits zero, and final carry 1 is appended. Thus the exact second output is

    10a | 0^L | (9-2a) | 0^L | (a-1)9.

The leading 1 and final 9 differ, and the two clocks are genuine width growth, from 2L+4 to 2L+5 to 2L+6. Here concatenation denotes decimal digits, including the digit a-1=0 when a=1. This proves a safe ancestral family with independently selectable carry paths, not just a chosen same-next representative.

For a=1,L=3, one literal example is

    9181800009 -> 18181881828 -> 101000700009.

## 3. Disjoint immediate postbirth contact regimes

Use the adaptive cut formulas in the preceding checkpoint. For odd L>=3 put r=L-1>=2. The birth tuple is h=3, A=100+a, B=10(a-1)+9, m=2, M=9-2a, with symmetric zero reserves r. The true middle is the padded two-digit word 0(9-2a), not a virtual center. The next two clocks use (g,l,b)=(1,0,0) and (0,0,0), respectively; in the second clock the three-digit middle is 0(9-2a)(9-2a), and its sum with its reversal fits in three digits. The cumulative debit is 1. Exact substitution gives the table:

    a | t=1 (A,B,M) | t=2 (A,B,M)
    1 | 1001,0110,077 | 1111,1111,847
    2 | 1012,0220,055 | 1232,2321,605
    3 | 1023,0330,033 | 1353,3531,363
    4 | 1034,0440,011 | 1474,4741,121

At t=1 and t=2 the cap width is 4, middle width 3, reserve r-1. All t=1 caps mismatch their padded reverse. At t=2 the caps synchronize in all four sectors, but the entire numeral is palindrome exactly for a=3,4 because 363 and 121 are palindromes whereas 847 and 605 are not. Thus a=3,4 cannot give Lychrel seeds by this whole two-growth mechanism, irrespective of stock length or choice of ancestral path.

For the singleton L=1 the birth has no common zero reserve at this cut; use literal exact integer addition instead. The two postbirth states for each a are:
    
    1: 100177110 -> 111948111
    2: 101255220 -> 123807321
    3: 102333330 -> 135666531 (palindrome)
    4: 103411440 -> 147525741 (palindrome)

Hence the same exclusion of a=3,4 holds also on the contact face. Sectors a=1,2 survive these four original clocks, but no later indefinite return is established. Merely increasing L or changing the initial inverse path cannot resolve their future dynamics once they coalesce at the same birth output. The previous monotone cap resource theorem still excludes indefinite separated evolution; a genuine contact must change geometry and replenish stock.

## 4. Verification and next decisive obligation

[audit.js](audit.js), commit 356ec86b24069e12476bf7b83e88b2b4794f848e, was executed in the JavaScript runtime before publication: 76 local exact edges, 4,400 physically realized paths, 8,800 original integer transitions, including 3,922 nonalternating paths. Exact source and full output width, true center, and all three states' nonpalindromicity were checked. Independent local Python integer controls checked both subsequent clocks at L=1,3,5 for every sector; the unrestricted postbirth assertions follow from the displayed formulas, not these finite regressions.

No Lean or lake executable was found locally. No Lean theorem, axiom addition, or kernel verification is claimed. Serotine not used. No solution.

Next decisive obligation: follow the surviving a=1,2 sectors through genuine contact; seek an actual time-skew return to a new admissible two-growth predecessor sector with strictly increased stock or a changed cap geometry. The carry potential makes mixed-sector interpolation within a single 9 stock impossible, and sectors 3,4 are ruled out by a uniform actual palindrome, so neither is a valid renewal target. A closed safe family still needs an all-time physical return, not merely this arbitrary-length birth.
