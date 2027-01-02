# Classification of persistent nonzero bi-infinite odd FG bodies

This is a restricted interior-body theorem, not a decimal Lychrel proof and not a general strict FG exclusion.

Assume a bi-infinite array of ordinary folded symbols \(q_i=9+2x_i\), \(x_i\in[-4,4]\), updated by alternating actual no-growth F and growth G local equations. Assume every symbol stays odd on every clock; use physical binary decimal carries on the entire array, and assume ordinary nonzero sites (strict \(q_i\ne9\)) exist on both sides of every finite site whenever there are infinitely many finite runs. No finite head or true center is assumed. For one-sided support the conclusion below is explicitly only for the boundary-free linear evolution, without a head/center injection.

## Exact local reduction
For strict \(x\ne0\), write \(\epsilon=\operatorname{sgn}(x)\in\{-1,1\}\). In an odd-preserving F, incoming low and high carries sum to one, and the strict outward carries are both zero for \(x<0\), both one for \(x>0\). Thus \(x_F=2x-5\epsilon\). At \(x=0\) the opposed tie remains zero.

The next odd-preserving G requires opposed cuts wherever the two source cells meet: their raw sums are odd plus odd, and the sum of the low and high incoming bits at the cut must be odd. Consequently the strict signs of the post-F row alternate in their spatial order, including across any zero run (the ties propagate the two carries). Define \(t=x_F-5\operatorname{sgn}(x_F)\) at nonzero sites and \(t=0\) at zero sites. The exact G equation is \(x'_i=t_i+t_{i-1}\). This holds also at a zero/strict interface: the sign of the strict site's carry fixes the two correction multiples; two zero sites with opposed cut give zero.

Write \(r_i=x_i\bmod5\) from before F, and let \(\rho(r)\in\{-2,-1,0,1,2\}\) be its centered representative. F erases the ambiguity of a signed representative, and \(t_i=2\rho(r_i)\). Hence the boundary-free residue evolution over FG is \(r'_i=2(r_i+r_{i-1})\); nonzero \(t\) magnitudes divided by two are 1 or 2, and its nonzero signs alternate.

The next F requires that the signs of the nonzero \(x'\) in spatial order satisfy \(s_{j+2}=-s_j\). Indeed the low incoming and high incoming carries at each strict site are determined by the neighboring strict signs through any zero gap. At a zero gap those neighboring strict signs must also be opposite. Thus the sign sequence consists of same-sign pairs, changing sign between consecutive pairs, and same-sign pairs must be physically adjacent. In the next post-F \(t'\) sequence the nonzero signs must again alternate. The sign of \(t'\) is the sign of \(x'\) for \(|x'|=2\), and the opposite for \(|x'|=4\).

## Complete finite nonzero runs
Divide the magnitudes in post-F \(t\) by two. In one contiguous nonzero run these are 1/2, with alternating signs. G produces nonzero markers at both ends of the run and at each internal magnitude transition. Internal markers have \(|x'|=2\), sign of the larger magnitude; end markers have \(|x'|=2\) or 4. Only end markers of old magnitude 2 flip sign in forming the next post-F signs.

There can be at most two internal magnitude transitions: any three consecutive internal markers would need both alternating signs (no flips in the next \(t'\)) and the same-sign-pair rule for \(x'\), which is impossible.

The complete runs allowed by both sign constraints are precisely:
- A: constant magnitude 1 or 2 of positive even length. Its two markers are opposite; output start is the second position of a same-sign pair.
- B-right: \(1^p2\) with positive odd \(p\). B-left: \(2\,1^p\) with positive odd \(p\). Their three actual output signs have the same-sign pair at the magnitude-2 endpoint. That endpoint must therefore be a single cell (adjacency condition). The B-right output starts at the second position of a pair, B-left at the first.
- C: \(2\,1^p\,2\) with positive even \(p\). Both endpoint markers must flip to make the next signs alternate; both same-sign endpoint pairs must be adjacent, forcing singleton magnitude-2 end cells. Output starts at the first position of a pair.

Here is the direct check behind the list. With no transition the two end signs must be opposite, so the original run length is even. With one transition the two end signs must be opposite (first and third of three markers). The large-magnitude end marker and the transition marker have the same actual sign and hence must be adjacent; this gives an isolated large end and odd small segment. With two transitions the internal signs cannot be equal, and to obtain alternation after flipping only end markers both ends must be large. The actual sign quartet consists of two like signs followed by their opposites. Adjacency forces both large end segments to be singletons, and total length even forces the inner small segment even. Conversely these patterns satisfy the internal sign and adjacency constraints; boundaries between runs still must be checked.

Let state R mean that the first output marker of a run is the second marker of a same-sign pair; L means the first. A preserves R, B-right goes R to L, B-left goes L to R, and C preserves L. A boundary into R must join a same-sign actual marker pair, so the old gap is exactly one zero and exactly one of the two old endpoint magnitudes is 2 (one flip). A boundary into L joins opposite actual signs, so its old endpoint magnitudes agree.

The new magnitude endpoint groups (in the next post-F tape) are:
- A: two singleton groups of magnitude \(3-a\), where old constant magnitude was \(a\).
- B-left: left \([1,2]\), right singleton 2. B-right: left singleton 2, right \([2,1]\).
- C: left \([1,2]\), right \([2,1]\).
Internal gaps between these groups are respectively length(old A)-1, \(p-1\) for B, and \(p-1\) for C. Between old runs, an old gap of length \(g\) becomes a gap of \(g-1\) between endpoint groups.

### Eliminate short B bridges
A short B-right is \(1,2\), starts in R, and must be preceded by an A of old magnitude 2: B-left ends in magnitude 1, which would violate the differing-endpoint rule at this R boundary. The right singleton group of that preceding A has new magnitude 1 and is separated from its other group by at least one zero. The old R boundary gap is one, so this singleton joins the short B-right output group \([2,2,1]\). The resulting new run starts \([1,2,2,1]\), forbidden by the complete-run list, regardless of an extra continuation at its other end. B-left is the reflected case. Thus a complete short B cannot occur in a bi-infinite all-time admissible tape.

With short B absent, all internal endpoint-group gaps are positive. Every R boundary joins two singleton groups with different magnitudes, producing a complete short B, now impossible. Hence there are no R boundaries, and every complete old run is C (B-left would create an R boundary). Every L boundary joins the pairs \([2,1]\), \([1,2]\) into C if its old gap is one; if its gap is larger, it leaves complete short B groups, impossible. Thus all old gaps are one. The output consists of C runs of length four separated by the old inner gaps \(p-1\). Applying the same gap rule to the output forces \(p-1=1\), i.e. \(p=2\).

Therefore every persistent admissible bi-infinite tape of complete finite runs is the period-five magnitude word \(\mathtt{21120}\) with alternating nonzero signs, up to translation and overall sign.

## Exceptions and exact periodic body
An infinite nonzero run has at most two amplitude transitions by the same internal-marker argument, and so on an infinite wing its alternating magnitudes are constant. The next G vanishes on that wing. Any nonzero one-sided residue tape (including a finite impulse) is impossible for all subsequent boundary-free FG clocks: if its first two coefficients are \(a,b\) with \(a\ne0\) in \(\mathbf F_5\), the corresponding first two at time \(t\) are \(2^ta,2^t(b+ta)\). Choose \(t\bmod4\) to make \(2^ta=2\) and \(t\bmod5\) to make \(b+ta=a\); CRT gives \(0\le t<20\), then the adjacent centered pair \(2,2\) would yield \(x'=8\), outside the allowed range. For a right-bounded tape the same proof applies at the moving right edge. Multiplication by \(1+z\) is injective on one-sided nonzero series. Extinction to the allzero tape is not excluded (e.g. an entire constant-magnitude alternating tape). No assertion is made about finite physical heads injecting residues or actual centers.

For the persistent word \(t=(4,-2,2,-4,0)\), actual cyclic opposed carries give post-F \(q=(7,15,3,11,9)\), then G \(q=(17,13,9,5,1)\). F preserves oddness since the latter has the required strict sign pairs and opposite signs across the zero. The next \(t\) is \((-2,4,0,-4,2)=-t_{i+2}\); translation/sign change preserve the rule, giving an exact period-ten FG macro body. This body is not a full decimal orbit; head and true center remain missing.
