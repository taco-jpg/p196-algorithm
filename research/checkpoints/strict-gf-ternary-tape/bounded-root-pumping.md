# Bounded-root pumping for genuine strict-GF structured bodies

Status: exact paper proof, independently checked on actual integer carry maps, not Lean-kernel verified. Conditional existence criterion, not an unconditional decimal Lychrel witness.

## Statement

Fix an exterior width H. Suppose that for every k there is a genuine finite strict G,F path of k macros, starting at some arbitrarily wide positive decimal integer, with these properties:

1. At every macro start its full symmetric pair-sum word has outer value 17.
2. At every macro start the central interval obtained by removing H cells from each end (when nonempty) is in {4,10,16} and has spatial period dividing 6. The exterior and the body phase may differ among paths and times.
3. The clock is actual decimal growth followed by actual no-growth; all half-steps use their genuine physical carries.

Then a positive finite decimal Lychrel number exists, and it has at most 2H+27 decimal digits. The initial widths of the supplied paths need not be bounded. It is enough to prove arbitrarily long actual paths with a UNIFORMLY bounded exterior; there is no need to construct explicit width-decreasing ancestry of the head.

## Exact deletion covariance

Let a symmetric pair-sum word q of length N have a central region of period dividing 6, all entries different from 9. In an ordinary step, the carry at each cell is binary and is forced by that cell whenever it is not 9. Write d_i=(q_i+c_i) mod 10, c_(i+1)=floor((q_i+c_i)/10), with c_0=0, and append the overflow digit if any. Thus inside the periodic region, except its first cell, both c_i and d_i are periodic with the same period dividing 6.

For an integer r>=0, delete 6r cells immediately on each side of the true centre (when N is even use the 12r central cells; when N is odd retain the centre and delete 6r on each side). Denote this centered deletion by C_r. Require enough surviving periodic cells that both splices and their predecessor cells are strictly inside the periodic region. The deletion keeps a symmetric q with the same odd-centre value, outer entries and canonical realizability. At each splice, the last retained q cell equals the last removed one by periodicity, so the incoming carry at every retained cell is unchanged. The exact produced digit word is consequently the old produced digit word with the same two runs deleted; overflow is unchanged.

In the produced digit word the central periodic block has lost at most the first cell of the old periodic region. Deleting a block of length divisible by its period anywhere within this block produces the same remaining digit word. Thus the deletions may be moved to the symmetric positions relative to the NEW true centre, even if growth changes parity. With the above margins, both choices lie inside the periodic digit block. Pair-summing then commutes with the symmetric deletion. Hence the actual pair-sum step S obeys
    S(C_r(q)) = C_r(S(q))
with the same growth bit. This is an equality of genuine carry-normalized outputs, not a modular argument.

Apply this to a G-start q in {4,10,16} on the periodic body. Its genuine G intermediate pair-sum body, away from its first and last cells, is s(q_(i-1))+s(q_i), where s(q)=q-9[q>=10]. This is periodic with the same period dividing 6 and lies in {2,5,8,11,14}, excluding 9. Consequently the deletion covariance also applies to the subsequent F. So the exact true G,F macro M obeys M(C_r(q))=C_r(M(q)), with both clock bits preserved. A surviving G-start body length of at least 16 gives more than enough room at both splices and for the G intermediate; no assumption of uniform carry category at the boundary is used.

Why use deletion 12, not 6? The finite tape classification also allows transient period 2. Removing 3 from each side of an odd centre can change its phase. Removing 6 from each side works simultaneously for periods 1,2,3. For recurrent period-1/3 bodies a 6-cell total deletion is sufficient.

## Bounded roots

For a k-macro path let N be the initial full digit width. If N<=2H+27, use it without compression. Otherwise select r so that 16 <= N-2H-12r <= 27. At time t the original full width is N+t and the compressed width is N+t-12r, since each genuine macro grows once. Thus the same fixed deletion C_r leaves at least 16 body cells at every macro start. Induction by exact covariance compresses the ENTIRE genuine k-macro path, preserving all actual exterior values and the true centre at every step.

Every compressed start is a physically realizable positive integer: split symmetric pair sums into digits between 0 and 9, use the even true odd-centre half, and choose outer digits 8 and 9 for outer pair 17. Its ordinary successor depends only on q. Moreover the G output has end digits 1 and 7; the subsequent F output returning outer pair 17 has end digits 8 and 9. Thus all ordinary iterates on the compressed path are nonpalindromic, including the initial seed.

There are finitely many positive integers of width <=2H+27. For every k at least one has a safe ordinary path of length 2k. One root must realize arbitrarily large k (otherwise the finite union of their bounded depths would be bounded). Determinism of the ordinary reverse-add map gives that root safety at every time. This is the desired existence implication under the uniform-H hypothesis.

The remaining construction is to prove arbitrarily long genuine strict-GF paths with that uniform exterior-width bound. Merely showing arbitrarily wide formal periodic tape segments, or safe paths whose exterior widths grow with k, does not meet the premise. The six-row/ten-site rigidity result in the sibling checkpoint may establish the periodicity premise in a genuinely closed structured region, but boundary motion still needs control.

## Exact numerical sanity check (executed)

Python 3, fixed RNG seed 964. 30,000 generated cases, 17,600 symmetric physically realizable cases retained; 9,496 of these had genuine GF. For all 17,600 both ordinary steps and both growth bits commuted exactly with centered 12-cell deletion. Random check is supplementary; the proof above is the universal argument.

```python
import random
R=random.Random(964)
def step(q):
    d=[]; c=0
    for s in q:
        x=s+c; d.append(x%10); c=x//10
    if c: d.append(c)
    assert d[-1]>0
    return tuple(a+b for a,b in zip(d,d[::-1])),bool(c)
def cut(q,k=6):
    n=len(q); m=n//2
    if n%2: return q[:m-k]+q[m:m+1]+q[m+k+1:]
    return q[:m-k]+q[m+k:]
P=[(0,),(1,),(2,),(0,1),(0,2),(1,2),
   (0,0,1),(0,0,2),(0,1,1),(1,2,2)]
count=gf=0
for _ in range(30000):
    h=R.randint(1,12); w=R.randint(28,80)
    p=R.choice(P); r=R.randrange(len(p))
    body=tuple((10,4,16)[p[(i+r)%len(p)]] for i in range(w))
    if body!=body[::-1]: continue
    a=(R.choice([17,18]),)+tuple(R.randrange(19) for _ in range(h-1))
    q=a+body+a[::-1]
    q1,g=step(q); c1,cg=step(cut(q))
    assert g==cg and cut(q1)==c1
    q2,g2=step(q1); c2,cg2=step(c1)
    assert g2==cg2 and cut(q2)==c2
    count+=1; gf+=not g2
assert (count,gf)==(17600,9496)
```

No local Lean executable was available. Formalization must establish the exact deletion commutation and finite-root pigeonhole with the repository's original definitions, not replace them by the CA.
