# Mixed-alphabet ancestry: exact extra flat step, depth-two obstruction, and bounded-root entropy barrier

**Status: PAPER PROOF with independently computed finite carry tables; NOT Lean-verified.** Original decimal reverse-and-add only. No decimal Lychrel seed established. No alternative ancestry of the final phase-5 row is excluded here.

Source: [Recovery962P53PeriodicAncestralAlphabet.lean](Recovery962P53PeriodicAncestralAlphabet.lean), exact Git **blob** 13a851a7415318c4bd68a19ee1a22047559f299f (not a commit SHA). The source's five CompleteSteps are G,F,F,F,G with true odd center sums 10 and 18 at the ends. This note neither modifies that source nor asserts an accepted new Lean endpoint.

## 1. Physical inverse-prefix relation

Write q for the sum of the two original digits at an outside-in pair. The low carry entering is a; the high carry leaving is b. Both are bits. If A and B are the next low entering and high leaving carries, ordinary column arithmetic gives

    A, low = divmod(q+a,10)
    high = q+B-10*b,   B in {0,1},   0 <= high <= 9.

In a flat step F, the next folded output letter is low+high. In a growth step G it is low+p, where p is the previously produced high digit, initially the overflow 1. The next state is (A,B,0) for F or (A,B,high) for G. Initial states are (0,0,0) and (0,1,1), respectively. At the first pair require q>0 (the input is canonical positive), and for F also high>0 (the output did not grow and is canonical). These conditions are necessary for any actual prefix. Before the true center they are exact; no arbitrary terminal condition is used to infer existence.

For two inverse clocks compose these relations in reverse-time order, feeding each enumerated predecessor letter into the next relation. No greedy alias choice is made in an exclusion. Every physical history induces a path in the product relation. Every row-0 word in the pinned grammar starts with

    10,4,6,4,1,7,9,11,2,9,0,9,6,9,17,4,0,3,0,2,1

and has at least 123 pairs, so even after two inverse growth clocks these columns are strictly outside the center.

The exact reachable-state counts after each processed column are:

| Inverse clocks (latest first) | Counts until empty |
|---|---|
| G | 1,2,4,4,0 |
| FG | 2,0 |
| FF | 1,1,1,1,1,1,1,1,1,1,1,3,3,4,3,3,4,4,1,1,0 |

Thus no actual integer having row 0's folded word can have a G predecessor or any two-step positive decimal ancestry (GF and GG are already killed by G). This is independent of all stock lengths, tile types, tile counts, and the center.

## 2. Uniform extra flat predecessor with true center

Nevertheless every row 0 has an actual F predecessor. For F omit the third state component. Let P=(0,1), I=(0,0), T=(1,0). The exact fixed-block reachability table on the phase-0 arrays is:

* ef[0][0]: I -> P, using the canonical first-pair restriction.
* ef[0][1..2], lf[0][0..4], sf[0][0..3]: P -> P for every listed block.
* Every variable stock et[0], lt[0], st[0] is [9]. The F inverse has a P -> P self-loop with predecessor letter 9.
* The fixed tail [10,14,9,2]: P -> T.

Consequently select one path for each fixed block once, and extend every repeated [9] by the identical loop, for arbitrary mixed lists and all parameters. This is a symbolic predecessor selector with constant ports, not a finite-width enumeration.

At the actual odd center the row-0 center coefficient 10 is the digit 5. Set the predecessor center coefficient to 4 (digit 2). Its low entering carry is 1 and high leaving carry is 0, so 4+1-10*0=5, exactly the required center. The selected predecessor starts with q=5 and is therefore canonical-realizable and nonpalindromic. For each pair q one may choose high digit min(9,q), low digit q-min(9,q). The transducer then computes actual reverse-and-add by these column identities; all the chosen pair sums and center are valid. The output is row 0. The pinned five CompleteSteps continue from it, since reverse-and-add depends only on the input pair sums and center. Every row is safe: phase-0 fixed prefix contains 1, phases 1,2,3,4,5 contain odd letters in their fixed prefixes, and an odd pair sum excludes a palindrome. The predecessor itself starts with odd sum 5.

Hence there is a genuine six-clock F,G,F,F,F,G family, with unbounded widths and arbitrary mixed tiles. Every selected predecessor is an actual root (no positive integer can precede it), by Section 1. **Any history that passes through this specific phase-0 folded row has at most one earlier clock.** Other phase-5 backward branches may bypass it. In particular this does not exclude long alternate histories or a Lychrel orbit beginning at one of these roots.

## 3. First-entry root counting: why full positive-entropy inverse coverage cannot work

For a positive d-digit integer with d>=2, a flat step has input outer sum q>=1. The output low digit is q (since no low carry enters the first column and a flat output requires q<=9). Its high digit is q+B>=1. Thus its output outer sum is >=2. A row beginning with outer sum 1 cannot have a same-width predecessor. A phase-5 endpoint has this property (A begins with 1).

Lengths are nondecreasing along every actual orbit. Therefore an orbit from a given finite root visits **at most one** outer-sum-1 endpoint at any fixed digit width, even when one includes an endpoint that is itself the starting root.

Use the verified phase-5 long_shape with two equal-length tile choices:

    L0 = long(0,1,0,0),  L1 = long(1,0,0,0).

Each output tile has length 4*52+7+5+7+8+1=236 pairs. They differ because the first 9 stock has length 7 versus 8, and the subsequent comp(B) begins at 2, not 9. With u=v=0, choose independently m such tiles. The entry and tail contribute 124 pairs, and the center is 18. There are exactly 2^m distinct phase-5 folded words in this subfamily, each at physical digit width 249+472*m. The original CompleteSteps realize an actual endpoint for each; distinct folded words give distinct integers.

For any finite root set R, at most |R| of these endpoints can have an actual backward path to R. This bound does not even assume the path safe, so it also holds for safe paths. For all roots of at most B digits the fraction is at most (10^B-1)/2^m. In particular the union of all mixed long/short tiles cannot itself be a bounded-root inverse cover. The same-width counting issue persists after quotienting all input alias multiplicities: it is a count of distinct actual endpoints, not paths or predecessor decompositions.

This does not prevent choosing one sparse compatible branch per width. It shows that a uniform distribution on the unrestricted independent tile choices cannot concentrate on bounded roots. A viable existential proof must exhibit such a sparse selection (or prove its nonempty intersection with a uniformly bounded root set) and must use alternative histories that avoid the phase-0 obstruction. The selection need not be a fixed local product weight. No such selection is provided here.

For comparison the general width-residence bound is five visits per width: after any flat step the output has low digit q>=1 and high digit >=q; each additional flat step at least doubles the positive low digit. Four flat steps require low digit at least 8 at the fourth; a fifth flat step is impossible. Width-one integers satisfy the same bound directly.

### General projected-language obstruction

Let S be a safe language of actual positive decimal integers such that every member outside a finite root set R has a genuine predecessor in S. Since the actual step strictly increases positive integers, repeatedly selecting predecessors necessarily reaches R. Thus S contains at most 5|R| distinct integers of any given digit width, and at most |R| with outer pair sum 1. The same upper bounds hold on the number of distinct folded words represented by S. Any regular full inverse-cover language is consequently slender (bounded cardinality at each width).

In particular, suppose two repeatable same-port cycles emit noncommuting projected endpoint words U,V, i.e. UV != VU, and either ordering can be inserted with the same physical exterior and center. The blocks UV and VU have identical length but are distinct. Arbitrary binary concatenations of m such blocks give 2^m distinct words at the same physical width. This violates the bound for every fixed R. A candidate regular reverse cover must prune such productive cycles or restrict their multiplicities; retaining all independently insertable noncommuting *projected* cycles cannot suffice. This argument is deliberately about distinct endpoint words, not two paths with the same emitted word, and so is separate from the growth-graph alias-mass obstruction. It does not forbid contextual predecessor selection on a thin sublanguage.

## 4. Exact finite replay

Run the following on the pinned Lean source. The universal conclusion follows by the fixed-block composition and prefix argument above; the finite calculation checks only the stated finite carry tables. JavaScript and Python independent evaluations of the tables agreed. Python also checked physical whole-integer realizations for three sample parameter lists; those samples are not the universal proof.

```python
import json, re, sys

def edges(c,s,z,first=False):
    a,b,p=s
    for q in range(1 if first else 0,19):
        A,l=divmod(q+a,10)
        for B in (0,1):
            h=q+B-10*b
            if not 0<=h<=9 or (c=='F' and first and h==0):
                continue
            if l+(h if c=='F' else p)==z:
                yield (A,B,0 if c=='F' else h),q

def states(w,cs):
    S={tuple((0,0,0) if c=='F' else (0,1,1) for c in cs)}
    def extend(st,z,first,j=0):
        if j==len(cs):
            yield ()
        else:
            for ns,q in edges(cs[j],st[j],z,first):
                for tail in extend(st,q,first,j+1):
                    yield (ns,)+tail
    out=[]
    for i,z in enumerate(w):
        S={u for st in S for u in extend(st,z,i==0)}
        out.append(len(S))
        if not S: break
    return out

def reachable(w,start,first=False):
    S={start}
    for i,z in enumerate(w):
        S={ns for st in S for ns,_ in edges('F',st,z,first and i==0)}
    return S

src=open(sys.argv[1],encoding='utf-8').read()
D={n:json.loads(re.search(
    rf'def {n} \(t i:Nat\):List Nat:=\(\(\((\[.*?\]):List',
    src)[1]) for n in ('ef','et','lf','lt','sf','st')}
assert states(D['ef'][0][0],'G')==[1,2,4,4,0]
assert states(D['ef'][0][0],'FG')==[2,0]
assert states(D['ef'][0][0],'FF')==[
    1,1,1,1,1,1,1,1,1,1,1,3,3,4,3,3,4,4,1,1,0]
P,I,T=(0,1,0),(0,0,0),(1,0,0)
assert ((P,9) in list(edges('F',P,9)))
for n in ('et','lt','st'):
    assert all(w==[9] for w in D[n][0])
for n in ('ef','lf','sf'):
    for j,w in enumerate(D[n][0]):
        first=(n=='ef' and j==0)
        assert P in reachable(w,I if first else P,first)
assert T in reachable([10,14,9,2],P)
assert 4+T[0]-10*T[1]==5
print('PASS: finite prefix exclusions and every symbolic F selector port')
```

Lean 4.19 was not available in this session, so no kernel receipt or axiom audit is asserted. The natural formalization is the 4-state flat relation, 40-state growth relation, sound prefix projection, three literal product exclusions, and the block selector induction. No changes to the original definitions are needed.
