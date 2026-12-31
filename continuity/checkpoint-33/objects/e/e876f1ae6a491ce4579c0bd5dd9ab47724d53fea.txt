# Actual whole-high deletion and the two-sided reset barrier

Status: PAPER PROOF for the structural obstructions below; COMPUTED exact positive physical witness, independently replayed by ordinary decimal integer addition. Not Lean-kernel checked. The original universal no-finite-DFA theorem remains open. No original definition or terminal is changed.

## 1. All-depth two-sided obstruction to reset-anchored deletion

Write the full symmetric coefficient word as q_0,...,q_(L-1), with 0 <= q_i <= 18, and c_0=0, c_(i+1)=floor((q_i+c_i)/10). At a folded cut i its genuine low and reflected carries are (c_i,c_(L-i)). A Low pair is <=9; a High pair is >=10. An odd true center is also a coefficient (twice the central digit).

For any interval of full coefficients, incoming carry 0 and all coefficients Low imply outgoing carry 0, by induction. Consequently:
* c_i=1 implies a High at some folded position <i.
* A genuine opposite reset (1,0)->(0,1) from cut i to i+1 implies c_(i+1)=0 and c_(L-i-1)=1. Thus the inward symmetric interval [i+1,L-i-1) contains a High; symmetry puts one at a folded position strictly after i, possibly the true center.
* Every such reset lies strictly between the first and last High coefficients. A reset-anchored deletion whose deleted interval begins and ends at such resets retains both extreme High coefficients. This remains true after any finite succession of these deletions with exact recomputation of carries, by induction on the number of deletions.

Therefore at every ancestry depth H, no exact splice that merely deletes between such final-row resets can produce an all-Low word. If the retained head is positive Low, it also cannot produce the original exceptional Bad branch, which requires head 11 and coefficients in {0,11}. A prefix-only replacement cannot finish the job if it leaves the entire original inward block of an opposite reset. This statement applies to literal final-row deletions; it does not exclude splices that change the final output rather than simply retaining those two sides.

## 2. Actual whole-high physical deletion (not a DFA equality claim)

Use the seed n_0=196 and n_(t+1)=n_t+rev10(n_t). At age 10206, take fixed exterior cuts i=1, j=2111, both genuine interior cuts. For h=0,...,6 the complete physical state (overflow, low, reflected, delay, started) agrees at both cuts. The common quadruples (using delay -1 in F) are:

| age | common physical quadruple |
|---:|---|
|10206|(1,1,0,4)|
|10207|(0,0,0,-1)|
|10208|(1,1,1,1)|
|10209|(0,0,0,-1)|
|10210|(0,0,1,-1)|
|10211|(0,0,0,-1)|
|10212|(1,1,1,1)|

Both started flags are true. Delete source pairs in the half-open interval [1,2111), preserving the actual terminal. Every successive physical row through age 10213 is exactly the corresponding original row with the same interval deleted. The original transducer emits one pair per ordinary input pair; matching each old port preserves the remainder including the terminal extras in growth steps.

|h|folded pairs of splice|true center coefficient|
|--:|--|--|
|0|14,2,13,4,0,17,2,18|8|
|1|5,7,6,8,4,8,10,11,17|none|
|2|10,14,12,16,8,17,1,4,16|none|
|3|1,6,8,10,15,16,9,5,11|14|
|4|2,12,17,1,12,13,9,12,3|10|
|5|5,5,15,4,5,8,0,5,8|0|
|6|10,11,10,9,10,16,0,10,16|0|
|7|1,3,3,1,1,8,7,1,8,7|none|

At age 10213 the original first and last High pair indices (zero based) are 1 and 2105. Thus the deletion covers every High. The final cut profiles no longer agree: (0,0,1,-1) and (0,0,0,-1). In particular both low bits happen to be 0; a monitor of low carry alone would miss the distinction in whether a High has occurred in the prefix.

A positive realization of the source is 92940929490800405. Its seventh iterate is 11210161161701710120, whose next iterate is the palindrome 13311871877817811331. This is a genuine depth-seven physical splice. It does not assert that the source word of the splice is accepted by an arbitrary candidate DFA.

For any original Closed/Safe DFA accepting the seed, the states after the two actual source prefixes at age 10206 must differ: otherwise deleting the loop preserves source acceptance, and seven steps of Closed force acceptance of the actual all-Low Bad output. This is one exact state-conflict edge, not an all-N result.

## 3. Fixed-depth monitor obstruction (every finite H)

Use the original folded transducer in lean/P196/FoldedCarryTransducer/Definitions.lean and Path.lean. The state is (overflow, low, high, delay, started). At most 46 states occur on ordinary prefixes: two initial states and at most 4 F and 40 G started states. Each ordinary transition emits exactly one ordinary output pair. The true center is not read in this prefix calculation.

For each fixed H >= 0, build a nondeterministic finite prefix monitor by composing H copies of that exact transducer. All combinations of their legitimate initial states are allowed. After feeding each output to the next copy, update a final carry bit c via the ordinary carry recurrence and a flag z recording whether a final output pair >=10 has been emitted. The nondeterministic states consist of the H transducer states and these two bits. Determinization tracks a subset of a set of size at most 4*46^H, hence there is a DFA with at most 2^(4*46^H) states (no claim this bound is sharp).

For a fixed source prefix and a fixed tuple of old endpoint states, there is at most one ordinary output prefix at each layer. Proof: the overflow is fixed by the endpoint; the low carries are determined left-to-right from 0; the reflected carries are determined right-to-left from the endpoint reflected carry by e_i=floor((q_i+e_(i+1))/10); the pending digit and output are then determined by the literal formulas. Induct over the H layers. Therefore the determinized state, conditional on the specified old port tuple, determines both final c and z.

Given a candidate original Closed/Safe DFA M, refine its pair transitions with this monitor and retain exactly M's original terminal acceptance by projection. The recognized language is unchanged, so Closed, Safe and seed acceptance are unchanged. Equality of refined source-prefix states and equality of all old port tuples now imply equality of the final prefix High flag (and final low carry). Thus a fixed-H whole-high deletion or cross-age stationary-prefix replacement cannot force a state collision between a Low donor prefix and a High recipient prefix. This also applies to any finite range of depths by taking a product of the finitely many monitors. The construction requires no assumption on the actual caps. It does not provide a single finite monitor for unbounded H.

## 4. All-depth obstruction to bounded stationary donor caps

For any K, refine an arbitrary hypothetical M with a finite monitor remembering the exact source prefix up to length K, and a single overflow state for longer prefixes. It has at most 1+sum_(r=0)^K 19^r states. Again preserve M's terminal acceptance exactly.

Suppose a proposed exterior-prefix donor has source length <=K, and is required to have the same refined DFA state and complete old physical port tuple as an actual recipient prefix. State equality forces the source prefixes to be literally equal. The prefix uniqueness argument in section 3 applies for *any* H, regardless of its size, and forces the same final emitted prefix. Thus the donor cannot be all Low while the recipient prefix has a High. A bounded source-cap replacement route cannot prove the universal all-N statement even with unbounded temporal depth. Unbounded donor prefix length as well as unbounded depth is necessary for this stationary-cut version of the route.

## 5. Exact remaining all-N condition

Define a conflict graph on genuine actual source prefixes. Connect two prefixes when a stationary-cut cross-age splice with matched old physical histories, retaining the genuine recipient suffix/terminal, produces a whole Bad word after a finite number of literal transitions. All vertices must be prefixes of actual orbit words; the physical splice itself need not be on that orbit. Every hypothetical original Closed/Safe DFA accepting the seed maps vertices to its states as a proper coloring: equal states let the donor prefix replace the recipient prefix and preserve acceptance, then Closed and Safe contradict the physical Bad output.

Unbounded chromatic number of this graph would finish the original theorem. More generally, failure of every finite-index right congruence to separate its conflict edges is the exact universal collision condition for this family. The single computed edge in section 2 does not establish either condition. No uniform upper bound on donor lengths, no uniform monitor over unbounded H, and no unbounded-chromatic witness family are proved here.

## 6. Independent exact integer replay

Run with Python 3.11+ (ordinary decimal big integers; no Lean verification or native_decide claim).

```python
import sys
sys.set_int_max_str_digits(0)

def step(n):
    return n + int(str(n)[::-1])

def fold(n):
    d = list(map(int, str(n)[::-1]))
    m = len(d)//2
    return tuple(d[k]+d[-1-k] for k in range(m)), 2*d[m] if len(d)%2 else None

def profile(n, k):
    d = list(map(int, str(n)[::-1]))
    L = len(d)
    q = [d[i]+d[-1-i] for i in range(L)]
    c, a = [0], []
    for x in q:
        v = x+c[-1]
        a.append(v%10)
        c.append(v//10)
    g = c[-1]
    return g, c[k], c[L-k], (1 if k==0 else a[L-k]) if g else -1, k>0

n, rows = 196, {}
for t in range(10214):
    if t>=10206:
        rows[t] = n
    if t<10213:
        n = step(n)

i,j = 1,2111
v = 92940929490800405
for h in range(8):
    t = 10206+h
    if h<7:
        assert profile(rows[t],i)==profile(rows[t],j)
    p,z = fold(rows[t])
    assert fold(v)==(p[:i]+p[j:],z)
    if h==7:
        assert z is None and all(x<=9 for x in fold(v)[0])
        assert v==11210161161701710120
    v = step(v)
assert v==13311871877817811331 and str(v)==str(v)[::-1]
```

No alteration to original DFA, Closed, Safe, seed or terminal semantics is used.
