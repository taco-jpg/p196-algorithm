# Recursive anti suffix: exact defect-free four-phase growth

Status: conditional physical suffix algebra, not an existence proof; no Lean compilation in this runtime. Agent 1086, 2027-01-01. Original decimal reverse-and-add only. No fixed-width cap search or timer is claimed. Main observed f387e61951a1a1b44369f2328e1c0d8448197aff; issue #963 was inaccessible (404). The supplied #963 example is reproduced below.

## Arbitrary-width suffix grammar

Let B=(8,8,10,10), let r=0,1,2,3, and define
S(k,r)[i]=B[(i+r) mod 4] for 0<=i<4k+3+r, k>=2.
These are raw folded mirror digit sums, outside to center, with EVEN actual integer width. An odd state has one genuine center digit d (raw coefficient 2d). The first FFGFFFG trace below sends S(k,r) exactly to S(k,r+1) for r<3, and S(k,3) to S(k+1,0). Each macro has two actual growth steps, so the added folded column accounts for all physical width growth. There is no accumulating prefix defect at this suffix seam. The conditional grammar returns after 28 clocks with four more columns (eight more decimal digits).

The actual boundary conditions are: c = low carry entering suffix, h = high carry leaving suffix, and p = high emitted digit of the immediately preceding exterior column, used only on G. They are NOT independently selectable in a real orbit. The following tables select ports that agree with periodic bulk continuation, including a physically consistent immediately preceding column.

|r|c at seven clocks|h at seven clocks|p at clocks 3,7|odd center digits after clocks 3,4,5,6|
|---|---|---|---|---|
|0|1000101|0111010|4,8|3,7,4,9|
|1|0110101|0111010|6,9|6,2,5,0|
|2|0111010|1000101|5,1|3,7,4,9|
|3|1001010|1000101|3,0|6,2,5,0|

For the same source r=0 and the supplied defect-generating ports c=1001010, p=(0,0), the output is (0,1) followed by the periodic suffix of S(k,1) starting at index 2; one protected column is lost. Changing to the port table above removes both defects and instead gains a protected column.

## Exact arithmetic and all-width induction

For a suffix q of m pairs form the raw column word from low to high:
q ++ ([2*d] if odd else []) ++ reverse(q).
Starting with carry c, normalize each raw x as emitted (x+c)%10 and next carry (x+c)//10. Call the emitted digit word a. For F, fold a; for G, fold a++[p]. This last p is not the leading carry of the entire integer: it is the actual digit emitted by the preceding exterior column, with high inlet h. This formula uses the real center, not a periodic artificial center. The true whole-number head must make F/G happen as specified.

Here is a pumping proof, rather than an inference from finitely many large widths. For the four base rows k=2, at every one of the seven source times take the cut after four folded columns, j=4. Write C for the ordinary carry array of the complete raw suffix and N for its raw length. At cuts j and j+4 the triples
(C[j], C[N-j], a[N-j])
are equal; the third entry is the preceding exterior upper emitted digit at that cut. Hence duplicating q[j:j+4] in the raw folded word (and its reverse in the upper half) preserves both inlet/outlet carries. The F fold duplicates the four output columns. The G fold does so too because the preceding upper emitted digit agrees at the two cuts. The true center and seam p remain unchanged, and the paired inequality witness at index 1 or 2 stays to the left of the cut. Induction inserts the same four-column loop at every time and proves the identity for every k>=2. The exact loop words and port triples are reproduced by the self-contained program below.

Every one of the 28 target rows has an actual unequal mirrored emitted digit pair at folded index 1 or 2 (inside the suffix, before the pumping cut). Thus if the original head and actual exterior supply the repeated ports forever, all positive-time integers are nonpalindromes. Starting at any attained macro endpoint would give a finite positive Lychrel seed. This implication is conditional; the head cannot be omitted.

## One-column extension and precise remaining obstruction

At the four phases choose the preceding actual folded column x with initial values 10,8,8,10, returning to 10. At each clock let b be its actual low inlet; on G let e be the upper emitted digit of its preceding column. The following x trajectories and b/e are exact:

|r|x at source times (7 values)|b bits|e at the two G|
|---|---|---|---|
|0|10,1,3,6,14,8,18|1001010|3,0|
|1|8,17,15,5,12,4,9|1001001|0,8|
|2|8,17,15,12,4,10,0|0100101|7,9|
|3|10,1,3,9,9,9,9|0101010|6,1|

For F, x_next=(x+b)%10+(x+h)%10. For G, x_next=(x+b)%10+e. In either case c=(x+b)//10 and at G p=(x+h)%10. The upper outlet of the preceding column is (x+h)//10. The next exterior column can locally realize b and e because these satisfy the ordinary digit constraints, but no shared exterior trajectory or autonomous head is established by this table.

The displayed preceding column is the periodic continuation, not a new arbitrary-defect reducer. It can be absorbed into a shifted periodic suffix, but recursion of this fact alone cannot create a finite head: for a purely periodic initial row beginning with 8 the head grows at the second F instead of remaining flat. The decisive missing step is a genuine variable-defect boundary language or a finite exterior whose *own* head dynamics produce the complete port cycle. Do not mistake local composability for a global head solution. The user assigned native ownership of bounded head/controller search; this packet does not repeat it.

## Reproducer (Python 3, no dependencies)

```python
B=(8,8,10,10)
clock='FFGFFFG'
rows=[
 ('1000101','0111010',(4,8),(3,7,4,9)),
 ('0110101','0111010',(6,9),(6,2,5,0)),
 ('0111010','1000101',(5,1),(3,7,4,9)),
 ('1001010','1000101',(3,0),(6,2,5,0))]
outer=[
 ([10,1,3,6,14,8,18],'1001010',(3,0),8),
 ([8,17,15,5,12,4,9],'1001001',(0,8),8),
 ([8,17,15,12,4,10,0],'0100101',(7,9),10),
 ([10,1,3,9,9,9,9],'0101010',(6,1),10)]
def norm(q,d,c):
    raw=q+([] if d is None else [2*d])+q[::-1]
    a=[]; C=[c]
    for x in raw:
        t=x+C[-1]; a.append(t%10); C.append(t//10)
    return a,C
def fold(a):
    m=len(a)//2
    return [a[i]+a[~i] for i in range(m)], a[m] if len(a)%2 else None
def S(k,r):
    return [B[(i+r)%4] for i in range(4*k+3+r)]
for r,(cs,hs,ps,centers) in enumerate(rows):
    xs,bs,es,last=outer[r]
    for k in (2,3,9,101):
        q,d=S(k,r),None
        p_it=iter(ps); e_it=iter(es); observed=[]
        for i,t in enumerate(clock):
            c,h,b=int(cs[i]),int(hs[i]),int(bs[i])
            a,C=norm(q,d,c); N=len(a); j=4
            assert C[-1]==h
            assert (C[j],C[N-j],a[N-j])==(C[j+4],C[N-j-4],a[N-j-4])
            x=xs[i]; u=(x+h)%10; v=(x+b)%10
            assert (x+b)//10==c
            if t=='G':
                p=next(p_it); e=next(e_it)
                assert u==p
                # Local feasibility of the next exterior column only.
                assert any((z+bb)//10==b and (z+(x+h)//10)%10==e
                           for z in range(19) for bb in (0,1))
                a=a+[p]; nxt=v+e
            else:
                nxt=v+u
            assert nxt==(xs[i+1] if i<6 else last)
            assert any(a[j]!=a[~j] for j in (1,2))
            q,d=fold(a)
            if d is not None: observed.append(d)
        assert tuple(observed)==centers
        assert d is None and q==S(k+(r==3),(r+1)%4)
# The supplied defect-generating macro is not a periodic suffix return.
for k in (1,2,9,101):
    q,d=S(k,0),None
    for t,c,p in zip(clock,map(int,'1001010'),[None,None,0,None,None,None,0]):
        a,C=norm(q,d,c)
        q,d=fold(a+([p] if t=='G' else []))
    assert d is None and q==[0,1]+S(k,1)[2:]
print('PASS: 112 phase clocks, 28 defect-reference clocks; all-width pumping conditions and local preceding-column arithmetic')
```

Verification scope: exact paper argument and Python checks only, no Lean 4.19 compiler available locally, no formal endpoint or P196 verdict.
