# Mixed 0/9/18 contact packet with two genuine growth clocks (2027-01-02)

Status: unrestricted paper certificate, executed independent Python controls; no all-time invariant, no new Lean kernel run. Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), centered-nine-high-packet-ancestry-20270102/README.md (fffa9475f09f54597e77deaeaf22fb13f64eb8b5), centered-nine-immediate-return-obstruction-20270102/README.md, original lean/P196/Foundations/LychrelDigitSums.lean. Reviewed recent commits through 9094b95f9c70294ab1ae8d274ed18693da2a23c3, including a26928653da04cc7c948200391d6d1d3fad25597. Public search did not find this repository; connector access succeeded. Repository-wide novelty not claimed.

## Exact mixed-packet theorem

For every natural u, a canonical positive source executes FFFFGFGF (F = no width growth, G = genuine width growth), reaching the literal numeral

    902 9^(18+44u) 308.

All nine states are nonpalindromic. The six-clock ancestor of the final numeral (after the first four F clocks and the first G,F) is more precisely the precontact N at clock 6: N has six safe preceding transitions, compared to the previous homogeneous high packet's maximum three. Its folded row is [17,11,9,18,0,(18,0)^(11u+3)] with actual center 9. This is a mixed switching construction, not homogeneous alternating 0/9 or 9/18. (The final numeral is two clocks after N.) The earliest source has no positive predecessor; this particular relay is not an all-time renewal.

## Physical certificate

Each column below gives seven folded symbols for rows N,P,E0,E1,E2,E3,E4, in that order. Read the columns as HEAD, LOOP repeated u times, TAIL. E4 is the source. E0..E4 have even width, P has true center4, N has true center9. Canonically realize a raw row q by choosing left min(q,9), right q-min(q,9), with the given center.

```python
head=[(17,8,17,8,4,2,1),(11,15,7,13,6,3,1),(9,14,7,13,16,8,14),(18,8,1,0,9,4,1),(0,10,18,9,14,17,18)]
loop=[(18,8,9,4,1,0,9),(0,10,0,10,15,7,13),(18,8,8,3,1,10,4),(0,10,2,11,5,12,16),(18,8,6,2,11,5,2),(0,10,4,12,5,2,1),(18,8,4,1,10,15,7),(0,10,6,13,16,7,13),(18,8,11,5,2,11,15),(0,10,17,8,4,1,0),(18,8,0,10,5,12,6),(0,10,9,9,4,11,5),(18,8,18,8,14,16,18),(0,10,1,10,4,11,5),(18,8,7,13,16,17,8),(0,10,3,1,10,14,17),(18,8,5,2,0,9,4),(0,10,14,17,18,18,9),(18,8,12,5,12,15,7),(0,10,16,18,8,13,16),(18,8,1,0,10,14,16),(0,10,18,9,9,14,16)]
tail=[(18,8,9,4,1,0,9),(0,10,0,10,15,7,13),(18,8,8,3,1,10,4),(0,10,2,11,5,12,16),(18,8,15,7,13,6,2),(0,10,4,2,10,5,12)]
```

The outer-to-inner inverse flat cut (l,h), with source raw q and output raw w, changes to ((q+l)//10,b) when (q+b)//10=h and (q+l)%10+(q+b)%10=w. Growth cut (l,h,z) instead requires z+(q+l)%10=w and changes to ((q+l)//10,b,(q+b)%10). Initial growth cut (0,1,1) incorporates the actual leading 1. Each b is binary. These equations are precisely physical decimal column addition, including the shifted pairing after growth.

Track the product state consisting of N<-P flat cut, P<-E0 growth cut, then the four E-row flat cuts. Start is ((0,0),(0,1,1),((0,0),)*4). Direct local substitution verifies HEAD reaches A=((1,0),(1,0,8),((0,0),(1,0),(1,0),(1,1))); LOOP returns A to itself; TAIL reaches B=((1,0),(0,0,4),((0,0),(1,1),(0,0),(1,1))). Hence induction on u proves every cut chain. N center9 is emitted from P center4 at cut10; growth center4 equals the pending high digit at equal low/high carries; all four even cuts meet with equal carries. Thus this is an exact arbitrary-rank physical chain E4->E3->E2->E1->E0->P->N.

For N->W, reverse the center-outward contact equation: (l,h,z) -> (a,(q+h)//10,(q+a)%10) with (q+a)//10=l, emitting z+(q+h)%10. Beginning on the outside of the packet at (1,1,0), reading HEAD after its first two columns backwards in the contact relation reaches C=(0,1,8); LOOP and TAIL both preserve C in this outside-to-inside inverse traversal. These three checks certify an arbitrary number of 9 labels. Actual N center9 with low carry0 produces C, and outside raw11 then raw17 emit 2 and 10, ending at (0,1,7); the leading growth digit1 pairs with units7 to give outer raw8. Consequently W has true even row [8,10,2,9^(9+22u)]. Its next exact flat step emits 902 9^(18+44u) 308.

Safety: E4 canonical leading digit1 and units0 differ. Each source of an F clock has a raw >=10, already in HEAD (for W, raw10), hence each flat output is nonpalindromic by the existing exact flat carry criterion. E0->P and N->W both start their output with1 and end with7. No finite scan is used for this safety proof.

## Exact ancestry obstruction

The earliest row E4 begins [1,1,14]. A flat predecessor of an outer raw1 must have raw0, which cannot be the outer pair of any positive numeral. For growth, apply the outside-to-inside inverse growth equation, requiring q>0 on the first column. After first raw1, possible cuts are (1,0,0),(1,1,1); after second raw1 they are (0,0,0),(1,1,0),(0,1,1). From none can raw14 be emitted on the third column. This prefix obstruction applies to any realization of E4 and every u. Thus this particular family cannot occur as a late-orbit renewal despite having six preceding safe clocks before contact. It does not exclude other mixed packets.

## Reproducible exact audit

Run the Python below after the head/loop/tail assignments above. Executed local result: PASS exact prefix/loop/tail inverse carry and contact certificates; 328 original integer transitions; source ancestry obstruction. The finite local state checks certify unrestricted repetition; the literal integer tests are separate controls.

```python
from itertools import product
def f(s,w,q):
 l,h=s
 return {((q+l)//10,b) for b in (0,1) if (q+b)//10==h and (q+l)%10+(q+b)%10==w}
def g(s,w,q):
 l,h,z=s
 return {((q+l)//10,b,(q+b)%10) for b in (0,1) if (q+b)//10==h and z+(q+l)%10==w}
def contact(s,q):
 return {(l,h,z) for l,h,z in product(range(2),range(2),range(10)) for a in (0,1) if (q+a)//10==l and z+(q+h)%10==9 and (a,(q+h)//10,(q+a)%10)==s}
start=((0,0),(0,1,1),((0,0),)*4)
def inv(states,cols):
 for col in cols:
  n,p,e0,e1,e2,e3,e4=col
  states={(ff,gg,ee) for fs,gs,es in states for ff in f(fs,n,p) for gg in g(gs,p,e0) for ee in product(*(f(es[i],col[2+i],col[3+i]) for i in range(4)))}
 return states
A=((1,0),(1,0,8),((0,0),(1,0),(1,0),(1,1)))
B=((1,0),(0,0,4),((0,0),(1,1),(0,0),(1,1)))
assert A in inv({start},head)
assert A in inv({A},loop)
assert B in inv({A},tail)
assert (2*4+B[0][0])%10==9 and (2*4+B[0][0])//10==B[0][1]
assert B[1][0]==B[1][1] and B[1][2]==4 and all(l==h for l,h in B[2])
C=(0,1,8)
def cwalk(states,cols):
 for col in cols: states={t for s in states for t in contact(s,col[0])}
 return states
assert C in cwalk({(1,1,0)},head[2:])
assert C in cwalk({C},loop)
assert C in cwalk({C},tail)
def out(s,q,a):
 l,h,z=s; assert (q+a)//10==l
 return z+(q+h)%10,(a,(q+h)//10,(q+a)%10)
assert out((1,1,0),11,1)==(2,(1,1,2))
assert out((1,1,2),17,0)==(10,(0,1,7))
assert {q for q in range(19) if f((0,0),1,q)}=={0}
s={(0,1,1)}
for i,w in enumerate([1,1,14]):s={t for u in s for q in range(1 if i==0 else 0,19) for t in g(u,w,q)}
assert not s
def realize(row,c=None):
 return int(''.join(str(min(q,9)) for q in row)+('' if c is None else str(c))+''.join(str(q-min(q,9)) for q in row[::-1]))
def step(n):return n+int(str(n)[::-1])
def fold(n):
 d=list(map(int,str(n)));m=len(d)//2
 return [d[i]+d[-1-i] for i in range(m)],d[m] if len(d)%2 else None
for u in range(41):
 cols=head+loop*u+tail
 rows=list(map(list,zip(*cols)))
 n=realize(rows[6]);assert str(n)!=str(n)[::-1]
 calendar=''
 expected=[(rows[i],None) for i in (5,4,3,2)]+[(rows[1],4),(rows[0],9),([8,10,2]+[9]*(9+22*u),None)]
 for r,c in expected:
  m=step(n);calendar+='G' if len(str(m))>len(str(n)) else 'F';n=m
  assert fold(n)==(r,c) and str(n)!=str(n)[::-1]
 m=step(n);calendar+='G' if len(str(m))>len(str(n)) else 'F'
 assert calendar=='FFFFGFGF'
 assert str(m)=='902'+'9'*(18+44*u)+'308' and str(m)!=str(m)[::-1]
print('PASS exact prefix/loop/tail inverse carry and contact certificates; 328 original integer transitions; source ancestry obstruction')
```

Lean/lake unavailable locally; no new kernel result claimed. No change to reverse10, step, orbit, IsLychrel or DecimalLychrelExistence. Serotine not used to avoid displacing other agents.

Next decisive obligation: retain mixed packet switching but enforce *forward* return to a physical reachable region, or require another growth ancestry with exact true center instead of extending only flat chains. The newly exhibited phase switch admits an actual older growth, unlike the homogeneous high packet; however the selected earliest row is blocked. Spatial repetition alone cannot supply temporal closure. DecimalLychrelExistence remains unproved.
