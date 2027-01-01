# Phase-shifted wave contact: four independent species conversions

**PAPER PROOF by exact finite port-loop certificate, independently checked with Python integer reversal. Not Lean-verified; no all-time seed.** Original decimal operation only. This is a new variable-species transfer, not a replay of the P34/Q20 fixed-body phase trials.

Let q be the outer-to-inner folded pair sums and z the optional true middle digit. Put B=(2,9,16,7,9,11), C=(3,9,15,8,9,10); let rot be left rotation. For arbitrary independent integers a,b,c,d >= 12 start with the actual even folded word
    [11] B^a C^b rot(B,2)^c rot(B,4)^d.
A positive decimal realization uses min(q_i,9) on the high side and max(q_i-9,0) on the low side. The following 18 genuine clocks apply to every member:
    GFFF GFGFGFGFGFFGFG
i.e. exact bits 100010101010100101 (1=G). All 19 rows contain an odd coefficient, so none is a palindrome.

At time 17 there are four independently pumpable six-pair blocks in that order: 9^6, (9,14,4)^2, 9^6, 9^6. Their genuine carry cuts respectively have (low,high)=(0,0),(0,1),(1,0),(1,1). The final G turns these into 18^6, (14,4,9)^2, 9^6, 0^6. In particular a new robust p3 high/odd witness species is born in the second stock while the other three simultaneously separate into both extreme and neutral species. This is an actual arbitrary-width four-stock transfer with true finite head and center, not a local circular computation. The final folded width is 1+6(a+b+c+d)+4, even (eight growth clocks). Each surplus unit of a,b,c,d inserts exactly six pairs of the corresponding final species. The base a=b=c=d=12 has final width 293.

## Exact weighted-cut identity

At cut i let l_i be the incoming low carry, r_i the outgoing high carry (the high carry entering pair i from the center is r_{i+1}), and p_i the preceding emitted high digit v_{i-1}, with p_0=1. Define u_i=(q_i+l_i) mod 10, v_i=(q_i+r_{i+1}) mod 10. Carries are l_{i+1}=floor((q_i+l_i)/10), r_i=floor((q_i+r_{i+1})/10). The actual head has l_0=0,r_0=g, with g the true growth bit. The even center has r_m=l_m, odd center r_m=floor((2z+l_m)/10), w=(2z+l_m) mod 10.

For any interval [i,j) of existing pairs the emitted sum E obeys
    E = 2 sum(q[i:j]) - 9 sum_{k=i}^{j-1}(l_{k+1}+r_k)
        + chi_g(i) - chi_g(j),
    chi_g(i)=l_i-r_i+g p_i.
Proof: sum the two digit equations, telescope the carries, and note that G replaces v_k by v_{k-1} (p_0=1). Thus the head charge is exactly zero in both modes, not an adjustable parameter. At an even center F has zero charge; G adds the actual emitted center p_m. At an odd center F emits w and G appends the actual pair w+p_m. No free terminal carry or pad. For a moving cut, include the signed sum of coefficients crossing the cut, rather than asserting stationary charge. Over T clocks multiply each carry debit and net cut flux at t by 2^(T-1-t). This identity is necessary, not sufficient, for a contact regeneration.

The matched port loops have zero cut flux. At time 17 the three 9^6 stocks have S=54 and carry totals 0,6,12 respectively; their next mass is 108,54,0. Thus the conversion is explained by actual carry flux. C independently collapses from p6 to a p3 species under the same chronology, with mass54.

## Arbitrary-width proof

The executable finite certificate below uses one actual integer at the base multiplicities. At each of 18 steps, the four disjoint length-six intervals beginning at indices 31,103,175,247 have identical port triples (l_i,r_i,p_i) at both ends. The input interval therefore forms a closed walk of the exact two-direction carry equations with the growth pending digit. Inserting any number of copies at that cut preserves the carry equations outside the interval, the exact head and actual terminal, and emits the identical repeated six-letter output. This follows by concatenating the same local equations; the resulting solution is the actual ordinary carry assignment by forward uniqueness of the low stream and backward uniqueness from the true center of the high stream. Extra pairs do not change the parity. For F the pending digit is irrelevant but also matches. For G the cut includes it, so no one-cell alignment assumption is missing. The G terminal is handled explicitly below. Induction on the 18 clocks gives the result for every independent a,b,c,d, because the inserted output is again inserted at the same exterior-relative cut (later cut indices shift by the preceding inserted lengths). The 19 base rows have odd pair sums and those coefficients remain present under insertion. The finite computation checks the exact premises of this induction; this is not extrapolation from testing a finite set of widths.

```python
B=(2,9,16,7,9,11); C=(3,9,15,8,9,10)
rot=lambda b,k:b[k:]+b[:k]
M=(B,C,rot(B,2),rot(B,4)); I=(31,103,175,247)
q=(11,)+sum((b*12 for b in M),()); z=None
s=''.join(str(min(x,9)) for x in q)+''.join(str(max(x-9,0)) for x in q[::-1]); n=int(s)
clock='100010101010100101'
def fold(n):
 s=str(n);m=len(s)//2
 return tuple(int(s[i])+int(s[-i-1]) for i in range(m)), int(s[m]) if len(s)%2 else None
for t,g in enumerate(clock):
 g=int(g);m=len(q); l=[0]*(m+1); r=[0]*(m+1)
 for i,x in enumerate(q):l[i+1]=(x+l[i])//10
 r[m]=l[m] if z is None else (2*z+l[m])//10
 w=None if z is None else (2*z+l[m])%10
 for i in range(m-1,-1,-1):r[i]=(q[i]+r[i+1])//10
 u=[(x+l[i])%10 for i,x in enumerate(q)];v=[(x+r[i+1])%10 for i,x in enumerate(q)];p=[1]+v
 assert r[0]==g and fold(n)==(q,z) and any(x%2 for x in q) and n!=int(str(n)[::-1])
 e=tuple(u[i]+(p[i] if g else v[i]) for i in range(m))
 for i in I:
  j=i+6
  assert (l[i],r[i],p[i])==(l[j],r[j],p[j])
  assert sum(e[i:j])==2*sum(q[i:j])-9*(sum(l[i+1:j+1])+sum(r[i:j]))
 if t==17:
  assert [q[i:i+6] for i in I]==[(9,)*6,(9,14,4)*2,(9,)*6,(9,)*6]
  assert [(l[i],r[i]) for i in I]==[(0,0),(0,1),(1,0),(1,1)]
 if not g:q,z=e,w
 elif z is None:q,z=e,v[-1]
 else:q,z=e+(w+v[-1],),None
 n+=int(str(n)[::-1])
assert fold(n)==(q,z) and any(x%2 for x in q) and n!=int(str(n)[::-1])
assert [q[i:i+6] for i in I]==[(18,)*6,(14,4,9)*2,(9,)*6,(0,)*6]
assert z is None and len(q)==293
print('PASS: 72 port loops, 19 actual safe rows, four independent stocks')
```

Actual Python receipt: PASS: 72 port loops, 19 actual safe rows, four independent stocks. The exact bits string is authoritative. Lean 4.19.0 and official kernel replay are not available in this environment; this note is not an activated formal theorem.

## Remaining regeneration gate

This transfer proves that fixing the periodic stock species through all contacts is unnecessarily restrictive. It does not give a return map. In particular, a fixed-clock inverse return to the starting four periodic stocks for arbitrary a,d is impossible: the interior of an extreme 0/18 run survives each F after deleting at most one pair at each edge and each G after deleting at most one exterior-side pair. A fixed T leaves a growing contiguous extreme run, whereas the starting motifs contain no 0/18. Any renewal must retain the extremes, consume them with a variable-time contact, or return to a different geometry that includes them. The new p3 stock is a candidate safety resource, not by itself an all-time proof. No claim that DecimalLychrelExistence is established.
