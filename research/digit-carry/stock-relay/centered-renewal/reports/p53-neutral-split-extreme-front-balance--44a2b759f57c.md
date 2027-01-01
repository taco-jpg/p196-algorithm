# P53 neutral split: extreme-front balance and zero-gap embedding

**Research checkpoint, not a Lychrel existence proof or a Lean-checked theorem.** Original decimal reverse-and-add only. The supplied P53NeutralSplitRelay commit 8dcf9fb5be2cb8424b939463e9b9b7a8af4762d5 was not retrievable (GitHub returned 422 on both attempts); the named file was not present at the three attempted paths on main. This result therefore uses the reported split shape conditionally, not the missing C3 bytes or a claim to have replayed that theorem. The phase-1 exterior A is the exact P1 list from SingletonRelayHigh, commit dfc4a1e749e18f5edd24b4a320b95c01ef519a25; B is reverse-complement A as in the reported split. The result below works for **every** intervening C, not a bounded v,w contact scan.

## 1. Exact extreme-front law

Work in folded outer-to-inner pair-sum coordinates. At cut i let l_i be the carry from the low side and h_i the carry leaving the high side. For q_i in 0..18 define
    a_i=(q_i+l_i)%10, l_(i+1)=floor((q_i+l_i)/10),
    b_i=(q_i+h_(i+1))%10, h_i=floor((q_i+h_(i+1))/10).
A flat clock emits y_i=a_i+b_i. A growth clock emits y_i=a_i+b_(i-1), with the actual outer leading digit 1 in place of b_(-1). These are the ordinary normalization equations, not a different map.

Let e=0 or 18, r=e/18, and let i be the first non-e cell following a left extreme stock. Assume at least two e cells at the cut, so their interior carries have stabilized at r. Write x=q_i !=e and b=h_(i+1), h=floor((x+b)/10). On F the cell i-1 emits e+h-r. If h!=r the first non-e moves one place left; otherwise i-1 stays e and cell i emits a non-e value. All earlier cells remain e. On G, i-1 remains e and i emits (x+r)%10+(e+h)%10, which is never e. Thus the left front is fixed on G, and stays or retreats one cell on F, exactly according to h!=r.

The three assertions used here are verified for every x!=e and b=0,1 in the code below (72 cases). They also follow directly by splitting x at 9 and 10. Spatial reflection exchanges a and b; on F it commutes with output, and on G it reverses with one-cell displacement (y^R_i=y_(1-i), in whole-line coordinates). Consequently a right extreme front stays or advances one cell on F, and advances one cell on G, with the same reflected mismatch rule. Neither front of an isolated 18-to-0 wall can move inward. This is a pointwise exact carry law, stronger than its charge modulo 9.

For a wall C, count L and R, respectively, the flat clocks with mismatch at the left and right extreme fronts, measured using the actual carries. While the separating extremes persist, over any interval containing G growth clocks, the left endpoint moves -L and right endpoint +G+R. Its canonical width increases exactly G+L+R. The proof permits an initially sharp interface as well as arbitrary finite C.

## 2. Zero-gap embedding with exact physical clocks

Consider an inner folded tail starting with a positive head q_0, including its true center, preceded by a zero gap of at least two cells. Regard the tail alone as the folded word of a positive finite decimal integer (realize each pair sum by two digits, nonzero outer digit, and the actual center). Let g' be its ordinary growth bit. The low entering carry is 0 because of the zero gap; the high outgoing carry at the tail head is g'. For an exterior clock g=g', the local port is precisely the standalone initial port: F has (l,h)=(0,0); G has (l,h,pending)=(0,1,1), since the immediately preceding high zero column emits 1. Under F no nonzero is emitted into the preceding gap. Under G the preceding cell uses the previous zero's high digit and remains zero. Therefore the inner tail evolves exactly as the standalone original map, with its same true center and no movement of its head coordinate. No assumption about the left wall's internal coefficients is used.

Clock mismatch has an exact observable effect. If the outer clock is F but the standalone tail would G, the zero immediately before the inner head emits 1 (its high carry is 1 and its low carry is 0). A gap cell is thereby lost at the inner side. If outer G but standalone F, the pending high digit at the anchor is 0 rather than 1. The ordinary head transition is not the standalone F transition, and the forced calendar must be recomputed. This provides a precise mechanism to target phase slips rather than assuming independent clocks.

## 3. Application to the reported five-stock split

Let the canonical separated word be A 9^N B 18^H C 0^Z A 9^M B 18^K, with odd center coefficient 18 (actual digit 9). Absorb any boundary copies of 9, 18, 0 into their maximal stock runs. The exact A and B below have a 24-clock return with FFFG repeated six times, odd center 18 again, N -> N+6 and K -> K-3. The same 24-clock trajectory is certified by a self-loop at an interior cut of each stock on every row. One can insert arbitrarily many copies at these cuts: the low/high carries and G pending digit are unchanged across the inserted columns, the emitted stock is the same, and the true terminal is untouched. The same argument applies to the outer head and B using the old high stock as its carry shield, without any requirement on C beyond separation. The inner head has the exact same calendar by zero-gap embedding.

While all stock shields persist for a complete 24-clock lap, in the original fixed outer coordinate the outer B advances 6 cells, the inner A remains fixed, and the right-hand B advances 6. There are 6 G clocks and half-width increases 3. Combining with Section 1 gives the exact canonical resource balance
    N' = N+6, M' = M+6,
    H' = H-6-L,
    Z' = Z-6-R,
    K' = K-3,
    |C'| = |C|+6+L+R.
Here L,R are actual nonnegative counts of flat mismatch events during that lap. The formulas are conditional on remaining in the separated regime throughout, not an assertion that every small stock permits a lap. The full length check is +3 half-width, as required by the six real growth clocks.

In particular H+Z+K decreases by 15+L+R per lap. Even a permutation of the three extreme resource roles cannot produce a regenerative separated macro. C's width strictly increases. This obstruction is uniform in all five stock parameters, independent of C's charge and exact bytes; a successful second relay necessarily uses a genuine contact (erasure/birth of a wall) or breaks the synchronized P53 calendar. It does not exclude such contacts, changes of exterior, or existence.

The 9-stock low carry profile, at phase 1 in this coordinate, is (0,0,1,0,1,0,1,1,0,1,0,1); high carry is its complement. The unique cyclic shift that negates the entire profile is +6 mod12. No shift that preserves FFFG is +6 mod12. Thus simply making one of the same-orientation clones a reflected opposite-orientation P53 copy cannot implement role exchange under the unchanged common calendar. A contact that changes the calendar or the wall species is a necessary search target for this specific symmetry mechanism.

## 4. Standalone exact arithmetic replay

Python 3, no dependencies. No digit-width cap is used for the front law. The finite 24-clock replay is a cut-loop certificate for the two P53 stocks, not finite sampling of the five-stock contact parameters.

```python
from itertools import groupby
A=(1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9)
B=tuple(18-x for x in A[::-1])
def full_step(q,c):
    w=q+(() if c is None else (c,))+q[::-1]
    cs=[0]; D=[]
    for x in w:
        r,d=divmod(x+cs[-1],10);cs.append(r);D.append(d)
    g=cs[-1]
    if g:D.append(g)
    m=len(D)//2
    y=tuple(D[i]+D[-i-1] for i in range(m))
    return y,(2*D[m] if len(D)%2 else None),g,cs,D
def runs(q):
    i=0
    for x,r in groupby(q):
        n=len(list(r));yield n,x,i;i+=n
def check():
    count=0
    for e in (0,18):
        a=e//18
        for x in range(19):
            if x==e:continue
            for b in (0,1):
                h=(x+b)//10
                lo=(x+a)%10;hi=(x+b)%10
                oldhi=(e+h)%10
                assert (((e+a)%10+oldhi)!=e)==(h!=a)
                assert h!=a or lo+hi!=e
                assert lo+oldhi!=e
                count+=1
    assert count==72
    q=A+(9,)*5+B+(18,)*7;c=18
    profile=[];calendar=[]
    for t in range(24):
        w=q+(() if c is None else (c,))+q[::-1]
        y,c2,g,cs,D=full_step(q,c)
        assert g==int(t%4==3)
        assert D!=D[::-1]
        calendar.append(g)
        for x in (9,18):
            n,_,a=max(r for r in runs(q) if r[1]==x)
            assert n>=3
            i=a+n//2
            l,ln=cs[i:i+2]
            h,hn=cs[len(w)-i],cs[len(w)-i-1]
            assert l==ln and h==hn and q[i]==y[i]==x
            if g:assert (q[i-1]+h)%10==(q[i]+hn)%10
            if x==9:
                assert h==1-l
                profile.append(l)
        q,c=y,c2
    assert q==A+(9,)*11+B+(18,)*4 and c==18
    p=(0,0,1,0,1,0,1,1,0,1,0,1)
    assert tuple(profile)==p*2
    assert [s for s in range(12) if all(p[(i+s)%12]==1-p[i] for i in range(12))]==[6]
    print("PASS: 72 front cases; 24 true-center rows and 48 stock loops; unique opposite shift 6")
if __name__=="__main__":check()
```

## Status and next constructive gate

No recurrence has been established. Target the **first contact** using the front laws (not another bounded v,w scan). In particular, at an H contact the combined B+C wall has to generate a new high/zero resource or change its head calendar; at a Z contact the zero-padding mismatch rule gives the exact emitted 1 in the F/intrinsic-G case, making a controllable phase-slip hypothesis testable. The C3 bytes are required to compute the actual mismatch sequence and perform the contact continuation. The published result is a mathematical reduction and exact arithmetic replay only. Local environment has no Lean executable. Serotine registration was rejected due to the occupied-agent limit. No new axiom, changed definition, or Lean proof claim.


## Source recovered and actual second relay

The original hash was a **Git blob**, not a commit. The complete exact P53NeutralSplitRelay Lean source was subsequently retrieved via fetch_blob, SHA 8dcf9fb5be2cb8424b939463e9b9b7a8af4762d5. Its A3/B3 each have length 52 (the earlier P1 representation includes a trailing 9 and its reverse-complement an initial 9, absorbed into the maximal stock). C3 has length 53 and sum 459. The universal front law above is unchanged.

The actual split yields a second neutral release after 182 clocks: fix v=10,w=15 in shape3, use u=24+a,z=27+b,k=49+c. The resulting even target has stocks 18^(75+a),0^(75+b),18^(34+c), intervening walls of lengths 52,150,52, charges 6,0,3. The last wall is exactly reverse-complement of the head. Exact source candidate: P53SecondNeutralRelay.lean, commit 82198e380fabfdbd2859b1dd024739bd15dc1a31 (183 rows, fixed cuts 60,280,406; 549 direct original-integer row checks; not Lean-compiled). The initial H=14,Z=20 are obtained from the variable-time front law at 48 clocks (L=0,R=6,G=12), followed by 134 contact clocks. No regenerative return established.


## Variable-time first and third contacts

For the exact C3, independently evolve the canonical 18-to-0 interface under FFFG, counting flat mismatches L(t),R(t) and growth G(t). At t=24n choose H0=G(t)+L(t)+2 and Z0=G(t)+R(t)+2. The prior front law makes both stocks equal two at the selected contact approach; the B right front advances exactly once per G and never on F in the 24-clock P53 template. For any n for which the initial minima in shape3 are met, the source therefore has v=H0-4,w=Z0-5 and arbitrary remaining nine lengths and terminal reserve large enough for the lap. This is a variable-time construction, not bounded v,w enumeration. Seven full physical checks at t=24,48,96,192,384,768,1536 gave (H0,Z0)=(8,11),(14,20),(26,37),(50,73),(113,145),(257,294),(548,586). At t=48, continued for 134 more clocks, the two nine stocks simultaneously converted through a genuine F with ports matched00 and matched11, producing the exact second release.

The second endpoint is X 18^H Y 0^M Z 18^K (even), with Z=revcomp X exactly, Y length150 charge0. With both internal shields intact, the canonical X and Z retain their reverse-complement relation under the *actual possibly nonperiodic* exterior calendar. Indeed complement of coefficients exchanges carries with their complements and complements each emitted digit; reflection exchanges the two streams and, for G, shifts the emitted reflected word by one. Canonical trimming of homogeneous ends absorbs that one-cell translation. The exterior can be regarded as a zero-padded head by the embedding lemma. This proves the symmetry without assuming a repeating clock. In particular the right endpoint of Z advances exactly once per G and never during F: the corresponding left zero front of X is fixed under both, since the standalone physical F has high carry zero at the true head. The terminal high reserve therefore equals K0-ceil(G/2) while the separated description is valid (even initial parity). For any finite K0, at G=2*K0 the terminal high reserve is zero with an even center. The next G cannot preserve the unmodified reflected cap: its hypothetical terminal ports are (l,h)=(0,1), violating the real even center condition. At odd G, the true center coefficient18 gives next digit8 and exactly the extra pair 17-(head first coefficient mod10), agreeing with the reflected-complement head. Thus one needs a genuine terminal change, not fictitious continued padding.

A distinct third-contact scout, using the exact second relay, selected 24 variable arrival times at which its middle zero stock was about to be exhausted, with original lengths 75 through 394. After each, 600 forced-calendar local clocks in the genuine 18/18 environment yielded no nine run longer than seven. The true-center contact scout selected K0 in {34,40,50,64,80,100,120,160,200} by the 2*K0 actual growth event, then evolved 500 clocks with the actual center and zero-shield alignment; maximal terminal 0/9/18 runs were all at most three. These are only finite scouts, not proofs that a third relay is impossible. The exact arithmetic code is p53_second_neutral_relay_replay.py, commit e2f2668a0f58449cc35b24e66eb53e5e008265f8. A recurrent finite seed is still open; a contact changing the head and rebuilding a variable nine resource remains the constructive target.
