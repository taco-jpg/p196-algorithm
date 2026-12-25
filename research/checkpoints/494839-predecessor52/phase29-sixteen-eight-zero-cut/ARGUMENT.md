# The SAME original28/29 obstruction

Status: complete Lean source with independent source/math/API review PASS. Compilation, official replay 和 endpoint audit remain pending. This records a source derivation, not runtime acceptance.

## Exact statements

Write Q_s for the actual row at index b+s, where b is independently0,80 or160, 和 H_s(d) for the high carry obtained by normalizing the actual suffix Q_s.drop d with its original scalar carry.

The first endpoint assumes original caps, Q_29.take3=[17,16,8] 和 H_29(3)=0. It proves False. It does not exclude the prefix with an arbitrary actual target carry.

The second endpoint assumes only original caps 和 the independent offset. It proves Q_30.take3≠[15,13,17]. This is a direct corollary stronger than requiring an additional phase31 premise to rule out its source30 second13/third17 branch.

## Actual original28 equations

Accepted WidthSix supplies width≥6, hence the genuine source depth4 projection. Accepted HeadDomains fixes the original28 head at9. The accepted prefix projection uses the actual inlet c=H_28(4), with c≤1, 和 retains the SAME source/target rows.

Write Q_28.take4=[9,p,q,r]. Every coefficient is at most18. Original28 has clock1, advance1 和 leftLow1 at each allowed offset. The first retained target coordinate is

```text
(p+1)%10 + (9+(p+(q+(r+c)/10)/10)/10)%10 = 17.
```

The exact copied head lemma gives p=7. The other two retained coordinates become

```text
q%10 + (7+(q+(r+c)/10)/10)%10 = 16,
(r+q/10)%10 + (q+(r+c)/10)%10 = 8.
```

Both (r+c)/10 和 (q+(r+c)/10)/10 are the same bounded quotients from these equations. The first equation leaves q=9 or18; no variable-domain table is introduced.

If q=9, the first equation requires (r+c)/10=0. The second output is then at least9, contradicting8. If q=18, the second equation is

```text
(r+1)%10 + (18+(r+c)/10)%10 = 8.
```

Its quotient1 arm has a high addend9 和 is impossible. The quotient0 arm forces (r+1)%10=0. Since r≤18, this gives r=9, 和 the same quotient0 forces c=0. Thus the exact actual source prefix is [9,7,18,9] 和 H_28(4)=0.

## Complete-edge tail application

Normalizing the actual four-cell prefix [9,7,18,9] from its actual original left inlet1 gives successive outgoing low carries1,0,1,1. Consequently L_28(4)=1. The source fourth coefficient is9.

The proof separately obtains the complete original edgeB at time b+28 directly from capsB, with the real target index b+29. It does not apply a tail theorem to a cropped edge. The accepted moving_nine_tail_impossible endpoint receives

```text
source depth d=4;
Q_28[3]=9;
L_28(4)=1;
H_28(4)=0;
actual target H_29(3)=0;
clock(b+28)=1;
advance(b+28)=1.
```

Its existing propagation to the common physical source endpoint supplies the contradiction. No new suffix induction, scalar exit assumption, or independent inward carry is added.

## Direct original30 corollary

Assume Q_30.take3=[15,13,17]. Accepted HeadDomains fixes Q_29[0]=17. The original29 clock-zero projection of the SAME row triple is [17,a,z] with actual inlet c=H_29(3).

The actual head equation forces (a+(z+c)/10)/10=1. The actual second coordinate is

```text
(a+1)%10 + (a+(z+c)/10)%10 = 13.
```

The exact copied high-one inverse retains the coefficient9/high-carry1 wrap, whose output0 cannot equal13. It therefore gives 13+19=2*a+(z+c)/10. The actual quotient is binary, so a=16 和 (z+c)/10=0.

The third coordinate then becomes

```text
(z+1)%10 + (z+c)%10 = 17.
```

The exact copied high-zero inverse retains z=9,c=0 until its output9 is excluded by17. It gives 17=2*z+c+1, hence z=8,c=0. Therefore Q_29.take3=[17,16,8] 和 actual H_29(3)=0, exactly the preceding theorem's premises.

## Dependencies 和 scope

Five direct imports are accepted: PrefixWindowCaps, HeadDomains, WidthSix, JointPhysical 和 MovingNineTail. Original Spec bytes are pinned separately. Local helper declarations are copied with exact source/hash attribution; no pending copy-origin theorem is imported.

Unknown rows of the three laps are never identified. Each projected depth is bounded by the actual width, each high carry comes from the actual suffix, 和 each low carry comes from the actual prefix. The new endpoints make no global P196 claim 和 do not change an earlier source or frozen gate.
