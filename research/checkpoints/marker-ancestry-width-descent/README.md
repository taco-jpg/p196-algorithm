# Marker ancestry: two physical width descents, then a rootless branch

Status: arithmetic proof using original folded carry formulas; not Lean-replayed. No existence claim. Inputs: AlternatingMarkerAliasTile blob 11946875daee1a88984325aed7601496020ed23c, InternalNeutralSharpHeadAlias blob 00f343e2afedc9bc2e166b48d602036ba7646473, original FoldedCarryTransducer/Definitions.lean blob 7742b0b922e0e2de96fa9fba46253f11d211bac2. The new construction does not assume a fixed recurring clock.

Write a word as (ordinary pair sums; center), where center is absent or even. All displayed words are physical: realize each pair q by high digit min(q,9) and low digit q-min(q,9), with middle digit c/2; the first pair is positive. Equal folded words have identical NEXT numerical values, not necessarily identical current values. An odd ordinary pair sum witnesses nonpalindromicity.

## 1. Independent marked ancestry

Let P0,P1,P2,P3,P4 be the five literal phase prefixes in InternalNeutralSharpHeadAlias at zero extra stock. They have 64 ordinary cells each. Their first four clocks are F,F,G,F (P4 is the alternative G source at phase2). The first three prefix walks and their port/center embedding are given in that source. For the additional F from P3, backward high at the cut 0 and forward low 0 give an ordinary F prefix ending at low=high=0. Denote its emitted prefix P5. The additional clock therefore embeds ANY genuine F inner step, retaining its true center.

At the inner head take the following four-cell prefixes in successive phases:

    [2,12,5,9] -> [5,4,12,9] -> [10,9,4,9] -> [1,0,14,14] -> [2,1,9,9]

The first two clocks' exit ports are F01 and F10; at G,F the exit ports are G(0,1,0), F10. Here Fij denotes low=i, high=j; G(i,j,d) additionally records delay d. All four initial states are the original initial states. At the alternative longer F head [1,0,9,9], the exit is F01 and output is also [2,1,9,9].

For arbitrary a,b >= 0, the independent tile is

    13 9^(a+1) 5 9^(b+1)
    6  9^(a+1) 12 9^(b+1)
    14 9^(a+1) 4 9^(b+1)
    4 4 9^a 14 14 9^b
    9^(a+b+4).

Each row maps to the next under the corresponding F,F,G,F exit port above and returns to that exact port. The first F uses carry changes F01 --13--> F10 --9*--> F10 --5--> F01 --9*--> F01. The second F uses F10 --6--> F01 --9*--> F01 --12--> F10 --9*--> F10. The final two clocks are the supplied marker tile. Ordinary 9 also loops at all four ports and emits 9. Hence arbitrary concatenations of marked tiles and individual neutral nines are allowed, without any coupling among their lengths.

For the longer F source, the complete ordinary all-nine preimage language at F01 returning to F01 is
    (9 | 14 14 9* 4 4)*.
Indeed its entire output-9 graph is F00--4-->F01, F01--9-->F01 or --14-->F11, F11--14-->F10, F10--9-->F10 or --4-->F00. This also allows arbitrary gaps between paired markers. Let U be any such word of length L, and X any short-source tile concatenation of length L. (The two choices are completely independent.)

At center c=12 the short source follows centers 12,4,10,none,none; G appends a genuine extra pair 0, then F emits 1 from it. At center c=14 the centers are 14,8,18,none,none; G appends 8 and F emits 17. Thus put z=4c-38 (10 or 18). Let R=(P0 ++ [2,12,5,9] ++ X; c) and B=(P3 ++ [1,0,9,9] ++ U ++ [z]; none). Both are physical and safe at every displayed clock, with an odd pair in each prefix. They satisfy

    fold(T^4(R)) = fold(T(B)) = (P5 ++ [2,1,9,9] ++ 9^L ++ [2*(z-10)+1]; none)
    T^5(R) = T^2(B)
    width(R) = width(B)-1.

Here T is original decimal reverse-add, and the displayed equalities hold for any physical realizations. The last common folded word is also safe (contains 1). The neutral phase4 branch at R's phase2 gives the same folded phase3 by the supplied matched-head alias, since inner head is 10. This is a genuine time advantage: if B has finite first palindrome-hit time h, R has h+3. For L divisible by four, independent choices of the all-nine block or a length-four marker tile give at least 2^(L/4) distinct short folded words of the same width for EVERY B of that length. This is actual width descent, not deletion of symbolic cells at a same-clock cut.

## 2. A second reduction for every even L>=8 and odd L>=13 (c=12)

A further G,F ancestry can be selected by inserting particular markers. Define the 68-cell prefix H:
    10,13,15,13,10,7,9,11,11,18,9,18,6,9,17,13,9,12,9,11,10,10,12,13,11,16,9,9,15,9,0,7,9,15,16,13,15,12,15,18,11,12,11,18,12,18,16,17,17,16,17,16,9,9,9,9,9,4,16,11,16,11,16,11,17,16,14,4.

It has an original G,F product walk whose second output is P0 ++ [2,12,5,9], ending at (G(0,0,4),F10). From that joint port there is the following variable-length suffix, k>=0:

    shorter even source: 0 6 (3 6)^(k+1) 6 8 1 3
    output after GF:     9 13 9^(2k+2) 5 9 9 9

or

    shorter even source: 0 6 (3 6)^(k+1) 6 8 1 14 9 4 8 1 3
    output after GF:     9 13 9^(2k+2) 5 9 9 13 9 9 5 9 9.

Both outputs are in the X grammar (independent tiles and nines). Both terminate at (G(0,0,3),F00). The repeated [3,6] is a genuine joint loop at (G(0,0,6),F01) emitting [9,9]. The even source has matched G terminal, so G creates center 6; F doubles it to 12, preserving the odd width. Thus W=(H ++ either source suffix; none) is one digit shorter than R, and fold(T^2(W))=fold(R). In particular T^7(W)=T^2(B), width(W)=width(B)-2. All intermediate folded rows are safe: W contains 13, its G output begins 1, the R path above has the prefix safety witnesses. For B with a finite hit time, W increases it by five. The two parametric suffixes cover all even lengths >=8 and odd lengths >=13. No bounded simulation or limit center is required for these two descent statements.

## 3. Exact root obstruction, not a recursive existence grammar

Every W in section 2 is a genuine root (no positive decimal numerical predecessor). Its prefix begins [10,13,15,13,10,7,9,11,11,18]. With growth, after output 10 the only possible cut is G(0,1,0), from which output 13 is impossible. With a flat clock the exact surviving carry sequence on successive output cells is
    F00,F01,F11,F10,F01,F11,F10,F00,F01,empty.
Thus the prefix cannot be emitted by either actual clock. Both obstructions are on ordinary cells well before the true center. The root widths are still unbounded. A decreasing numerical-width rank for two steps does not close a finite-root pigeonhole argument; rootlessness alone does not rule out a time-skew alias to another root. To make a full proof, a different alias/grammar must reduce these unbounded root widths or give a uniform finite set of roots supporting unbounded safe times. This note does not assert either.

## Reproducible finite local checks (arithmetic, not Lean)

The following standalone Python fragment checks the actual original transition equations, the prefix/product paths, the variable pumps, the terminal and the root obstruction. Retrieve P0..P4 as decoded characters minus 48 from the cited source. Each state uses (g,l,h,d,started). No external data or solver is needed.

```python
def initial(g): return (g,0,g,1 if g else -1,False)
def edges(s,q):
    g,l,h,d,started=s
    if not 0<=q<=18 or (not started and q==0): return
    for b in (0,1):
        if (q+b)//10==h:
            y=(q+l)%10+(d if g else (q+b)%10)
            yield (g,(q+l)//10,b,(q+b)%10 if g else -1,True),y
def walk(s,word):
    D={(s,())}
    for q in word:
        D={(t,p+(y,)) for r,p in D for t,y in edges(r,q)}
    return D
def joint(s,t,word):
    D={(s,t,())}
    for q in word:
        D={(ss,tt,p+(z,)) for a,b,p in D
           for ss,y in edges(a,q) for tt,z in edges(b,y)}
    return D
F=lambda l,h:(0,l,h,-1,True)
G=lambda l,h,d:(1,l,h,d,True)
assert (G(0,0,4),F(1,0),tuple(P0+[2,12,5,9])) in joint(initial(1),initial(0),H)
assert (G(0,0,6),F(0,1),(9,13)) in joint(G(0,0,4),F(1,0),[0,6])
assert (G(0,0,6),F(0,1),(9,9)) in joint(G(0,0,6),F(0,1),[3,6])
assert (G(0,0,3),F(0,0),(5,9,9,9)) in joint(G(0,0,6),F(0,1),[6,8,1,3])
assert (G(0,0,3),F(0,0),(5,9,9,13,9,9,5,9,9)) in joint(G(0,0,6),F(0,1),[6,8,1,14,9,4,8,1,3])
for g in (0,1):
    S={initial(g)}
    for y in H[:10]:
        S={t for s in S for q in range(19) for t,z in edges(s,q) if y==z}
    assert not S
```

The arithmetic identities were additionally tested on 1000 randomized physical integer realizations of the first reduction, and on both second-reduction suffix species for k=0..4. The finite checks above, concatenation and true-center equations, rather than those samples, justify the uniform parameter claims. No Lean 4.19 executable was available in this session; these new claims are not reported as a kernel PASS. No branch, PR, force push, or modification of existing proof files.
