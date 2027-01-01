# Exact P29 physical core lifting and finite first-return criterion

2026-12-31. PAPER PROOF + exact small arithmetic checks; NOT a newly kernel-checked theorem or a Lychrel existence proof. No small-core enumeration is repeated. Sources: [actual P29NeutralOddRelay](../centered-stock-relay/P29NeutralOddRelay.lean), blob 825dd6e6109a599758e75a52b43ffb4427d60883; [P11WireNoGo](../../../lean/P196/MovingWall/P11WireNoGo.lean), blob a2675b8f19d60890bddebda61755b176ba5493f3; [NineWireCore](../../../lean/P196/MovingWall/NineWireCore.lean); [original transducer](../../../lean/P196/FoldedCarryTransducer/Definitions.lean); [prior terminal census](README.md).

## Exact head and port match

Pad actual phase-zero A0 by two nine pairs to Q0 of width 31. For each phase scan Q low-to-high from carry zero to produce L and low outlet e; scan in reverse from high inlet 1-e to produce B (in original order) and actual outer carry g. Emit L+B on F or L+(1::B.dropLast) on G. The last high digit is 9e. Exact reproduction, only eleven head scans:

```python
A0=[1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4]
Q0=A0+[9,9]
G=[0,0,0,0,1,1,1,0,0,0,1]
E=[0,0,1,1,1,0,1,0,0,1,1]
def scan(q,c):
    out=[]
    for x in q:
        c,y=divmod(x+c,10)
        out.append(y)
    return out,c
Q=Q0[:]
for g,e in zip(G,E):
    assert len(Q)==31 and Q[-2:]==[9,9]
    assert 0<Q[0]<=18 and all(0<=x<=18 for x in Q)
    assert any(x%2 for x in Q)
    L,l=scan(Q,0)
    B,h=scan(Q[::-1],1-e); B.reverse()
    assert l==e and h==g and B[-1]==9*e
    Q=[x+y for x,y in zip(L,B if g==0 else [1]+B[:-1])]
assert Q==Q0
```

Trimmed cap lengths are 29,25,25,25,25,26,27,28,28,28,28; heads 1,2,4,9,18,9,10,1,2,5,10. Thus G=00001110001 and E=00111010011 with the SAME phase origin as P11WireNoGo. The eleventh cap is literally Q0. Positive heads and odd ordinary pair witnesses hold throughout.

## Exact core normalization and physical lifting

At the first non-nine ordinary pair after this padded cap, let q be the remaining outside-to-inside ordinary-pair sums (0..18, no leading nine) and c the optional even doubled central digit (0..18). Set r=len(q), p=1 iff c present, m=2r+p. The full low-to-high raw core is q ++ [c if present] ++ reverse(q). Its radix value S equals U+rev_m(U) for ANY padded m-digit realization U of the core. Padded reversal here is a substring operation, not a changed whole-number definition.

At phase t with e=E[t], g=G[t], the exact core gate and update are:

    floor((S+e)/10^m) = 1-e
    W = S+e-(1-e)*10^m
    Z = W + g*(9e)*10^m
    n = m+g.

Reject the state if the gate fails. Refold the exactly n padded digits of Z into paired sums and the actual optional doubled center. Strip d maximal leading ordinary nines, never strip a center. The new core realization and width are

    U' = floor(Z/10^d) mod 10^(n-2d)
    m' = n-2d.

This is a deterministic partial map on (t mod11,q,c), independent of the choice of U. It handles both actual parities, including zero ordinary pairs with a genuine odd center. Even empty core necessarily fails the opposite-port gate.

Proof: telescope decimal column normalization through the core with actual inlet e. The final carry is the quotient above, and must equal 1-e. On G the preceding wire high digit 9e is included as a new high digit of the fixed-cut core. On F no extra digit is included. The center and extra pair are exactly the actual refolding, not an unconstrained Terminal. Removing d symmetric pairs removes d least and d most significant padded digits.

**Physical sufficiency:** for any b>=0, use complete folded word (Q_t ++ 9^b ++ q,c). The full symmetric raw column list has the reflected cap and wire on the high side. The low scan from actual carry zero produces e at the core boundary. Its passing gate returns 1-e, which propagates unchanged through the wire and gives the exact inlet to the high cap scan; the genuine leading carry is therefore g. The wire emits nine in both clocks, including its first growth emission because the preceding cap high digit is 9e. Hence the complete actual reverse-add step is

    (Q_t ++ 9^b ++ q,c) --> (Q_(t+1) ++ 9^(b+d) ++ q',c').

No independent high bit, center, overflow or stock change is invented. A canonical positive starting integer is obtained by choosing each high digit min(pairSum,9), low digit pairSum-high, center c/2 if present. Every lifted row is nonpalindromic because Q_t has an odd paired sum. Any infinite passing residual path thus gives a genuine Lychrel seed. A residual cycle of T=11k clocks including phase and parity would increase b by exactly 2k: physical width grows despite effective return. Conversely any orbit with these fixed padded caps and an opposite-nine cut gives exactly the residual map. The opposite-port assumption is even forced by consecutive caps retaining the last two nines: the last pair's emission is 9(2-e-h) in F or G, so nine requires h=1-e.

## Finite-return bound from the original trie

Put x_t=31+b_t, halfwidth_t=x_t+r_t. For adjacent gate-passing states with r>=5, the first five residual coefficients give the exact P11WireNoGo window. For each prefix the actual deep carry is one allowed bit; low/high output agrees with the real normalization, leading-nine stripping does not exceed actual advance, and any next non-nine has the sign forced by the next gate. Thus the original wireStepCore/WireWalk.step_prefix property applies. No window crosses the real center.

The existing certificate has live potential in [0,50], and live-to-live edges satisfy
    3 <= 11*(x_(t+1)-x_t)+P_(t+1)-P_t.
Dead-to-dead edges strictly decrease natural rank, dead-to-live is forbidden while the window fits; live-to-dead is permitted. Exact inspection of the 2722 literal dead leaves in the pinned source gives maximum rank 24. This last inspection is not a new kernel replay.

An all-live T-step segment with both widths >=5 satisfies

    3T <= 11*(halfwidth_gain+r0-rT)+50.
    halfwidth_gain=floor((H+p)/2),

where H is actual number of growths and p initial parity. Every 11 clocks have four growths, so halfwidth_gain <= 2*floor(T/11)+2, and T <= 11*(r0-5)+72. After last live state there can be at most 25 long-to-long edges (one live-to-dead and up to 24 rank decreases). If starting dead there can be at most 24. Thus arbitrary initial residual eventually reaches r<5 or gate failure, without assumptions about residual periodicity.

For an excursion beginning at r0=5 (the only possible first long width reached from a short core, because each clock adds at most one pair), the exact calendar improves the all-live duration to 60 and bounds all intermediate gate-passing widths by 15. Verification is ONLY small phase/parity arithmetic:

```python
G=[0,0,0,0,1,1,1,0,0,0,1]
def growth(t,T):
    return sum(G[(t+j)%11] for j in range(T))
maxT=maxR=0
for T in range(73): # analytic coarse bound 72
    for t in range(11):
        for p in range(2):
            H=growth(t,T); M=(H+p)//2
            if 3*T>11*M+50: continue
            maxT=max(maxT,T)
            liveBound=5+M+(50-3*T)//11
            for u in range(26):
                deadGain=(growth(t+T,u)+(p+H)%2)//2
                maxR=max(maxR,liveBound+deadGain)
assert (maxT,maxR)==(60,15)
assert max(5+(growth(t,u)+p)//2
           for t in range(11) for p in range(2) for u in range(25))<=15
```

Indeed telescoping gives rT <= 5+M+floor((50-3T)/11); ignoring stripping in a subsequent dead tail only increases the bound. From a passing short state, within 87 state advances (1 to enter long, 60 live-to-live, at most 25 dead-tail, 1 further) another short state or a gate-failing state must be reached. A final gate-failing state may have width one greater than the gate-passing bound. The partial first-return graph has at most 7,884,481 candidate short states, 11 phases times 11 optional centers times (1+9*(1+19+19^2+19^3)); for positive r the first non-nine sign is forced by e. Follow exact map to next short state or failure, allowing width to grow between visits. A directed cycle of passing returns is equivalent to an infinite P29 residual path, and lifts to an actual positive finite Lychrel seed. No fixed-width truncation.

## Scoped consequence and corrected alternative

The previously published two independent exact arithmetic censuses in the parent README already report that ALL p11 short starts fail within 28 attempted transitions. That enumeration is not repeated or newly kernel-checked here. Combined with the exact P29 stream match, physical lift, and finite-return argument, this excludes the indefinitely sustained P29 opposite-nine cap architecture, conditional on that existing census and the original trie certificate. It does NOT exclude arbitrary orbits beginning at P29 then changing the cap.

The lifting proof applies to any cap cycle with positive head, two trailing nines, exact low outlet e, high inlet 1-e, actual growth g and exact next cap. An indefinitely fixed two-nine anchor forces opposite ports and makes the cap evolution autonomous on a finite fixed-width state space, hence eventually periodic. Merely choosing a different clock by fiat under the same anchored P29 cap cannot rescue it. A constructive pivot must break the anchored opposite-nine collar, change the cap cycle, or use an exterior whose residual survives.

For arbitrary cut ports, do NOT require h=1-e: compute h=floor((S+e)/10^m), W=S+e-h*10^m. The high cap scan with inlet h generates actual g and last high digit B_last; the exact fixed-cut core output is W+g*B_last*10^m. This is a corrected variable-port collision/recharge interface. Matched-port stock births cannot be discarded by opposite-nine normalization. An actual returning variable-port family remains missing.

## Kernel status and small replay candidate

No Lean 4.19, lake or official lean4checker executable available in this execution environment. No new kernel-acceptance claim. Original definitions unchanged, no custom axioms. The following UNCOMPILED candidate checks only the head phase identification using original functions; it does not formalize the paper lifting/finite-return arguments:

```lean
import P196.MovingWall.P11WireNoGo
namespace MovingWall.P29PhysicalCoreReturn
open MovingWall.NineWire MovingWall.P11WireNoGo
set_option autoImplicit false
set_option warningAsError true
def q0 : List Nat :=
  [1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4,9,9]
def lowOut (q : List Nat) : Nat :=
  q.foldl (fun c x => (x+c)/10) 0
def capStep (q : List Nat) (t : Nat) : List Nat :=
  let e := wireE[t]?.getD 0
  let g := wireG[t]?.getD 0
  let b := (hiDigits q (1-e)).1
  List.zipWith (·+·) (loDigits q 0)
    (if g=0 then b else 1::b.dropLast)
def cap (t : Nat) : List Nat := (List.range t).foldl capStep q0
def phaseOK (t : Nat) : Bool :=
  let q := cap t
  let e := wireE[t]?.getD 0
  let g := wireG[t]?.getD 0
  let b := hiDigits q (1-e)
  (q.length == 31) && (q.drop 29 == [9,9]) &&
  decide (0 < q[0]?.getD 0) &&
  q.all (fun x => decide (x <= 18)) &&
  q.any (fun x => x % 2 == 1) &&
  (lowOut q == e) && (b.2 == g) && (b.1[30]?.getD 0 == 9*e)
theorem phase_certificate :
    ((List.range 11).all phaseOK && (cap 11 == q0)) = true := by
  decide +kernel
#print axioms phase_certificate
end MovingWall.P29PhysicalCoreReturn
```

## Addendum: exact arbitrary-shell recursion and no permanent extreme anchor

This is an independent analytic pivot; no enumeration or new kernel claim. Let a>=1 be a fixed number of paired exterior columns of an actual positive numeral of width L=2a+m. Write its actual digit blocks as N=A*10^(m+a)+U*10^a+B, with A the leading a digits (10^(a-1)<=A<10^a), B the trailing a digits, and U the m-digit padded core. Use rev_j for reversal of exactly j padded digits, rev_0(0)=0. Whole-number reversal is unchanged: its numeric value is rev_a(B)*10^(m+a)+rev_m(U)*10^a+rev_a(A).

Exact recurrence, valid also for m=0 and odd centers:
    
    Y=B+rev_a(A)
    e=floor(Y/10^a), B'=Y-e*10^a
    V=U+rev_m(U)+e
    h=floor(V/10^m), W=V-h*10^m
    J=A+rev_a(B)+h
    g=floor(J/10^a)
    A'=floor(J/10^g)
    U'=W+g*(J mod 10)*10^m
    m'=m+g.

All of e,h,g are actual bits. The high extra digit in G is precisely J mod10, not an externally chosen delay. A' remains an actual positive a-digit leading block. This recurrence follows by splitting the original sum into disjoint positional blocks, normalizing from low to high, and accounting for the extra high digit in the core only when the overall numeral grows. It does not assume opposite ports or a particular stock order.

**No permanent extreme anchor at any fixed paired index.** Suppose at all sufficiently late times ordinary pair q[a-1]=0. Its raw low column forces carry e=0, regardless of all other digits. Hence B'=B+rev_a(A)>B (the reversal of the positive leading block is at least 1), but B always lies in [0,10^a-1]. Impossible. If q[a-1]=18 permanently, its raw low column forces e=1, and B'=B+rev_a(A)-10^a<B, again impossible. More quantitatively, there cannot be 10^a consecutive source clocks with that fixed pair extreme of constant type. This does not forbid moving extreme fronts or large finite extreme stocks.

**Homogeneous two-column anchor trichotomy.** Let a>=2, and suppose the same two fixed ordinary paired indices a-2,a-1 always have equal coefficient s_t in {0,9,18}, allowing s_t to vary. If s_t=0, at the last pair both output digits are <=1, including the delayed preceding high digit under G, since the preceding pair is also zero. Thus s_(t+1)<=2 and must be zero. If s_t=18, both output digits are >=8, so s_(t+1)>=16 and must be eighteen. Either extreme would therefore persist, contradicting the bounded low block argument. Consequently any infinite orbit satisfying this homogeneous-anchor hypothesis must have s_t=9 at EVERY time. Its two nine columns transmit both carry bits unchanged; the last pair output is 9*(2-e-h) in F and G, hence e+h=1. The outer a-coefficient cap is then autonomous on a finite state space (actual low scan from 0, high scan from 1-e, actual outer carry and delay). It must eventually follow a periodic cap cycle.

This strengthens the variable-port pivot: a perpetual fixed two-column anchor that switches between homogeneous 0/9/18 cannot implement regeneration. An actual switched-stock construction must allow the chosen anchor to move, or pass through genuinely nonhomogeneous/nonextreme pair values during contact. This is a necessary constraint, not an all-time exclusion of moving multiple-wall relays.

For any proposed periodic *actual digit shell* (A_t,B_t) with period T, the same recurrence gives two exact balance equations, useful before checking a core:

    sum_t rev_a(A_t) = 10^a * sum_t e_t
    sum_t (rev_a(B_t)+h_t) =
        sum_{t:g_t=1} (9*A_(t+1)+(J_t mod10)).

The first implies that both low-carry values must occur in each physical shell period, since each rev_a(A_t) is strictly between 0 and 10^a. The second follows from J_t=A_(t+1) in F and J_t=10*A_(t+1)+(J_t mod10) in G. These are exact integer equalities, not only modular tests. They provide a corrected variable-port shell/core return filter without freezing the true head or permitting an invented overflow.

The original P29 long-start bound also gives an explicit total gate-failure horizon, conditional on the prior short census: for initial r0>=5, reach r<5 or a failing gate within 11*(r0-5)+98 state advances, then fail within 28 attempted core transitions if the short gate passes. Thus 11*(r0-5)+126 is a conservative all-width bound for this sustained architecture. No claim is made after it ceases to sustain the specified P29 cap.
