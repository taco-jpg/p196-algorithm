# Conditional return: exact ordering and width

Status: symbolic consequence of frozen source interfaces; no new native execution, assignment search, or canonical acceptance claim.

## Source custody

- Generic modified-R full3: packet `dbd24bf362de0f3a33443e4ab8bbd1a3d4d37aa3`, source 51722 bytes / SHA256 `b152915a56d9e3a3963c3b0df4547edf98c01955965d82bb2538b5981dd16446`.
- Actual modified-R full1: packet `bf63a5281d11bb931970c1002615beae1807ea8a`, source 32343 bytes / SHA256 `bc247bd04fe16af38925a356a71aa786802e4eae2d1e8dd79497c7e1b5a66ff2`.
- Both complete corpora: source owner `bc04edfb8ee8017a204a0261868aa49416c92206`.
- Generic conditional return: packet `4e469d3573aacf27cc63099df2b7fa5ce5c99b3a`, source 14688 bytes / SHA256 `17be3672c9378a93d601f2fd9d4c3d5d274d320a420cc5c32edc238ca86c1fbb`.
- Actual conditional return: packet `a0b636bf23a2a86761664d2652c198acb72abc7c`, source 29569 bytes / SHA256 `6ff5b12988b915fd3d7a28f5bb1530f83da09cd29c4281bc2348bd0f63fb511b`.
- The two return packets are source-only, independently under review. The conclusions below are conditional on their exact frozen interfaces.

## Index dictionary

The original selected first-four witness remains x=13+r. The modified run begins at w=x+2 with phase5. Its retained finite witness n gives:

| Symbol | Exact index | Retained meaning |
|---|---|---|
| x | 13+r | Original selected U4 |
| w | x+2 | Initial modified-R frame |
| i | w+n=x+n+2 | Last modified frame before first U4/U5 |
| v | i+1=x+n+3 | Modified first U4/U5 exit |
| j | v+1=x+n+4 | Following column supplied under U_v=5 |
| m | j+1=x+n+5 | Returned ORIGINAL phase4 state under Q_j=9 |

The branch assumptions stay conclusion-side: Q_(x+1)=9, U_(x+2)=13, U_v=5, Q_j=9. No extra actual-orbit, width, age, future, or palindrome hypothesis is introduced.

## Why the earlier exclusions do not conflict

The retained NoSecondReturn conclusion excludes every original NineRunState phase at exactly x+2. The new original state is at m=x+n+5, hence m-(x+2)=n+3>=3. NoSecondReturn has no quantifier over later columns.

The original first-four ordering gives U_h=9 only for 13<=h<x, then U_x=4. The modified first-exit ordering gives U_(w+h+1)=9 for h<n, then U_v=5. Neither interval contains m. The modified frame has different R ports; it is not an original NineRunState.

Consequently, neither first-exit minimality nor NoSecondReturn contradicts the returned state. An exclusion based on identifying m with x+2 would shift the index by n+3 and change the statement.

## Exact conditional width gain

FiveNineReturnProfile supplies m<A/2. Because Nat division by2 is used, this implies 2m+2<=A. The SAME growth widths give E=A+1 and L=E+1=A+2. Therefore:

```text
2m+4 <= L
2(x+n+5)+4 <= L
2x+2n+14 <= L
40+2r+2n <= L.
```

In particular L>=40 on this branch. This uses only retained strict room and exact width identities. It does not require a new scalar lemma or an additional orbit premise.

## Retained phase parity

The original recursion and the modified recursion both have the literal equations:

```text
phase(k,0)=k
phase(k,n+1)=9-phase(k,n).
```

For k=4 or5 the values alternate between4 and5. A two-step induction gives phase(k,n+2)=phase(k,n); equivalently phase(k,n)=k iff n is even.

The initial U13 selection already retains original phase(4,r)=4, so r is even. At the selected modified U5 exit, the retained SwappedRPoint contains FiveIncomingProfile, whose first clause is modified phase(5,n)=5, so n is even. Thus x=13+r is odd, and m=18+r+n is even. This is consistent with an original phase4 state; no contradiction follows.

Writing r=2r0,n=2n0 sharpens the same bound to L>=40+4r0+4n0. No claim is made that L itself is a multiple of4.

## Scope and next unresolved alternatives

The Q_j=2 and Q_j=4 following arms remain. The modified U4 terminal alternative, including the old odd-center Q1 family and all SAME F profiles, remains. A distinct next obligation is the modified U4 exit with Q_v=9, followed one column using its actual inherited ports. Its finite six-row classification is recorded separately, without changing any frozen return packet.
