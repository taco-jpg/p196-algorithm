# Independent zero-next9 refinement analysis

Status: manual conditional mathematics, source-only. Strip436 owns the imported Lean refinement. This packet contains no competing Lean source.

The input is the exact full33 statement in source f49b7b34fcf1f96fa0a7f673b060d06a0810aacd, with its eight source-reviewed ports. The original full33 hypotheses remain intact. No next residue, next guard, extra room, terminal growth status for v, or actual196 realization is assumed.

## Notation

A subscript 0 denotes index i, 1 denotes i+1, 2 denotes i+2, and prev denotes i-1. C denotes a low carry; B denotes a reflected carry. The widths of d/u/r/q are N, while s/v use N+1. Each letter remains the SAME row from the full33 statement.

## The proposed r/q/s alternatives are correct

The current u map gives r0=4+B_u1. The reflected u1=9 column gives B_u2=B_u1; its next map therefore gives r1=18 when B_u1=0, and r1=9 when B_u1=1.

In either case C_r1=0. The current r map gives q0=2*r0+1+B_r1. If r1=18, its reflected bit B_r1 is1, so q0=10 and q1=16+B_r2. If r1=9, its two reflected bits agree, producing (q0,q1)=(11,18) or(12,9).

The q predecessor value17 gives B_q_prev=1. The resulting q0 values force B_q0=C_q1=1. Its next values also force C_q2=1. The current growing balance gives s0=q0-1; the next growing balance is:

```
s1 + 20 = q1 + q0 + 1 + B_q1.
```

This yields exactly the proposed three correlated alternatives:

| Case | (r0,q0,s0) | (r1,q1,s1) |
|---|---|---|
| A | (4,10,9) | (18,16,8) or (18,17,9), with q1=s1+8 |
| B | (5,11,10) | (9,18,11) |
| C | (5,12,11) | (9,9,2+y), where y=B_q1=B_q2 is a bit |

## The previous s/v ports are forced by the existing hypotheses

The reflected column at s_prev=16 forces B_s_prev=1. Its nongrowing balance, using C_s_prev=C_s0=1, becomes:

```
v_prev + 20 = 33 + B_s0,
v_prev = 13 + B_s0.
```

Hence v_prev is13 or14. The retained C_v_prev=1, together with the v predecessor column bounds, forces C_v0=1. Its reflected predecessor bit B_v_prev is also1.

No separate actual-history supplier is needed for these consequences: s_prev16, the two low carries, SNG, and the exact pointwise s→v map are already in the original33.

## A stronger current guard is forced

Define the shifted current guard and the following guard separately:

```
G0 = 2*(C_s0+B_s1) + (C_v0+B_v1),
G1 = 2*(C_s1+B_s2) + (C_v1+B_v2).
```

C_s0=C_v0=1. The next s/v columns refine the alternatives as follows. Displayed parameters are actual bounded carry bits.

| Case | Reflected s bits (B_s0,B_s1,B_s2) | (v0,v1) | G0 |
|---|---|---|---|
| A with s1=8 | (0,0,z) | (9,17+z) | 4 |
| A with s1=9, B_s0=0 | (0,0,0) | (9,9) | 3+w, where B_v0=B_v1=B_v2=w |
| A with s1=9, B_s0=1 | (1,1,1) | (0,0) | 5 |
| B | (1,1,z) | (2,3+z) | 5 |
| C | (1,0,z) | (3,5+2*y+z) | 3 |

For A/s1=8, its reflected lower bound forces B_s1=0, and s0=9 propagates this to B_s0. The next s map gives v1≥17, which forces B_v1=1; v0=9 then gives B_v0=1.

For A/s1=9, the reflected s bits remain equal. If they are1, the next v value is0, forcing B_v1=0. If they are0, both v columns equal9 and their reflected bits remain equal.

For B, s1=11 forces B_s1=1, giving v0=2 and v1≤4. For C, s1≤3 forces B_s1=0, giving v0=3 and v1≤8. Their next v reflected lower bounds force B_v1=0.

Thus G0≤5 follows under the existing33 alone. Other common consequences include:

```
carry r(i+1)=0
carry q(i+1)=1
carry q(i+2)=1
carry s(i+1)=1
carry v i=1
v i ∈ {0,2,3,9}
backCarry v(N+1)i = backCarry v(N+1)(i+1)
carry v(i+2) = carry v(i+1)
```

## The following guard has a distinct unresolved profile

G1≤5 follows in B, C and both A/s1=9 subcases. A/s1=8 instead gives:

```
G1 = 3 + 2*z + w,
z = backCarry s(N+1)(i+2),
w = backCarry v(N+1)(i+2).
```

Therefore G1≤6, and a failure of G1≤5 requires z=w=1. That necessary profile has s1=8, v1=18 and G1=6.

This is an unexcluded local-port profile, not a counterexample to the complete full33 theorem or a proof of global realizability. No complete Admissible function family or orbit witness was constructed. A later exact history supplier may exclude it. The existing33 does not include a next-residue or following-guard premise, so neither is silently added here.

## Method and limitations

The derivation is manual algebra using the exact Foundation low/reflected column identities and the SAME pointwise maps. No Lean, finite enumeration, diagnostic, fixture, old gate, accepted-proof replay or original intake was invoked. The complete port table preserves the exact full33 header and every displayed bit correlation. Native acceptance of the forthcoming refinement remains external.
