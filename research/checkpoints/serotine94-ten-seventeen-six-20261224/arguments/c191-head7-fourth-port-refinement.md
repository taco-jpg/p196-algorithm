# FifteenTwoElevenFourthPorts: same-predecessor fourth-port refinement

Status: SOURCE_ONLY_NOT_RUN, outside fixed49. One new module, one public endpoint, six explicit inputs. The source adds no actual predecessor constructor and changes no selected native control.

## Scope and witnesses

The endpoint `fifteen_two_eleven_fourth_ports` takes

```lean
(p q : Nat → Nat) (L : Nat)
(cover : FifteenTwoElevenLateCover p L)
(data : SixEightEightFourthData q L)
(columns : ∀ i, i < L → nextColumns p L i = q i)
```

Its result begins with the whole `cover`, the whole `data`, and the complete same-row column map. The source does not identify independently selected existential witnesses. The same width is legitimate in this interface: the incoming cover itself retains `nextWidth p L = L`, and the all-column map is an explicit input.

Here `p` is the nongrowing source headed7. Its output `q` is the retained head15 row. The subsequent output `nextColumns q L` has third8 and fourth9,10,or14 through the complete `SixEightEightFourthData` premise. All old membership guards, mode choices, third-column carry correlations, and the prior quotient/emission equations remain in those two complete parents.

## Fit before ordinary column3 calls

The head15 incoming cover already proves `4 <= L` using the same source's admissible symmetry and central parity at the width3 boundary. The new proof explicitly projects this supplied theorem consequence before deriving `3 < L`. Only then does it call the public source-column3 carry transition and nongrowing emission theorem, or use `columns 3`.

Thus no new fit, canonical row, original clock, or occurrence premise is hidden in the public interface. Root's actual head15 predecessor constructor is a separate supplier that can later furnish the same cover and map.

## Fitted variables and equations

Let

- `N = p 3`, the head7 source's fourth column;
- `ell = carry p 3`, its incoming low carry at that column;
- `r = carry p (L - 3)`, its incoming reflected carry;
- `c = carry p 4`, its outgoing low carry;
- `b = carry p (L - 4)`, its outgoing reflected carry;
- `a = carry q (L - 3)`, the head15 row's reflected third carry;
- `out = q 3`;
- `H = nextColumns q L 3`, the subsequent emitted fourth.

All these are natural numbers. The complete parents and public carry bound give `N <= 18`, `a <= 1`, and `b <= 1`. At the same fitted column3, the public source equations become

```text
c = (N + ell) / 10
r = (N + b) / 10
out + 10*(c + r) = 2*N + ell + b.
```

The same-row substitution in the final equation is exactly `columns 3 fitThree`. The head15 fourth-port parent supplies

```text
H=9  and out=3+9*a,
H=10 and out=4+9*a,
or
H=14 and out=8+9*a.
```

The new public result retains the complete fitted equations and the bound on `b`, then refines all three original source prefixes.

## Complete branch refinement

The old incoming cover has exactly these three source-third/carry configurations:

| Head7 source prefix | ell | r | Head15 output prefix |
|---|---:|---:|---|
| [7,11,7] | 0 | 0 | [15,2,15] |
| [7,15,12] | 1 | 1 | [15,11,6] |
| [7,15,17] | 1 | 0 | [15,11,15] |

For the first row, `r=0` gives `N<=9`, so `c=N/10=0`. The emission equation reduces to `out=2*N+b`.

For the second row, `r=1`, `b<=1`, and `N<=18` give `9<=N<=18`. Therefore `c=(N+1)/10=1`, and the exact emission equation is `out+20=2*N+1+b`.

For the third row, `r=0` gives `N<=9`. The possible boundary `N=9` would force `b=0`, `c=1`, and `out=9`. That is incompatible with the three supplied forms of `out` for binary `a`. Hence `c=0`, and `out=2*N+1+b`.

Consequently, in every original branch,

```lean
carry p 4 = carry p (L - 3).
```

Splitting the retained bit `a` gives the following complete correlations. Each row still carries the whole original source prefix and every prior parent constraint.

| Source third | H | Source fourth N | Reflected fourth b |
|---|---:|---|---|
| 7 | 9 | 1+5*a | b+a=1 |
| 7 | 10 | 2+4*a | b=a |
| 7 | 14 | 4+4*a | b=a |
| 12 | 9 | 11+4*a | b=a |
| 12 | 10 | 11+5*a | b+a=1 |
| 12 | 14 | 13+5*a | b+a=1 |
| 17 | 9 | 1+4*a | b=a |
| 17 | 10 | 1+5*a | b+a=1 |
| 17 | 14 | 3+5*a | b+a=1 |

The formulas use `b+a=1` for a complementary bit, avoiding an implicit natural-subtraction side condition. No source branch or value of `a` is discarded. This is a necessary local refinement under the complete same-history premises; it asserts neither whole-word realizability nor an original196 occurrence.

## Lean organization and audit

Three private arithmetic declarations handle the source-third7,12,17 configurations separately. Each uses the two values of the supplied bit `a` and ordinary `omega`. No aggregate finite decision instance, new census, or higher resource limit is introduced.

The public proof copies both parent records before destructuring them. It obtains the fit from the complete incoming cover, transfers the same column3 map, instantiates the corresponding scalar helper with the exact low/reflected carries, and returns both complete parents plus all equations and the three-way correlated result.

The full6 audit states the complete public theorem type, applies the qualified theorem in the exact order `p q L cover data columns`, and queries that same qualified theorem's axioms. The source and audit retain `autoImplicit false` and `Elab.async false`; no native decision, axiom, admitted proof, warning suppression, or resource option is added.

## Dependencies and status

The source imports the unchanged root `FifteenTwoElevenIncoming` source 4b0aa0014fa1984e3ee451cfd8f66c82c9bbc5bd and BP `SixEightEightFourthPorts` source b6d1357913139aa55d3e08f8d3fdb501c24eded8. Their complete source texts and exact contracts are bound in this packet. The first supplier's independent review was in final assembly when this source was authored; the second supplier's independent/native review remains pending unless separately completed later. Neither is represented as a newly accepted native theorem here.

The ordinary transition, carry bound, and nongrowing emission interfaces are reused from the exact accepted Foundation source 8a865176625283648a8a20dd2411ed77670eb0a2. No accepted proof is rebuilt or replayed.

This packet is source-only. Its static author checks, subsequent independent source review, and eventual native verification are separate gates. It leaves fixed49 and root's actual predecessor constructor unchanged.
