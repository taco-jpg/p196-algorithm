# SAME749 predecessor-third correlation

Status: complete source, independent review pending, native pending.

## Statement

For one admissible folded word `s` of width `L`, let `V = iterPairs s L 1`, `R = iterPairs s L 2`, `Q = iterPairs s L 3`. The only additional assumptions are `Q[0]=7`, `Q[1]=4`, `Q[2]=9`.

The conclusion fixes `R[2]=9` 和 its high-third cut to zero. It also gives these necessary correlated alternatives:

| Initial third | Row1 third | Initial cut at L−3 | Row1 cut at width−2 | Row1 cut at width−3 |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 0 | unrestricted by this conclusion |
| 4 | 9 | 1 | 1 | 1 |

No width, first-hit, future-clock, terminal, initial-third or actual196-membership premise is added. Neither alternative is asserted realizable.

## Reused original interfaces

The existing `three_step_head74_third_support` supplies `5 ≤ Q.width`. Its third-support proof is not repeated. The existing `head117_fourth_incoming_boundary` then selects the actual head74 predecessor arm on `R → Q`. Its other two arms contradict the supplied Q head.

The existing `two_step_head312_clock_matrix` supplies this SAME trajectory:

| Row | Width | First two coefficients | Outgoing carry |
| --- | --- | --- | --- |
| S | L | 6,9 | 0 |
| V | L | 12,18 | 1 |
| R | L+1 | 3,12 | 0 |
| Q | L+1 | 7,4 | not used |

It also supplies `L≥4`. The boundary supplies `carry R (R.width−2)=0`. These are public API consequences, not extra assumptions.

All three reused project suppliers currently have source/API review but no native acceptance supplied to this packet. Their exact source/review identities remain explicit in API_BINDINGS.json. Foundation is an existing accepted input.

## Linked physical equations

Write `x=S[2]`, `y=V[2]`, `z=R[2]`, with actual cuts:

- `a=carry S (L−3)`;
- `b=carry V (V.width−3)`;
- `c=carry V (V.width−2)`;
- `e=carry R (R.width−3)`.

The actual low carries at index2 are 0,1,1 in S,V,R. Foundation folded carry/emission identities give:

```text
18 = 9 + (9 + carry S (L−2)) % 10
carry S (L−2) = (x+a)/10
y = x%10 + (x+a)%10
c = (y+b)/10
z = (y+1)%10 + (18+c)%10
0 = (z+e)/10
9 = (z+1)%10 + (z+e)%10
```

Every carry is on the actual row whose emission uses it. In particular, `c` is linked to `y,b` by the SAME high-third quotient; it is not an independently chosen Boolean.

### Last two rows

Since `c≤1`, the growing emission gives `z≥8`. The last high-third quotient gives `z+e<10`. If `z≠9`, then `z+1<10`, so the last emission becomes `9=2z+1+e≥17`, a contradiction. Hence `z=9` 和 `e=0`.

### Middle growing inverse

Substitute `z=9` 和 the actual `c=(y+b)/10` into the growth emission.

- If `y<9`, the actual bound `b≤1` gives `y+b<10`. Both relevant quotients vanish, so `9=y+1+8`; thus `y=0` 和 `c=0`.
- If `y=9`, the low residue is zero. The equality forces `b=1` 和 `c=1`.
- If `y>9`, the admissible bound `y≤18` gives both `(y+b)/10=1` 和 `(y+1)/10=1`. The latter exact quotient identity forces `(y+1)%10≥1`, while the growth equality would require it to be zero. This branch is impossible.

Dropping the actual high-third quotient would incorrectly allow `y=10,c=0`. The source retains that quotient before applying the inverse helper.

### Initial nongrowth inverse

The initial second emission, with a bounded actual cut, forces `carry S (L−2)=0`. Hence `x+a<10`, 和 the initial third emission is exactly `y=2x+a`.

For `y=0`, nonnegativity gives `x=a=0`. For `y=9` 和 `a≤1`, parity gives `x=4,a=1`. Combining these with the SAME middle inverse yields the correlated alternatives in the statement.

## Lean organization 和 verification boundary

The module contains four small private scalar helpers, with at most four Nat parameters per helper. The public proof calls the existing three head-history APIs, derives seven actual physical equations, then applies those helpers. It does not enumerate words, tables, orbit values or independent carry assignments. The imported audit repeats the full 633-byte parameter/conclusion block exactly 和 applies all six arguments.

Author checks are static source/type/binding checks. No Lean process, native evaluator, original proof replay, artifact download or acceptance validator was invoked. Independent review 和 native acceptance remain required.

## Relevance to the open first-hit lane

This sharpens the three actual predecessors of the head749 subcase. In the earlier010a composition, it constrains the two rows before the existing head312 predecessor as a coupled pair. It does not select that branch, prove original196 reaches it, or contradict an ordinary finite-palindrome control merely from its later local history.
