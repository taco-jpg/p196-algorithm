# SAME-history fourth-column correlations for the 7114 branch

Status: SOURCE_ONLY_UNCOMPILED. This checkpoint contains complete Lean source 和 expanded expected-type examples. No Lean compiler or checker was invoked in this lane. Acceptance requires the separate coordinated gate.

## Original physical contract

The source module is `P196.Prefix10176.FourthChain7114`, with direct import `P196.Prefix10176.FurtherGrowthBound`. Its two public theorem endpoints are `physical_fourth_chain_correlations` 和 `canonical_orbit_fourth_chain_correlations`. `FourthCorrelations` is an explicit proposition definition; the scalar classifier 和 transport collection remain private.

All five rows belong to one chain:

| Row | Physical width | First three pair coefficients | Outgoing terminal carry |
|---|---:|---|---:|
| C | W | (3,10,16) | 0 |
| D | W | (7,1,14) | 0 |
| E | W | (14,3,9) | 1 |
| F | W+1 | (5,8,13) | 0 |
| Q | W+1 | (10,17,6) | unrestricted |

The hypotheses contain `4 ≤ W`, `Admissible W C`, the four consecutive `PhysicalStep` relations, the displayed prefixes 和 terminal carries, plus the explicit premise `Q 3 = 8 ∨ Q 3 = 9 ∨ Q 3 = 17 ∨ Q 3 = 18`. The future-product producer remains external to this module. The accepted `physical_fourth_ge_sixteen` supplies `16 ≤ C 3` directly. No inverse classification is reproved.

The canonical endpoint replaces every physical row by `columnSum` of an original `Canonical (orbit n (t+k))` representation at k=0,1,2,3,4. Every edge is obtained through accepted `physical_step_of_orbit`; no independent inverse witnesses occur.

## Actual carries 和 emissions

Write x=C3, y=D3, z=E3, u=F3, v=Q3. Define actual inward cuts

```
a = carry C (W-4)
b = carry D (W-4)
c = carry E (W-4)
d = carry F (W-3)
```

These are values of the original recursive carry function. Each is binary by admissibility. F uses W-3 because its width is W+1.

The prefixes compute the low carries at index3 as `(1,1,0,1,0)` for `(C,D,E,F,Q)`. Actual third-column emissions force

```
carry C (W-3) = 1
carry D (W-3) = 1
carry E (W-2) = 1
carry E (W-3) = 1
carry F (W-2) = 0.
```

The E high cut at W-2 follows from the growth emission F2=13. Its reflected quotient at index2 then fixes the cut W-3. The F cut at W-2 follows from Q2=6. The accepted transport lemmas produce exactly

```
y = (x+1)%10 + (x+a)%10
1 = (y+b)/10
z = (y+1)%10 + (y+b)%10
1 = (z+c)/10
u = z%10
0 = (u+d)/10
v = (u+1)%10 + (u+d)%10.
```

Here `16 ≤ x ≤ 18`, `y ≤ 18`, `z ≤ 18`, 和 `a,b,c,d ≤ 1`. The growth equation for F3 contains the reflected E2 digit; E2=9 和 its actual inlet1 make that digit zero. All divisions 和 remainders are natural-number operations in Lean.

## Exact necessary cases

The private scalar classifier establishes `a=1` 和 the following exhaustive necessary cases under the explicit v-set premise:

| x | y | z | u | v | b | c | d |
|---:|---:|---:|---:|---:|---:|---|---:|
| 16 | 14 | 9 | 9 | 9 | 0 | 1 | 0 |
| 17 | 16 | 13 | 3 | 8 | 0 | binary | 1 |
| 17 | 16 | 14 | 4 | 9 | 1 | binary | 0 |
| 18 | 18 | 18 | 8 | 17 | 1 | binary | 0 |
| 18 | 18 | 18 | 8 | 18 | 1 | binary | 1 |

The public proposition groups the last two rows into one disjunct. The E inward cut remains explicitly binary in the shared conclusion; it is fixed to1 in the x=16 branch. The derivation does not assert independent freedom or realizability for any displayed binary entry.

At W=4 or5, reflected indices can coincide with low indices. Every equation retains the actual row function 和 literal natural subtraction. No disjoint-end assumption occurs, 和 no arbitrary port assignment replaces a computed carry. Inconsistent narrow-width premises merely produce vacuous necessary statements.

## Audit 和 dependency boundary

The complete expected-type audit expands `FourthCorrelations` in both examples 和 named-applies all22 physical or24 canonical binders. Its final RHS uses direct `exact` with fully qualified endpoint names. The two axiom commands name those same public endpoints.

Accepted dependency interfaces: Foundation; `P196.Prefix10171.Branch1279.PhysicalTransport`; `P196.Prefix10176.NineFourth`; `P196.Prefix10176.FurtherGrowthBound`. The current module imports only the final module in that closure. The sole new proof mechanism is ordinary tactic elaboration with `simp`, `omega`, constructor steps 和 accepted theorem applications. There is no `sorry`, `admit`, custom axiom, `native_decide`, executable seed search, workflow trigger, or dependency reproof.

This is a conditional finite-history classification. It does not assert that the original196 orbit reaches this branch, that all branch alternatives are realizable, or that P196 is resolved.
