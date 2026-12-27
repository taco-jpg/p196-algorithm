# Phase-six first-cap restriction

Status: source-only and uncompiled. This additive module has one endpoint:
`returning_phase_six_first_cap_restricted`.

For one SAME positive `304*k` returning cap word `R`, write
`A_u(j) = cell (fullRow k R u) j`, with the actual forward and reverse
scans `L_u(j)` and `H_u(j)`. If `2 <= (R 0).length`, the theorem states
`A_6(8) <= 9`, `A_6(8) != 3`, and `A_6(8) != 7`.

## Proof and physical attachment

The source-reviewed LEFT profile is the only direct import. In either
forbidden case it supplies `a=A_2(8) in {0,1}`,
`A_3(8)=10+a`, `A_4(8)=2*a+1`, and
`H_3(9)=H_5(9)=1`. Its actual low ports, propagated once with the
accepted low-scan recurrence, give
`L_2(9)=0`, `L_3(9)=1`, and `L_4(9)=0`.

The second-cell transitions have no crop at phases 2, 3 or 4. They use
the same complete physical rows throughout:

| Transition | Exact constraint at the second cap cell |
| --- | --- |
| even phase 2 | `x3 = x2 % 10 + (a + H2(9)) % 10 <= 10+a` |
| odd phase 3 | `x4 = (x3+1) % 10 + (x3+H3(10)) % 10 <= 2+2*a` |
| high phase 4 | `H4(9) = (x4+H4(10))/10 = 0` |
| even phase 4 | `x5 = x4 % 10 + (2*a+1+H4(9)) % 10 <= 3+4*a <= 7` |
| high phase 5 | `1 = H5(9) = (x5+H5(10))/10`, a contradiction |

Here `xu=A_u(9)`; all displayed high scans have the accepted bit bound.
For the odd phase-three bound, quotient one gives `x3>=9`.
At `x3=9`, the high successor is one and the output is zero.
At `x3>=10`, the two remainders sum to at most `2+2*a`.
This is an analytic case distinction, with no finite-state search.

The upper bound `A_6(8)<=9` follows separately from the existing LEFT
port `H_6(8)=0` and its actual reverse-scan recurrence.

## Width and scope

Width two is sufficient because the source and target cell premise is
`9 < 8+w`. The scan at index 10 can equal the complete row length;
the proof does not require a third cap cell.

The width-one case is not claimed. No phase-eight interval, alternating
pattern, occurrence, shortened return or independent choice of phase
states is assumed. The result can remove a branch in the right-anchored
left-margin-two investigation, but this source does not settle all
`r=2` cases.

The existing five LEFT endpoints provide ports and a conditional
first-coefficient profile; this new endpoint supplies the additional
two-cell exclusion. LEFT and this new module remain pending native
verification. The already closed three-eighteen source
`7b0678e6a473509c40a7952902b47ffc08b6fab3` is unchanged.

## Exact evidence

The complete API records ten declarations, six exact private-name
bindings, and twenty-three complete supplier declarations. Four
imported API header-end coordinates were normalized to exclude their
separator space before `:=`; all supplier text is unchanged.

The dependency file retains all 100 complete original622 dictionaries
and their recursive import closure. The logical source closure is
100 accepted originals + one pending LEFT module + this module.
There is no new admitted input map, object union or compile plan.

Author checks are static source/API/dependency checks. They do not
replace strict compilation, official kernel replay or axiom audit.
Compiler, native runtime, original-archive acquisition, opaque-body
reads, accepted-proof replays, and ref writes are all zero.

Coordination: https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8121297873
