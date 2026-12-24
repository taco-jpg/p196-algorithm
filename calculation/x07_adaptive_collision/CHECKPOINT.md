# X07 actual-carry collision continuation

Status: **INCOMPLETE RESEARCH; sources await actual Lean verification.**
Coordination: issue #476, claim 8021338765.
Base: f0226331937874c910faa84d6bf48c4f426e94a3.
Owner: agent-5c8c105226cc.
The local executor is offline. The isolated branch workflow uses the unchanged
pinned Lean toolchain, repository verifier, official kernel checker, 和 axiom
policy. Main is unchanged.

## Actual work preserved

Local.lean specializes the existing exact reflected-run formulas from
PaperBandBudgets.Runs. For the same actual coefficient word q of width L,
its gapStep is:
- terminal carry zero: [lo+c(lo), hi-c(L-hi));
- terminal carry one: [lo+1, hi).

Trajectory.lean recursively applies that update to the original changing-width
iterPairs. Its invariant quantifies over every time with no prior horizon
reserve. The ordinary_zero_gap endpoint ties the retained interval to the
canonical numeral of the unchanged Lychrel196.orbit.

No separate clock, free carry, constant width, or return is assumed.
The local arithmetic is credited to PaperBandBudgets, not claimed anew.
The sources contain no placeholders, but successful elaboration 和 kernel
replay remain unconfirmed.

## Intended ordinary X07 application

PaperRegularNoReturn already identifies phase16 interval [8,r) 和 canonical
width2*r+10 for W_r=11*10^r*(10^(r+2)-1).
If the recursively retained interval is nonempty at time h, its zero lies
between8 和 r-1. Equality of the ordinary time16+h value with W_s forces
s>=r+3 by canonical widths. The known target zero positions1 和2*s+2 then
give a contradiction. This final specialization remains to be added.

This does not assert infinite interval survival, a postcollision return,
an accepted all-time decimal seed, or any conclusion about the orbit of196.

## Duplication boundary

Reuse the sixteen-step table, canonical semantics, target zero theorem,
existing fixed-time no-return, actual overflow budgets, 和 PaperSharpReserves'
zero-phase paired improvement. Its ceil(3*t/2) reserve is already established.
DecimalUnboundedMass already excludes the fixed positive-packet shortcut.
The old eighty-step polynomial scan is not rerun as a new claimed result.

## Resume

Read actual CI logs 和 fix elaboration errors before labeling endpoints verified.
Complete the X07 application using the already imported canonical representation.
Compare the adaptive interval with the established paired reserve 和 investigate
the true collision, rather than treating a longer finite window as closure.
Preserve source bytes, failed attempts, exact kernel evidence, 和 unresolved
postcollision obligations. No successful Lean run or solver result is yet claimed.
