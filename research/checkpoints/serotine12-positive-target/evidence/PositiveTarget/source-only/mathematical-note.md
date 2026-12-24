# Exact target-pair linkage after positive odd absorption

Status: source-only Lean drafts. No compiler, checker, native evaluator, or
trajectory scan has been run. The statements below are not represented as
accepted results. Exact source and dependency hashes are in source-manifest.json.

## Physical interface

Fix the same source row P(t), actual target row P((t+1)%228), realized source
and target boundary states s,z, and supplied target predecessor state q.
Assume original LeftCaps228 acceptance, width20, odd t, positive gain
s.run+move(t)<z.run, and z.run<=18. No odd carry-clock hypothesis is added.

Write l for the original frame low inlet, c for the actual source low carry,
and delta=move(t). The draft constructs actual words E,B,D and coefficients
a,b,w with

    P(t) = E ++ [a,b] ++ B ++ 9^s.run,
    P((t+1)%228) = D ++ [w,z.defect] ++ 9^z.run,
    q.previous = some w,
    0 < B.length,
    B.length + s.run + delta = z.run.

Both E++[a,b] and B retain the original coefficient bound. Define actual ports

    i = exitCarry E l,
    v = exitCarry B.reverse (1-c),
    u = (b + (a+i)/10)/10,
    H = (a + (b+v)/10)/10.

The newly absorbed B obeys precisely Route(state(u,v),B,state(c,1-c)). The
same target predecessor and defect are constrained by

    w = (a+i)%10 + (a+(b+v)/10)%10,
    z.defect = (b+(a+i)/10)%10 + (b+v)%10.

The original crop is retained as an equality of complete prefixes:

    aligned E l H = originalTargetLeft ++ D.

The accepted target_prefix_carry theorem then identifies the same target inlet:

    q.inlet = exitCarry (aligned E l H) (nextLow t).

The output includes the original complete highGuard at the full source reverse
exit. It does not substitute a boundary-only guard. The physical target index
remains (t+1)%228; only its exterior frame is reduced modulo76.

## Proof construction in the draft

The accepted odd_target_suffix_route theorem supplies an actual suffix T of
length z.run-delta, with its four actual ports. A transparent private reference
reuses the already accepted whole odd output identity. No normalization or
target19 theorem is reproved.

The remaining source prefix A has length at least2. Splitting its last two
coefficients gives E++[a,b]. The existing neutral_ports_iff and aligned_append
identities turn the accepted route into neutral output and expose exactly the
two scalar output formulas. Cancelling the same trailing neutral output on
both sides gives the two target coefficients and the complete prefix equality.

The old source nines and T are suffixes of the same source. Their lengths are
ordered by positive gain, so the core suffix comparison produces T=B++9^s.run.
The accepted four-port equivalence, nine_exit, and nine_aligned remove only
those terminal nines from the route. No new inverse-language classification
or finite trajectory census is introduced.

Finally realizes_pair supplies D and q.inlet from the original target q.
target_prefix_carry preserves nextLow through the original cropped prefix,
giving the displayed inlet equation without selecting another bit or state.

## Why the bound is18

The initial source draft used17, but no step needed a nonempty E. Target run18
still leaves A.length>=2. If delta=0, E and D may both be empty; the inlet
equation reduces correctly to q.inlet=nextLow(t). If delta=1, E has one cell
and its output is the original target-left crop. The accepted crop-carry
identity handles this case as well. Therefore the final draft needs only the
explicit bound18, and callers can obtain it from nineteen-tail exclusion.
Neither new module imports a numerical nineteen- or eighteen-tail certificate.

## Concrete finite restrictions

PositiveTargetPorts.lean records two direct arithmetic consequences of the
outer-pair equations, under a,b<=18 and i<=1:

* With route entrance ports (u,v)=(1,0), predecessor output0 forces an odd
  defect output. Thus target pair(0,6) cannot occur at these ports.
* With route entrance ports (u,v)=(0,1), predecessor output18 forces an odd
  defect output. Thus target pair(18,12) cannot occur at these ports.

For the first rule, a zero sum forces both predecessor residues to be0. With
the coefficient bounds, a+i is0 or10. The a=0,i=0 branch contradicts u=1;
the remaining branches are a=9,i=1 or a=10,i=0. The first gives an odd defect;
the second forces b=9 and defect9. For the second rule, both predecessor
residues are9. The possible a values are8,9,18. The a=18 branch contradicts
u=0; a=8 forces b=9 and defect9, while a=9 gives defect2*b+1.
The Lean drafts use ordinary omega proofs after unfolding the four arithmetic
definitions. They have not been run or accepted.

These are constraints on the actual target pair at fixed route entrance ports,
which the prior positive-source pin does not supply. They do not assert that
the current boundary-state tuple alone determines a,b,E. A finite projection
must preserve these actual outer coefficients and prefix ports. In particular
the inlet equation retains the actual aligned prefix; treating its exit as an
independently chosen bit would discard the new linkage.

## Reused dependencies and outstanding verification

Direct imports of PositiveTarget are accepted PredecessorTrace.Data and
NeutralNineOddAbsorption.Route. The proof explicitly reuses realizes_pair,
GoodPredecessor, RealizesBoundary, odd_target_suffix_route, the accepted private
odd_aligned_window, neutral_ports_iff, aligned_append, exit_append, exit_bound,
nine_exit, nine_aligned, target_as_nines, move_bound, target_prefix_carry, and
the core list cancellation/suffix lemmas. PositiveTargetPorts imports this new
uncompiled adapter; that dependency is explicit and has no accepted status yet.

Strict elaboration, same-object replay, and all four public endpoint audits
remain outstanding. The run17 version is preserved separately. No accepted
source, running numerical packet, or remote publication was modified.
