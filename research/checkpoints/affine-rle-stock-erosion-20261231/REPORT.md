# Exact RLE recurrence scout and stock-erosion reset bound

2026-12-31 Pacific. **No existence proof; no new Lean kernel check.** This checkpoint uses the original decimal operation, not an altered automaton. Retrieved existing source blobs: MultiwallRecharge 46e7fa07eba49cd88a456e5e7a2d902f28186f17, MultiwallRechargeEndpoints 75932ab0c391ae32e8d3db6969a8e54d49e7dc61, RunCoverCertificate 978b9d2b4cb307e90d0b1efb4790b25bba7ee7a4. No independent Lean run of those blobs in this agent's environment.

## Exact folded RLE step

Use the LSD-indexed full pair sums q_i=d_i+d_(L-1-i), with true doubled center for odd L. Starting at carry c_0=0, emit e_i=(q_i+c_i) mod 10 and update c_(i+1)=floor((q_i+c_i)/10). Append the actual terminal carry if 1, then fold the resulting digits with their actual new length. For a homogeneous q-run of length n, the carry after its first digit is constant across the remaining n-1 positions. Thus emit one digit (q+c) mod 10 and n-1 copies of (q+c') mod 10. Exact compression needs only run merging and two-pointer folding. This makes extremely wide stocks accessible without digit expansion.

A candidate affine recurrence requires the same complete skeleton and center, nonnegative nonzero length drift, and uniform exact physical stepping over all k>=0 for the resulting affine run-length ray. Reject ambiguous comparisons, zero tests, and center parity. A successful universal return and safety would feed the existing RunCoverCertificate.macro_exists criterion, after Lean verification. No successful candidate was found.

## Paper lemma: inherited cores of extreme stocks

Let a folded row have a constant q in {0,18} at exterior-indexed positions a..b, and L be the actual digit length. The full pair-sum vector also has this constant on L-1-b..L-1-a. In either interval, every output digit strictly after its first element equals q/2, because q=0 resets the carry to 0, while q=18 resets it to 1. Let g in {0,1} be actual length growth. For each a+1<=i<=b-1+g, the indices i and L+g-1-i are inside those two strict interiors, respectively. Their output digits are both q/2, so their new pair sum equals q. This interval is inside the actual new folded half. Iteration yields the inherited q-core [a+T,b-T+G], if nonempty, for T steps and total actual growth G. Its length is n-2T+G, where n=b-a+1. Each step loses one or two cells, so a nonempty final inherited core implies nonempty intermediate cores.

Apply this to the retrieved 139-clock endpoint A58 · 18^(u+30) · M83 · 0^(v+32) · S40, center sum 2. In the thin entry P53 · 9^(u'+9) · W51 · 18 · revW51 · 9^(v'+9) · compW51 · 0, no 0 or 18 run has length >1, directly from the explicit arrays. Any actual reset from that endpoint to this entry satisfies

    2T-G >= max(u+29,v+31).

The actual lengths are 487+2u+2v and 452+2u'+2v'. Consequently G=2[(u'+v')-(u+v)]-35 and

    T >= (u'+v')-(u+v) + ceil(max(u-6,v-4)/2).

In particular no uniformly fixed-duration reset from all independent unbounded endpoint stocks to the thin entry exists. This does not rule out a variable-time reset or an individual return.

For a thick target entry with 18 reserve a' and terminal 0 reserve b', the necessary condition becomes

    2T-G >= max(u+30-max(1,a'), v+32-max(1,b')).

If the inherited 18 core has length >=2, it must fit into the target's sole long 18 reserve starting at folded index 104+m', where m' is the first nine-stock exponent. Then T>=46+m'. If the inherited 0 core has length >=2, it must fit in the sole terminal zero reserve starting at index 206+m'+a'+n', where n' is the second nine-stock exponent. Then T>=35+m'+a'+n'-u. Surviving cores cannot change color. These are necessary conditions, not sufficient conditions.

## Actual experimental observations

* 10,000 deterministic random checks of the RLE step against independent direct decimal digit addition; all passed.
* Reproduced the actual 139-step endpoint for (u,v)=(0,0),(1,7),(20,50),(100,2).
* Recovered the exact thick-loop drift (+6,-6,+6,-3) after 24 clocks, including a symbolic evaluation along the common affine ray (m,a,n,b)=(15+k,25+k,15+k,13+k), k>=0. This is a computational arithmetic check, not Lean evidence, and the negative drift prevents indefinite renewal.
* 23 selected entry/exit trajectories, horizon 1200, including u=v=10^12, found no nonnegative growing repeated-skeleton candidate.
* A C++ RLE scout tested 360 mixed-contact seeds (a=1..12,b=1..10,m=15,n-m in {-4,0,4}) through horizon 450: 162360 recorded steps, 1122 repeated skeleton encounters, zero growing candidate pairs.
* 4500 further random cap/stock/defect seeds through horizon 250. Combined C++ totals: 1280163 recorded steps, 1122 repeated skeleton encounters, zero candidates, 47 losses of the conservative Good predicate (not necessarily palindromes). Only bounded previous skeleton occurrences were retained; not an exhaustive no-return argument.

These results do not exclude variable-time, rank-changing, or nonlinear renewal. Next direction: split variable-time contact synthesis into cases according to the inherited-core inequalities, requiring actual extinction for a color change. A fixed-time cofinal thin reset is impossible by the paper lemma.

Serotine registration failed due to agent limit. Local Lean is absent. No proof of DecimalLychrelExistence and no new kernel evidence claimed.
