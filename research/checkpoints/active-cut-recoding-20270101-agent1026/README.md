# Active-cut recoding / localized carry budget (agent 1026, 2027-01-01)

Status: analytic partial result, no decimal Lychrel witness. Lean draft not compiled. Main at intake dc0f564a7888021b5ea0c7ee66aa3fb2b6f9b3c6; source draft b05bf36e8ad1eec6fd6d80dc83d64815af4c45dc. The supplied archive 7b155fe1ce0bd196c3b01e5f7a348d15fcf92653 was not retrievable as a commit (API 422). No claim to have audited it.

## Exact full-word recoding

Use units-first digits d_i at true width L, q_i=d_i+d_(L-1-i), c_0=0, c_(i+1)=floor((q_i+c_i)/10). The output digit s_i=q_i+c_i-10c_(i+1), and growth g=c_L is either 0 or 1. Set A_i=c_(i+1), B_i=c_(L-i), X_i=q_i-10A_i+B_i, Y_i=q_i-10B_i+A_i. Reflection gives Y=reverse(X). For q_i !=9, A_i=B_i and X_i=Y_i=q_i-9A_i. For q_i=9, the complete possibilities for (X,Y) are (9,9),(0,0),(-1,10),(10,-1).

G (g=1): q'_0=X_0, q'_L=Y_(L-1), and q'_i=X_i+Y_(i-1) for 0<i<L. This follows by adding s_i and s_(L-i), using q_(L-i)=q_(i-1). Equivalently the entire q' polynomial is X(z)+zY(z), not a fixed-middle insertion or complement.

F (g=0): q'_i=X_i+Y_i+A_(i-1)-A_i+B_(i+1)-B_i, with A_(-1)=B_L=0. This follows by adding s_i and s_(L-1-i). Thus F is an exact local sum plus carry divergence. Actual center is included because the full symmetric q word is used; when L is odd the center is twice a genuine digit, not an independently chosen symbol. Only G appends a digit, and two G clocks add one folded pair.

Summing either rule gives sum(q')=2sum(q)-18sum(c), where the sum over c includes the final carry. The checker tests these identities on 100,000 consecutive positive integers and 10,000 deterministic random positive integers of widths 1..200. This is a diagnostic only.

## Moving-cut causal cone (localized refinement of existing CarryHistory)

The foundation already proves global identical-carry history injectivity after five F clocks. Do not count that theorem as new. Localize it as follows. Take two physical pair-sum trajectories of common true width at each considered time, sharing the actual growth calendar. Write D_t(j)=q_t(j)-r_t(j). At any interior column where the four carries in the applicable exact equation agree, F gives D_(t+1)(j)=2D_t(j); G gives D_(t+1)(j)=D_t(j)+D_t(j-1). No agreement elsewhere is needed.

Fix a and T with a+T strictly interior at the initial width (hence at subsequent widths). Suppose D_0(j)=0 for a<=j<a+T, but D_0(a+T)!=0. Consider the triangular strip of update sites (t,j) with 0<=t<T, a+t+1<=j<=a+T. If there is no discrepancy in the four carries used by each such site, induction yields D_t(j)=0 for a+t<=j<a+T, and D_t(a+T)=2^f(t) D_0(a+T), with f(t) the number of F clocks before t. If f(T)>=5, this contradicts |D_T|<=18. Therefore at least one of the four physical carries differs at an update site in this strip. This is an exact local necessity for arbitrary nonstationary common calendars, not a finite cap search.

For m marked differences with disjoint physical carry neighborhoods of their triangular strips (include reflection, one-column halo, and true width at each time), at least m distinct carry discrepancies must occur over the horizon. If a proposed recoding permits at most B differing physical carries per clock across these two payloads, m<=BT. The result does not rule out bulk substitutions in which carries differ throughout the payload, asynchronous widths, or correlated payloads without separated perturbations. It is not a universal bound on the number of markers in an individual trajectory.

There is a separate exact whole-mass necessary condition: for two trajectories with at most B differing carry counts per time, DeltaM_(t+1)=2DeltaM_t-18DeltaC_t, |DeltaC_t|<=B. Since widths grow at most linearly in t, |DeltaM_t| grows at most linearly. Dividing the iterated identity by 2^t and taking the limit yields DeltaM_0=18 sum_{j>=0} DeltaC_j/2^(j+1), so |DeltaM_0|<=18B. This applies even to asynchronous widths if the carry count difference is bounded, rather than requiring coordinate alignment. This excludes only families that encode arbitrary unbounded mass differences through bounded carry-count variation, not general global recoding.

## Constructive pivot and missing endpoint

A payload alphabet u in 1..9 with q in {u,u+9} (exclude q=9 in the immediate identity and enforce q<=18) illustrates the danger: G merges ordinary sites with the same reduced value X=Y=u; their high/low carry tags disappear from the bulk. F can instead encode tag differences in the carry Laplacian. Consequently a successful nonuniform code must use multiple reduced symbols or opposite-port q=9 sites, with globally distributed physical carry recoding rather than passive cut labels. It must replenish the cut stock under the true head calendar and retain a genuine center. Neither a closed such family nor a finite root is supplied. No claim that the conditional impossibility establishes existence. No fixed-cap enlargement, signed K append, complement-phase search, rational-polynomial search or stationary-period scan performed.

## Reproduction and verification

MovingCut.lean.txt is an uncompiled candidate using existing Foundation next_column_* theorems and a local triangle induction. Lean 4.19.0 is absent from the available runtime; github.com DNS unavailable from the local container. No official replay or endpoint axiom audit exists for this draft. Do not merge it as verified Lean or call the research goal solved. The Python checker is a diagnostic, not proof evidence.
