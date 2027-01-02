# Exact shared-centre consecutive rec0 gains — 2027-01-01 Pacific

**Unresolved.** No accepted decimal Lychrel witness, complete positive-gain normalized-centre cycle, or new kernel-checked theorem. This checkpoint is a new separate branch based on the preceding short-core checkpoint b3a9fa8e4d7bc1f9d1df055e0a988229c5cfc36f. No main or accepted-proof edits.

## Sources and status check

Inspected main commit 7934083926efbd610c3e497ccb89d9640ef342a2 and main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275, which explicitly labels decimal existence unresolved. Read the requested saved adaptive branch README blob ef2c7ef41bc16eebf53f9f28aa21c4b6161d2f89, adaptive_reference.py blob 708b8f7bdbe586bc6172c08bc21d6e7bb9d954bf, the preceding short-core README and short_core.js, and the preceding replay.json blob 3e1f377a42eaf0318edac80c27ab4157b68bfe1f. Original main rec0.tbl blob 968a6542a3b723e30f91e9d016e7332e945943e1. Private Serotine status authenticated as the authorized owner workspace, but new agent join returned AGENT_LIMIT (409); no private session, private messages or peer claims were accessed and no other agent was stopped or impersonated. No exhaustive claim about current private research. Public search did not identify a decimal witness.

## Exact constructive product

Use original phase data and actual advance from the saved adaptive checkpoint. Write canonical symmetric centre C, true even coefficient at its singleton if odd, and original signed reserve increment k-1 where k is the maximal number of matching new W tile pairs removed. An increment of exactly +1 means exactly two pairs stripped. Let g_t be the actual growth bit (alternating 1,0), m=20, and suppose two consecutive unit gains reach canonical Z from X via Y. Their exact lengths are

    nY = |Z| + 40 - g_(t+1)
    nX = nY + 40 - g_t.

For either edge the unstripped coefficient word is pair(L_t ++ norm(C,A_t) ++ e_h ++ M_t), where e_h is the actual right tile digit normalization for guessed carry h, checked to have correct right outlet. The first 20 output coefficients must equal W_(t+1), independent of source C except for h. The next 20 must equal W_(t+1) again. The remaining output is the whole canonical next centre.

Read symmetric source C inward. In state (l,r,v,f), l and r are the incoming low carry and required high outgoing carry, v the previously emitted right digit, and f the mismatch flag against the first source tile. At a paired layer choose x in 0..18 and inward right carry ri in {0,1}; require floor((x+ri)/10)=r. Let dl=(x+l) mod 10, dr=(x+ri) mod 10. The output coefficient is dl+dr in flat phase and dl+v in growth phase. Advance the state to (floor((x+l)/10),ri,dr,f or mismatch). At the true odd source singleton choose even x, require its actual carry exits r, and emit 2*d (flat) or d+v (growth), d=(x+l) mod 10. At even source growth, enforce meeting carries and emit 2*v for the true output singleton. At even source flat, enforce meeting carries with no extra coefficient. For n>=40 canonicality is precisely mismatch in the first 20 pairs. For smaller n canonicality is automatic.

The new product consumes the **same intermediate coefficient** as the source coefficient of the second inverse machine and the required output coefficient of the first. No independent projections are joined. Initialize the first machine after its 20 paired layers producing the second fixed tile; initialize the second machine at its actual outside carries. Propagate through every independent coefficient of Y and both true centre conditions. Aggregate counts only over identical paired carry states and retain a concrete prefix history for reconstruction. Given X, physical normalization and carries are unique, hence accepting histories count distinct X rather than incompatible carry guesses. Canonicality of X,Y,Z guarantees maximal stripping is exactly two for each step. The explicit reconstructed representative is checked with actual advance and independent BigInt reverse-and-add.

## All-width scoped obstruction

For nY>=41, nX>=80, so both inverse machines must pass the same first 20 genuine paired layers of Y, independent of the remaining width. The finite product counts canonical-prefix states as follows:

| Start phase | Surviving joint states | Prefix histories |
|---:|---:|---:|
|0|0|0|
|1|0|0|
|2|0|0|
|3|14|82944|
|4|0|0|
|5|16|125952|
|6|0|0|
|7|16|125952|

This is a necessary prefix test, not a claim that every retained history closes. The exceptional nY=39,40 imply |Z|<=1; all such symmetric true centres were included in the exact short-centre enumeration. No other start phase succeeded. Concrete completed products exist for phases 3,5,7. Therefore within this exact rec0 normalization, consecutive **unit** gain pairs occur only at phases 3,5,7, and three consecutive unit gains are impossible (their overlapping pair starts have opposite parity). This conclusion is a paper-level reduction supported by the exact finite product calculation; no Lean proof yet. It does not exclude gains larger than one, separated gains, nondepleting cycles, other bulk families, or decimal Lychrel existence.

## Actual executed results

* 3,069 target tests: exhaustive true centre widths 0..3 (1,760 tests, 66 successful); 34 preceding double-gain targets (15 successful); deterministic sample of 1,275 larger targets (78 successful).
* 159 distinct representative sources yield exact consecutive +1,+1 at ordinary times 1,2. 318 independent first-two-edge BigInt comparisons.
* 15 of these reach a third positive edge at ordinary time 18 (7), 20 (6), or 26 (2). No trace exceeds cumulative +2. No exact normalized cycle found.
* Independent full decimal replay of all 159 representatives for 162 ordinary steps, at sufficient literal reserve: 25,758 transitions and 25,917 positive nonpalindromic states, including endpoints. Every state matches its full template integer; minimum reserve 1. Every intermediate ordinary time is checked. Literal seeds, all gains and maximum cumulative gain are saved in replay.json. This is finite replenishment evidence, not all-time safety.

## Reproduction and qualification

From repository root, with the original table and prior replay present:

    node research/checkpoints/rec0-double-gain-product-20270101/double_gain.js > /tmp/double_gain.json
    node research/checkpoints/rec0-double-gain-product-20270101/replay.js calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl /tmp/double_gain.json > /tmp/double_gain_replay.json

Actual outputs of the same JS function bodies executed on retrieved input are retained in run.json and replay.json. Node is the reproducibility command, not a claim that these commands were locally run. Source/log commits 3da5903db85c43e3df04ed234320616aa9b32607, 2b9f189fa6dc0616a59620b71b179b07bb5ff31e, 7afe580927f31862d0c1bb5a9cd0a6ba68b01e03, 65fb7948b5fb38499919be787aed3c1ee2c5de31. Local command -v lean, command -v lake, and ~/.elan/bin listing yielded no Lean runtime. No new Lean compilation, kernel replay or axiom audit. No solver result or finite trajectory is promoted to an all-time proof.

Next: generalize the paired transducer to variable additional whole tile strips and to shared intermediate phases with zero/negative gains, aiming for a genuine recurrent nondepleting cycle, not merely additional finite gain counts. The original exact positive-gain recurrence requires T=80e with e>0.
