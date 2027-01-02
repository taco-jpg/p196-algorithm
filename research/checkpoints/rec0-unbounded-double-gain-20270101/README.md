# Exact arbitrary-gain two-clock rec0 spatial pump — 2027-01-01 Pacific

**Unresolved.** New parameter-uniform finite replenishment construction, not a temporal recurrence and not an all-time decimal witness.

## Current-source checks
Current main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 explicitly says there is no accepted decimal existence certificate. Requested adaptive branch README blob ef2c7ef41bc16eebf53f9f28aa21c4b6161d2f89 and adaptive_reference.py inspected; original rec0.tbl read from that branch. Prior consecutive-unit-gain checkpoint d4ee31ee87f39333f5cd215812f02fb9ec6e1d94 was read by exact commit (a guessed branch ref did not exist). Public search found no complete decimal witness. Serotine registration returned AGENT_LIMIT (409); private context unavailable, no other agent stopped, no impersonation.

## New constructive statement
For each t in {3,5,7} and integer e >= 2, there exist canonical symmetric coefficient centres X_e,Y_e of respective widths 40e+39 and 40e-1. Write P for the original rec0 template and F for ordinary reverse-add. The two consecutive exact transitions are

    P(t,1,X_e) -> P((t+1)%8,2,Y_e) -> P((t+2)%8,e+2,[]).

Both gains are real, +1 and +e. Both source centres are canonical. This is an arbitrarily large genuine reserve gain from just two clocks and initial reserve one. It extends the earlier unit-gain product by a spatial self-loop in the shared intermediate coefficient machine. It does not recycle X_e: the finite source consumes its stored centre.

## Exact proof method (paper/computation level)
At odd t the first edge is flat and the second is a growth edge. Use the prior inverse shared-centre carry product. First consume 20 source pairs generating the second W_(t+1) tile. Then consume 20 joint pairs matching W_(t+2), enforcing the same actual Y coefficient at the two machines and nonmatching first source tiles in X and Y. Both canonical mismatch flags are now true. The joint state records both actual inward carries, the previous right digit of each edge and both flags. The 20-column repeating block uses the same target tile and only genuine paired layers. For each t, an exact concrete path from the exterior reaches a joint state admitting a 20-column self-loop and a final 20-column tail (19 genuine pairs, one actual even singleton). The loop restores every state component; thus insert it r=e-2 times by induction. The last inward state meets both carry conditions and exact true centre parity. The coefficient halfwords are:
 
    X_e half = start.x ++ loop.x^(e-2) ++ tail.x
    Y_e half = start.y ++ loop.y^(e-2) ++ tail.y.

Mirror all except the last singleton. Literal blocks and states are in run.json. The first 20-pair block and final tail remain fixed for every e. No padded centre, nonphysical width, or independent projected seam is used. The final target is empty; maximal stripping is exactly the requested gain, by the two canonical mismatch flags and empty endpoint.

A second independent structural check of the exact weighted transfer shows v M = 62976 v at each of the three phases, where v is the canonical joint-state count vector after the first full joint block and M is the repeated block transfer. Support sizes 14,16,16. Because the transfer depends only on the retained joint state and not on absolute position beyond the first 20 columns, this is an all-repeat identity, not a fit to several tested counts. The concrete self-loop suffices for existence of each finite two-clock construction, independently of counts.

For every reserve q>=1 the rightmost reversed W tile has fixed outlet independent of input carry; the actual outermost normalized decimal digits are (LSD,MSD)=(7,1) on even phases and (8,9) on odd phases, as checked in outer_safety.json. Thus every template with reserve >=1 is nonpalindromic. Using the earlier exact one-step template identity, each next normalized reserve drops by at most one. After the two gain clocks at reserve e+2, another e+1 ordinary clocks retain reserve >=1. This yields at least e+3 ordinary transitions with no palindrome including the final state, for each e>=2. It is NOT a proof that a single finite seed survives all clocks.

## Executed checks
All three explicit parametric families reconstructed. For e=2,3,4,5,10,20,40 at each of the three phases: 21 literal seeds; 315 independent ordinary BigInt reverse-add transitions and 336 nonpalindromic states (including each initial state), including every intervening ordinary clock. Largest checked gain +40 on second step (cumulative +41), seed width 1757, 43 transitions checked per largest seed. Each state equals the reconstructed physical template value. Actual log run.json is exact output of the saved JS function body evaluated with the retrieved table. The eight outer checks were separately executed on that table.

Reproduction from repository root:
    node research/checkpoints/rec0-unbounded-double-gain-20270101/unbounded_gain.js > /tmp/rec0-unbounded-gain.json

Source/log commits e816d1900acbd4c31253521f27da4e208361250d, d84e8b6a1e738db3aa09f2a0db0af5703923da04, 919a8f65c1e05cc31e28f52cea66890e22fae150. Outer check reproduction: normalize reversed W from carries 0 and 1; assert equal final carries R; normalize B from 0 and reversed B from R, append any final carry, compare first low digit to last high digit. Normalize coefficients using divmod(coefficient+carry,10).

## Lean qualification
Local command -v lean, command -v lake, and listing ~/.elan/bin returned no available runtime. SpatialLoopDraft.lean (commit 0df5629a88473208fb75f7bf8c92c00e37b4213f) is an UNCOMPILED standalone Lean draft checking the literal t=3 local repeat and generic repeat induction. The explicit inward carry choices were independently validated in the tool before saving. No fresh kernel compilation or axiom audit, no claimed bridge from the draft to the original existence predicate. No main or accepted-proof edits. The draft contains no proof placeholders or nonstandard axioms.

The remaining obstacle is replenishment of the *centre*, not the reserve alone. Spatial repetition increases the initial finite stock, but the output is the same empty centre regardless of e. To close an all-time normalized return one must regenerate the stock, or obtain another exact recurrent family with positive net gain. No such temporal closure was found in this iteration.
