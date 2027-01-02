# Variable-cut autonomous exterior and flat-pop renewal (2027-01-01)

**OPEN. No decimal Lychrel seed. Paper derivation and executed computations, not Lean verified.** Read current main README (blob 883cd9f73b9cb847899faca442af6a76dc0c1275), required free-calendar-periodic-quotient-20261231 README (blob 6a3479530600c012fd178632b52cd794058515f7), and prior all-period bisimulation checkpoint. No accepted existence proof reported.

## Exact moving-cut construction

Represent full symmetric coefficient row (units first) as H 9^k C 9^k reverse(H), where H is canonical (no trailing 9, first coefficient positive if nonempty) and C is a genuine symmetric cap, stripping outer 9 pairs and retaining its optional even center. Require opposite carries p,1-p through both stocks. From H, normalize forward with incoming 0; this uniquely determines p. Normalize reverse(H) with incoming 1-p; its final carry uniquely determines growth g. Write the two aligned emitted digit words A,B in outer-to-inner order. Flat output head is A+B pointwise. Growth output head is (A appended 9(1-p)) + (1 prepended B), then strip trailing 9. This is autonomous, independent of C and k, as long as the opposite-port guard holds. For empty H, p=0,g=1, next H=[10]. Cap transition is the preceding exact cap normalization with incoming p, outgoing 1-p and appended 9p on growth. The cap must independently require the same p and remain a genuine cap. For k>=2 the cuts are physically separated, and the equations hold uniformly, not just for tested k.

Let H_t have length h_t, C_t length c_t counting all coefficients (including the actual center), and r_t=(c_t+g_t-c_(t+1))/2. Exact reserve update is k_(t+1)=k_t+h_t-h_(t+1)+r_t. The complete coefficient word's length increases by exactly g_t. A genuine closed head+cap cycle with positive growth has positive gain sum(g)/2. NonBad holds at every phase with stock present: 9 outside {0,11}, and opposite port implies a high coefficient in head (p=1) or cap (p=0). Realize the first coefficient row by actual decimal digits and take its first ordinary image as seed. Induction would give all-time safety under an unbounded physically guarded renewal.

## Unbounded head route, not requiring a periodic normalized word

For nonempty canonical H, last coefficient q is not 9 and p=1 iff q>=10. On EVERY growth step the appended last coefficient equals q+10(1-2p), hence is not 9: h increases exactly one, and next p=1-p. For empty H the same growth/p flip holds. On flat, h decreases by the number s of stripped terminal 9s (possibly zero). The pre-strip last coefficient on flat is 2(q-10p)+l+1-p where l is the incoming low carry at that coefficient. Thus the first deletion on flat requires q=4,l=0,p=0 or q=14,l=1,p=1. Further deletions are exact physical trailing-9 strips, not assumed bounded.

Let G_t count growth clocks before t and S_t count stripped head coefficients on flat clocks. Then h_t=h_0+G_t-S_t and
k_t = k_0 + S_t - G_t/2 - (c_t-c_0)/2.
This is an exact resource criterion: a synchronized infinite autonomous head and genuine cap trajectory admits a finite starting reserve staying >=2 iff G_t+c_t-c_0-2S_t is bounded above. In particular with a bounded cap, flat-pop credit must offset at least half the cumulative growth up to a bounded deficit. This allows genuinely nonperiodic heads with increasing length, unlike a fixed-width exterior search. No such infinite trajectory has been constructed. A finite prefix or favorable average without bounded deficit is not sufficient.

## Executed evidence

- Exhaustive head graph H<=4: 123462 states, 61731 internal edges; no growing SCC.
- Exhaustive head graph H<=5: 2345778 states, 1172889 internal edges; no growing SCC. This excludes any bounded canonical head of width <=5 with any compatible cap and any positive temporal period, within this architecture. It does not exclude larger or unbounded heads. The cap graph is not the bottleneck here.
- Autonomous head scout, 2000 seeds of widths 1..80, horizon 400 and max width 160: 630143 visited clock states, 1796 width cutoffs, 204 time cutoffs, zero cycles. This is not an exclusion.
- Independent controls: 255294 full expanded physical transitions across three reserves (3,8,15), 51070 variable-width head transitions among 85098 accepted samples. Exact ordinary integer reverse-and-add comparison and nonpalindromicity passed. Reserve increment frequencies -1:48841, 0:32245, +1:3731, +2:253, +3:25, +4:3.
- Positive control: known P53 recovered head from preceding bidirectional checkpoint artifact positive.log, canonical widths [51,52,52,52,52,53,52,52,52,53,53,52]. All 12 autonomous physical head transitions match its original calendar. No compatible cap asserted. Bounded canonical head cycles can also be padded to fixed maximum width; the new benefit is deterministic decomposition and the unbounded-head credit criterion, not an assertion of new bounded-width expressive power.

## Reproduction

Python 3:
    python search.py 4 3
    python search.py 5 3
    python controls.py
    python scout.py 2000 400 160 3

Local executed Git blob hashes: search.py 10fc7b694d7e735c35d54d3471302848a206071d; controls.py 3f216c39e7f2864f26148edbd5e0d3dc27ec9e60; scout.py aa4c7b2b8ada46c5aa58f8945c0d8a81fa136375.

No Lean/Lake executable available locally. Serotine status authenticated but no free slot disclosed, so no registration attempted. Next constructive target: a symbolic flat-pop return with bounded credit deficit, allowing an expanding autonomous head and mixed temporal cap. Do not widen the finite head grid as a substitute for all-time renewal. No existence or general impossibility claim.
