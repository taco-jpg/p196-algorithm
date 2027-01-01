# Anti-complement wall lattice, January 1, 2027

Status: paper proof and executed computational checks; NOT Lean-checked and NOT a decimal existence proof. Intake latest listed commit f49446d2c6df3758096ea76fd60b8773f7746977, README unresolved; reread terminal-scalar-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d and multiclock-scalar-erasure-20270101.

## Exact covariance and all-time resource criterion

For a local folded coefficient profile ...s s p t t..., with even s, t=18-s, canonical finite p, require p_i+p_(len(p)-1-i)=18. Empty p is allowed. Its anti-complement axis is K=2a+len(p)-1, a the first collar coordinate. Both carries in each uniform scalar tail reset to floor(s/10) or floor(t/10). Let u_i,v_i be the emitted digits under ascending and descending normalization. Actual F gives q'_i=u_i+v_i; actual G gives q'_i=u_i+v_(i-1) away from physical ends. Complementing coefficient q to 18-q and bit c to 1-c complements emitted digit d to 9-d and outgoing bit. Reflection interchanges directions. Thus u_i+v_(K-i)=9, v_i+u_(K-i)=9. F preserves the anti-complement axis K; G moves it to K+1. New scalar s'=2*((s+floor(s/10)) mod 10), t'=18-s'. Canonical trimming yields another anti-complementary collar and exact identity

    2(a'-a) = g + len(p)-len(p').

Three scalar sentinels on each side suffice for the exact local update (carry reset, one-column shift and background identification). This holds for empty collars, parity change, negative displacement and arbitrary common actual F/G calendar.

Glue any finite ordered array of such walls between alternating scalar stocks, with actual head length H and actual even/odd full-width indicator e. The terminal scalar stock has j pairs and raw center equal to that scalar if odd, absent otherwise. At every real clock, folded width grows by (g+e-e')/2. Subtracting exact collar positions gives these resource invariants for internal gap k between collars L,R, terminal gap j after collar L, and outer gap k0:

    2k+L+R = constant,
    2j+L+e = constant,
    2k0'+L' = 2k0+L+g-2(H'-H).

All internal and terminal gaps therefore stay separated for sufficiently large *finite* initial gap invariants whenever the walls stay bounded. The actual central digit is correct, including G parity transitions. The only remaining stock debt is sup_t(2(H_t-H_0)-G(t))<infinity, where H evolves under the exact scalar-cut outer head with its own actual clock. At least one pair in each complementary scalar background guarantees a coefficient >=10 and a coefficient neither 0 nor 11. The original two next-palindrome exclusion patterns are impossible. Realize pairs with leading digit min(q,9), other digit q-min(q,9), and actual central digit equal to raw center/2; take first ordinary successor if necessary for time-zero safety. This is a conditional all-time existence construction, without a separate center-return or internal recharge premise. No coherent outer head has been supplied.

## Exact new 18-clock local cycle

Starting s=12 and alternating with 6, use clock word 010101001010101001 (8 overflows), with the following canonical collars, one per clock:

```
10 6 9 12 8
1 14 9 4 17
7 6 4 14 12 11
5 15 12 9 9 6 3 13
11 11 9 2 9 16 9 7 7
4 3 9 6 9 12 9 15 14
10 7 12 15 16 2 3 6 11 8
1 16 5 12 13 5 6 13 2 17
3 12 12 5 7 11 13 6 6 15
8 12 9 6 10
17 4 9 14 1
11 12 14 4 6 7
13 3 6 9 9 12 15 5
7 7 9 16 9 2 9 11 11
14 15 9 12 9 6 9 3 4
8 11 6 3 2 16 15 12 7 10
17 2 13 6 5 13 12 5 16 1
15 6 6 13 11 7 5 12 12 3
```

Maximum collar width 10, net displacement +4; its pointwise complement is also recurrent. Arbitrarily many alternating walls are thus conditionally nondepleting, with actual center and safety. Independent direct ordinary integer embeddings use a separately chosen physical exterior guard at each slot, not a single recurrent guard.

## Exterior compatibility and graph scopes

Half-collar graph seeded every canonical width0..4 at each scalar phase, both F/G, width cutoff18 and state cap1,500,000 per scalar cycle. Three runs: 4,500,000 discovered states and 4,742,628 retained labelled edges. Cyclic cores (vertices/edges) 6/12:2767/3013; six-phase 2,4,8,16,14,10:3951/4500; extremes:0/0. Outgoing edges were omitted at caps: no all-width claim. Compose cyclic graph with actual exterior prefixes, allowing only unknown high input bit at their last cut. Low input zero and actual leading G bit/digit fixed. An infinite trajectory in a finite graph eventually remains within a cyclic SCC; for each fixed depth, a bounded-width wall eventually moves beyond that depth because its displacement identity and unbounded genuine growth count hold. Cyclic SCC projection retains every such infinite trajectory eventually.

Six-phase saved graph: 206 cyclic states at depth1,24 at depth2,0 at depth3. Thus no infinitely separated trajectory confined to this particular saved wall graph, even with unbounded exterior width or nonperiodic clock. Other wall states are not excluded. 6/12 saved graph: after depth2 the entire recurrent wall projection is one 18-vertex directed cycle (the literal one above); this projection persists through depth13. Its clock is two repetitions of a 9-clock word.

For that cycle, actual bounded padded exterior of width K requires high cut r=floor(s/10), the exact prescribed overflow, and first extra seam coefficient equal to s'. The exact graph is a partial deterministic map. Indegree-zero peeling removes all noncyclic states. Unknown-cut cyclic states may be extended one column to retain every possible actual infinite trajectory. Complete arbitrary-period bounded-head search through K=15: at depth15, 7,536,008 candidates, 14,348,800 relaxed labelled edges (with high-bit multiplicity), 1,847,278 exact edges, 2,176,000 relaxed cyclic vertices, no exact cycle. Width16 would require 41,344,000 candidates and was not entered. No head with eventually bounded normalized width <=15 can drive this cycle forever. Fixed joint T18 forward/reverse paths were resource-limited. Distinguished-root bidirectional search reached combined 8,000,000 states (6,872,248 forward and 1,127,752 reverse) without a meeting. This is not an all-width exclusion.

## Executed verification

28,443 ordinary decimal additions, 85,999 local wall transitions, 14,087 odd source widths, 14,936 actual G clocks. Compared independent decimal string reversal/addition to entire folded output, actual center, physical overflow and every gap identity; every output nonpalindromic. 144 additional full integer embeddings of the literal cycle's edges, with one/two/three/eight walls and both actual center parities. All passed. Python SCC counts match compact C++ counts at depths2..13. No Lean executable available and no claimed kernel acceptance. Full source and executed logs are preserved in the local archive p196_anticomplement_wall_20270101.zip delivered with the report. Next: actual head for the retained nine-clock calendar with bounded cumulative stock debt, or other bounded complementary walls with compatible physical calendars.
