# Autonomous-calendar centered-stock lifting and exact seam cancellation

2027-01-01. Independent P196 research. Intake latest commit search: 68b70101e1443aa990f4b009931bf92514a16f45; later main fetch a38d2a280ac20da40f88233dc23943ea6f53feae. README says no accepted all-time decimal certificate. Reviewed terminal-scalar-front-20261231.md at 2988f90fd609a1841e5451016ae96a8bb506e15d and unchanged LychrelDigitSums.lean lines 116–138. No existence witness and no Lean kernel verification.

## Exact finite reduction
State: a positive-first-coefficient folded head h of depth d, primitive periodic tile q of spatial period p, and physical reflection axis K=N-1 modulo 2p, with actual decimal width N. Require q_i=q_(K-i mod p) and, for even K, q_(K/2 mod p) even. The genuine center digit is then half that coefficient. Choose N sufficiently large for at least two full unaffected tile periods before the center.

Since a primitive p>1 tile has some coefficient not nine, its carry map around a period is constant in either direction. Unique cyclic low and high emitted digits u_i,v_i give next tile b_i=u_i+v_(i-g mod p), where g is the ACTUAL final decimal carry and the new axis is K+g modulo 2p. Reflection guarantees the true center. For an unknown high carry port x at the inner head cut, the exact head update determines g using high input x and low input zero. The relaxed product permits both ports without fixing a calendar or temporal period.

Spatial recurrent-core lift: construct depth-one states, recursively delete vertices with no incoming or outgoing edges, extend each retained state by all 19 possible coefficients, then reconstruct edges and prune. Any physical return projects to a closed walk at each shorter depth, because only the inward high carry is needed to update that prefix. Thus this deletion cannot remove a physical cycle. The retained graph is an in/out core, not necessarily an SCC. This is NOT a depth-unbounded theorem.

Exact seam filter: the actual high port equals the cyclic high outgoing carry at the first tail column. Compute head normalization and then the first tail period with the head's real low outgoing carry. On G use the actual previous high digit from the head. Require equality of the output pair sums to the cyclic tile output, not independent port or digit equality: low/high digit discrepancies can cancel at a G seam. The first full period resets the low carry; subsequent periods and the actual center agree exactly. Test digit inequality anywhere in the head, first tail period, or unaffected body. This proves next-step nonpalindromicity, including both actual center parities. Each state has at most one physically safe successor. A physical cycle would yield a genuine seed by taking sufficiently large N and starting with its first ordinary successor. Axis return forces growth count divisible by 2p; positivity and strict increase imply positive growth for a real cycle. An infinite trajectory with bounded head depth and eventually fixed primitive p would induce an infinite path in this finite graph and hence contain a cycle. Variable head width bounded by d can be padded with body. No conclusion for unbounded head or changing spatial period.

## Executed results
No exact safe cycle in any completed instance. Intrinsic body mismatch mode: p3 through depth8, p4 through depth4, p5 through depth6. Full safety mode allowing head/first-period mismatch: p3 and p4 through depth3. These exclude all temporal periods within the specified architecture, not just bounded times. The next lifts beyond these resource caps were not completed.

Summed counts: 15,613,436 relaxed vertices, 1,189,800 exact safe seam edges. 24 projected mixed-calendar cycles, 892 edges, of which 171 individually match the physical seam and safety; no full physical cycle. Example projected p3 depth8 T24, FFFG repeated, head (1,5,10,11,5,9,12,8), body (6,6,12), K=4, six growth clocks; seam fails. A projected p5 depth5 T34 also permits both consecutive growth and flat runs and would have ten growth clocks, but fails the physical seam. Neither is a witness.

Independent literal integer checks: 38,938 primitive random rows, 20,600 actual growth events, 19,602 odd outputs, 11,075 exact full tail matches including true center, 959 G cancellation cases with a strict port/digit discrepancy. All predictions matched the literal ordinary addition. Independently replayed all 892 displayed projected-cycle edges.

## Reproduction
Compile g++ -O3 -std=c++17 lift.cpp -o lift.
Run: for p in 3 4 5; do ./lift $p 8 4000000 > p$p.log; done
Then: for p in 3 4; do ./lift $p 8 4000000 1 > p$p-headsafe.log; done
Run python verify.py on the logs.
Executed lift.cpp SHA256 8f69893a71b423539c2c94f0d883bb22f63d3188c38164bb769b32b85e4f15cd; verify.py SHA256 b37468fa07d53dc4861f2565b05a8b43f36813adb47d9ae121120581b8ca6bb5. Full local archive includes logs and report. No Lean or lake executable present; no kernel claim. No admitted theorem or custom axiom.

Next: symbolic relation on carry and body states and moving head/stock interface with proved nonnegative cumulative reserve. Preserve the exact cancellation filter; independent strict port equality is unnecessarily restrictive. P196 remains unresolved.
