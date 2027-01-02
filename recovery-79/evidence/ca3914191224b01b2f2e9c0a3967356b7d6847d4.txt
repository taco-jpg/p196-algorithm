# Inverse GF phase factorization and unavoidable long-period bridge

2027-01-01. Paper proof and executed exact finite arithmetic, not Lean-checked. Continues moving_center.md; P196 remains open.

Fix a full period T=2n under strict GF, indexed at fixed physical coordinates. Write I_t=(q,a,b,u,v), where a,b are outer low and inner high inputs and u=[q+a>=10], v=[q+b>=10]. Adjacent outer O_t must satisfy u_O=a_I and b_O=v_I. At even t (G) require g(I_t,O_t)=q_(I,t+1); at odd t (F) require f(O_t)=q_(O,t+1), with f,g as in moving_center.py. The other G equation, for O itself, is deliberately left for the next outer column (or the true head). This is exact open-port extension, not a closed cap.

## Factorization

For fixed I, each pair (O_(2j-1),O_(2j)) is independent, indices cyclic. At even phase define H=q_(I,t+1)-q_I+10u_I-v_I-a_I. Then q_O-10v_O=H, v_O=[q_O+b_O>=10]. Thus H in [-1,9]. For fixed b_O and u_O there is at most one even coefficient q_O: two possibilities would differ by 10 and have opposite u_O. Only a_O may remain free. At odd phase, f(O)=y (next even coefficient), so a_O=(y-b_O) mod 2, and q_O=(y-a_O-b_O)/2+5(u_O+v_O). There are at most two choices differing by 5; enforce range 0..18 and both genuine carries. The full open-port expansion is exactly the Cartesian product of at most four options per pair, without enumerating all temporal profiles.

For all ten shifts of the length-10 traveling tile of moving_center.md, cyclic low/high carries are unique in each row. The fixed coordinate schedule uses j+floor((t+1)/4) mod 10. At each shift, two pair lists have size one, eighteen have size two, so exactly 2^18 open-port adjacent profiles. Each even coefficient is forced. The entire first layer's even-phase row has minimal period 20 GF pairs (40 clocks), no smaller divisor.

## Two-layer obstruction

Let B_j be the exact pair list (O_(2j-1),O_(2j)). The possible even-phase coefficient at the second outward column belongs to D_j: enumerate Y from the second projection of B_j, Z from the first projection of B_(j+1), and A with b_A=v_Y, u_A=a_Y, g(Y,A)=q_Z. This is an overapproximation of a genuine second outward column because no F closure there is imposed. Therefore exclusion is sound even for unrestricted other carries. At offset zero the 20 domains are:
[2]; [5,14]; [9]; [9,18]; [18]; [9]; [0,5,9,14]; [0]; [9]; [4,9,13,18]; [16]; [4,13]; [9]; [0,9]; [0]; [9]; [4,9,13,18]; [18]; [9]; [0,5,9,14].

For each proper divisor d=1,2,4,5,10 of 20, some residue class r has empty intersection of D_j over j=r mod d. For d=4, ALL four intersections are empty. Verified for every tile offset, also for the forced first-layer domains. Thus both adjacent outward columns must have primitive 40-clock G-phase coefficient period in any 40-clock returning cap. No 8-clock periodic cap can end immediately adjacent to this tile or separated by one intermediate column. The first three forced prefix columns of an actual infinite strict-GF orbit have period eight, so at least two additional long-period columns are mandatory before this tile begins. This excludes every shorter bridge regardless of tile stock, digit splitting or internal signed representation; it does not exclude longer bridges. The previous cap cannot be repaired by one local adjustment.

The factorization is an exact solver reduction for arbitrary even periods and can be iterated as a constraint system rather than a Cartesian materialization. Next: find an actual long-period bridge with outer terminal and moving true center, or an invariant forbidding collapse to the 8-clock prefix at all outward depths. The two-column exclusion does not imply the latter. No new literal all-time seed or new kernel-checked theorem is claimed. Lean not installed; Serotine registration rejected AGENT_LIMIT. Root README and CURRENT_STATE still deny an accepted all-time certificate.

Replay: inverse_period_bridge.js (standalone Node), executed in JS plus independently checked in Python. All ten shifts, two projected layers and five proper divisors passed. No finite orbit horizon used as evidence of existence.
