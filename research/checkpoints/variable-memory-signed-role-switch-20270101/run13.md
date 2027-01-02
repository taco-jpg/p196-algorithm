# Run 13 — all-stride same-next obstruction for Run12, with general two-lane gap criterion

2027-01-01 Pacific. Recovered main README/check.py/run12.md. Issue506 root and latest updated research issues explicitly remain unresolved; current MathWorld and public sources give no decimal existence proof. Serotine join rejected AGENT_LIMIT. No Lean executable. Paper theorem, not an inductive return.

## 1. Exact terminal integration and a universal two-lane gap

For a true L-digit positive integer N, let a_i be its physical digits LSD first. For rank u with L<3u, fold t_j=sum_k sigma^k a_(j+ku), where sigma=+1 for modulus 10^u-1 and sigma=-1 for 10^u+1. Divisibility is equivalent to the existence of integer carries t_j=10c_j-c_(j-1), c_(-1)=sigma*c_(u-1). Indeed telescope at 10; conversely start from c_(u-1)=val(t)/(10^u-sigma), use the low-digit divisibility recursively and the terminal identity. This is the exact signed residue integration, including closure, not an independently chosen carry tape. Equivalently these are the quotient coefficients after signed cyclic normalization. The maximum absolute carry is at most max|t|/9, from the cyclic recurrence.

If 2u<=L<3u, at least one residue has only two physical lanes. For minus, t_j in [0,27]; all c>=0 (a negative minimum is impossible by the recurrence, or use the nonnegative circular weighted average). Thus c<=3, but c=3 forces its predecessor to be 3 and t=27, propagating around the whole cycle and contradicting a two-lane residue. So c in {0,1,2}. For plus, t_j in [-9,18], |c|<=2. Negative -2 is impossible from the raw lower bound -9. Positive 2 requires t=18 and incoming 2, propagates back to the signed wrap, which would require a negative -2. So c in {-1,0,1}.

At any two-lane j, minus t_j is in {0,8,9,10,18}, since it lies in [0,18] and satisfies the carry equation. Plus t_j is in {-9,-1,0,1,9}, from the same argument with [-9,9]. Define b=(L-1-j) mod u. Two-lane j reflects to two-lane b, with the order of the lanes exchanged. For the true symmetric raw tape q_i=a_i+a_(L-1-i),
  minus: q_j+q_b=t_j+t_b belongs to M={0,8,9,10,16,17,18,19,20,26,27,28,36};
  plus: q_j-q_b=t_j-t_b belongs to D={0, +/-1, +/-2, +/-8, +/-9, +/-10, +/-18}.
These are necessary conditions for ANY physical digit split at the prescribed rank, not just the canonical p family. This is a stronger explicit restriction than just folding modulo9. In particular sums 25 and 29, differences -7 and -11, are forbidden. No claim of sufficiency is made; Run11's interval feasibility and actual recentered transfer would still be required for a positive construction.

## 2. Exclude all higher signed same-next repairs of Run12

Keep every Run12 parameter, s=4k+2>=10, L=3s-2=2h, Y=(10^(s+1)+1)P. Let q now be the actual reflected digit sums of Y, not the raw product defining Y. Exact symmetric product normalization carries occupy indices s+1..2s-4, as in Run12. Since q_product has p endpoints 4,5 and alternating odd digits9, physical normalization gives:
- q_0=8; q_b=18 for every odd b in [1,s-5].
- q_s=11 (raw product at s is 5, plus one reflected incoming carry).
- q_(s+1)=7 (raw product at s+1 is 13, two outgoing carries and one incoming).
- The true central pair q_(h-1)=q_h is even in [2,16]: both indices interior to the carry interval, their raw product is 9 plus an even-position p digit in [1,8], and both incoming/outgoing carries are 1.

Z=T(Y) is flat true width L, begins 9 and ends 8: the exterior q0=8 clears the initial carry and the next q1=18 forces a carry, while q_(L-2)=18 forces the final incoming carry. Every positive N with T(N)=Z has width L: a shorter predecessor must grow one digit and such growth always starts 1, a longer one is impossible as T(N)>N. Equal-width raw tapes are unique: difference of binary physical addition carries delta_i in {-1,0,1} satisfies q_i-q'_i=10delta_i-delta_(i-1); delta_(-1)=delta_(L-1)=0. Symmetry at i=0 gives 10delta_0=-delta_(L-2), so both zero. Repeating inwards forces all differences zero. Hence all same-next N have exactly q.

For any s+2<=u<=h choose j=s for even u and j=s+1 for odd u. Then b=L-1-u-j is odd, 1<=b<=s-5, and both j,b are in the two-lane interval [L-2u,u-1] (including u=h). Thus q_b=18 and:
  even u: q_j+q_b=29, q_j-q_b=-7;
  odd u: q_j+q_b=25, q_j-q_b=-11.
All are excluded by section 1. Both signs fail for every such rank without evaluating individual payloads or searching digits.

For h<u<=L, there is a nonempty single-lane central interval [L-u,u-1] containing h-1,h, invariant under reflection. For u<L there are at most two lanes. Minus has c in {0,1}: the bound 2 would force every raw t=18 and every carry 2, impossible with a single lane. Plus has c in {-1,0,1} by the two-lane raw bound. Within the contiguous single-lane interval t_j=a_j in [0,9]. The recurrence permits only all 9 (carry1 persists), all zeros (carry0 persists), or an initial 1 followed by zeros (incoming -1, then carry0; plus only). This holds also when the interval starts at j=0, using the signed wrap. Since its length is at least two, the central reflected sum is in {0,1,18}, contrary to q_(h-1) even in [2,16]. For u=L the same argument uses only single lanes and the carry bounds still hold. For u>L the modulus exceeds N. Therefore for all u>s+1, neither signed factor divides ANY N with T(N)=T(Y).

This strengthens Run12's literal exclusion at Z to an all-stride exclusion of same-next repair at Y, including arbitrary physical signed overlap carries and alternate digit splits. Does not exclude same-next repair at Z itself (different raw tape), nor eventual higher rank after further real steps. Does not rule out any Lychrel seed.

## 3. Pivot and precise return task

The universal two-lane gap gives a direct symbolic design constraint for the noncanonical p route. For a new target with 2u<=L<3u, impose M or D membership on every two-lane reflected residue pair before solving the Run11 digit intervals. In particular change the boundary pair (11,7) or the odd exterior 18 stock of Run12; merely changing its even payload cannot pass. Independently derive the actual next tape of Z and test delayed higher-stride repair with these constraints, then use README section1 recentered identity and section2 terminal signed prefix closure to find a positive macro with larger quotient and repeatable safe head/center. Do not repeat the now excluded immediate repair or enlarge grids. No global return yet.

Evidence: run13_check.py uses actual integer reversal for five selected widths, tests exact parity and central witnesses and the small local carry alphabet. No finite seed search. Local execution PASS for all five groups; SHA256 8617a4a81f78f80853aaa60f40ff6d9083851dab3517fe2bda0c9cf91562b326, Git blob 69c0bb4d29c202f4601a921c5076a8bf70f3561a. Lean 4.19 unavailable; no formal acceptance, no existence claim.
