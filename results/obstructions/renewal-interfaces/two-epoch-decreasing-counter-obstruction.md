# T02MovingQDecreaseObstruction

Label: PAPER PROOF (exact affine carry kernel; not Lean-verified).

Missing-lemma contribution: an all-width obstruction to q-decreasing 240-step endpoints from the rooted R18 phase-4 J24/C3 family, under the R36 charge and X45 seam/centre length invariants; this redirects the search away from that root.

Scope: all 30 U3 rotations, independent q,k >= 512, q'=q-a with 1 <= a < q, k'=k+10+3a, arbitrary J'/palindromic C' with 2|J'|+|C'|=51.

Method: exact affine 240-step pairword/carry evolution; W-prefix defect at -22 or -24, then no U3 target prefix can match more than three coefficients.

Code: calculation/boundaries/p12-m9/moving-q-endpoint-obstructions/moving_q_symbolic.py and moving_q_endpoint.cpp. Detailed proof: reports/obstructions/renewal-interfaces/two-epoch-decreasing-counter-obstruction.md.

Not claimed: no global decimal Lychrel conclusion; other root phases, J/C families and charge classes remain open.
