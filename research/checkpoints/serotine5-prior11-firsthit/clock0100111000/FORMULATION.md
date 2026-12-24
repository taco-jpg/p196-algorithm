# Fixed initial-width12 ordinary history

This formulation is saved before the sole solve. There is no feasibility or Lean acceptance claim.

Widths: [12,12,13,13,13,14,15,16,16,16,16]. Terminal carries: [0,1,0,0,1,1,1,0,0,0]. All indices are zero-based; digits are least significant first.

For rows t=0..10, d[t,i] is an integer in[0,9] for i<W[t]. Require only the top digit d[t,W[t]-1]>=1; units digits may be0. For edges t<10, c[t,i] is binary for i=0..W[t], with c[t,0]=0 and c[t,W[t]]=clock[t].

For every edge and i<W[t], impose d[t+1,i]-d[t,i]-d[t,W[t]-1-i]-c[t,i]+10*c[t,i+1]=0. Coincident mirrored indices accumulate coefficient2. If clock[t]=1, impose the appended digit d[t+1,W[t]]=1; otherwise no extra digit exists. Every prescribed width difference equals its terminal carry.

Let q[t,i]=d[t,i]+d[t,W[t]-1-i]. The paired-prefix arrays are {"1":[[13],[5,14],[5,14],[3,12]],"2":[[4],[9],[10],[8]],"3":[[9],[9],[0],[17]],"4":[[18],[18],[1],[15]],"6":[[10],[8],[10],[8]]}. Each two-valued prefix uses a separate binary b with q=low+9*b. These are column sums, not individual digits. Additional coefficient: row5,index3=7. Reflected carries (time,width-offset,index,value): [{"time":3,"offset":2,"index":11,"value":0},{"time":3,"offset":3,"index":10,"value":1},{"time":3,"offset":4,"index":9,"value":1},{"time":4,"offset":3,"index":10,"value":1},{"time":5,"offset":3,"index":11,"value":0}]. Unspecified interiors remain unconstrained. The additional branch clauses were supplied from accepted R93 source eee29da4bd9f28e52a7a94e5643b75e3fdcf4761 without rechecking its old proof.

At time10 require equality of all mirrored digits. For every earlier row and each i<floor(W[t]/2), choose binary p,m and delta=d[t,i]-d[t,W[t]-1-i]. Require delta-10*p>=-9 and -delta-10*m>=-9, with exactly one signed selector across that row. Since delta is in[-9,9], inactive selectors impose no restriction. Active p means delta>=1; active m means delta<=-1. Thus this is equivalent to nonpalindromicity; the odd middle digit is excluded.

Use one scipy.optimize.milp integer feasibility call with zero objective, presolve, gap0, time limit300 seconds and node limit1000000. Restrict the child to one allowed CPU,8GiB,360 CPU seconds and330 external wall seconds. Freeze the complete integer sparse model before calling the solver.

Any returned vector must pass exact integer matrix/bound checking. A separate verifier reconstructs all numbers with Python integers, performs ordinary reversal/addition, recomputes every carry and output digit, checks widths/prefixes/cuts, and checks first palindrome exactly at10. A candidate then receives full Lean certificate source and a literal imported type/axiom audit. Native acceptance is a later gate.

An infeasible or timed-out result is computational evidence about this one fixed instance only. No seed enumeration, width expansion, second solve without a concrete modeling defect, actual196 membership, or all-width conclusion is authorized.
