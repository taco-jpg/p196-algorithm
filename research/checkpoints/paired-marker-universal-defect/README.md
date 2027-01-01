# Paired-marker universal defect

For every u,v ≥ 0, two original flat folded steps give

    [4,14,14] 9^u [4,4] 9^(v+1)
    → 9^(u+4) [8] 18^(v+1)
    → 18^(u+4) [17,17] 18^v.

All three rows have true even center (none), and the original folded Bad test is false. The two complete Walk/Terminal certificates use exact local transitions and pump the independent 9 and 18 stock loops; no changed arithmetic or clock. The numeric theorem, using the original Canonical digit-column-sum relation, shows the second next value is exactly 10^(2(u+v+6))−11·10^(u+4)−1, i.e. all nines except one adjacent pair of eights. The underlying source is not merely a synthetic output; split valid digit pairs to realize its folded sums. This is a finite constructive bridge, not a renewable invariant or a Lychrel proof.

Dependency: SingletonRelay (existing original exact folded transducer/cut certificate). Checked Lean 4.19.0, warningsAsError, and independent official kernel replay: eight endpoints, only propext/Quot.sound.
