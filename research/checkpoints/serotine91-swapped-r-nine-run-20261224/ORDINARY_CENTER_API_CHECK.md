# Ordinary-center specification check

At the first U4 exit v with Q(v)=1, all eight ordinary ports are inherited from the previous actual Q=9 column:
- Q(v-1)=9.
- Q low(v)=1.
- Q back(v-1)=0 and Q back(v)=0.
- S low(v)=0 and S back(v)=1.
- Z low(v)=1 and Z back(v)=0.

Six next-cut fields come from the previous ordinary-nine step profile. The previous reflected Q cut is retained in the previous ports, and the previous coefficient is the supplied Q=9 value.

The accepted ordinary_nine_exit_center_restriction endpoint takes seven of these eight fields explicitly; it derives the previous Q reflected cut internally. Its remaining requirements are the SAME admissibility, Q/S/Z growth pattern G/NG/NG, global W-small, exit cover {0,1,2,4}, positive index, and 2v+1≤L. Those are available in the current finite-run setting.

At odd A=2v+1 and L=A+2, its conclusion is exactly 2v+3=L. At even A=2v, that inequality cannot hold. The source therefore retains the odd Q1 family and does not use the endpoint to claim a stronger exclusion.

Exact inspected source: a123255e1c62da290d1e43515ee3e403352f91df / research/checkpoints/serotine91-q1127161716-nine-exit-center-20261224/Q1127161716NineExitCenter.lean.txt, 7517 bytes / 83b47fde963767cdaed17538ec4260c3148126b90ed2063d9cc26b304dcdc6e8.
