# Growing head 10 and a shared departure

**Source checkpoint only.** The Lean sources GrowingTenDeparture, GrowingTenExitGuard and GrowingTenFourth in this increment have not yet completed verification. Do not use them as checked imports. The earlier four modules at b196b379 retain their compiled status. No change to P196 is claimed.

The proposed statement concerns rows R,G,E,Q,D at widths N,N+1,N+2,N+2,N+2, with a growing incoming R and G starting [10,9,9]. G also grows. E and Q have terminal carry zero and D is all low. The proposed argument uses the first high j on R. The rows share a departure from 9, with R[j]=E[j]=G[j]+10. Because the last preceding nine on Q has zero forward carry, its low emission would require reflected one at the departure. The low emission at j would then force R[j] in 14 through 17. In particular R[3] should be 9 or one of those four values.

The first strict single-thread GrowingTenDeparture attempt is running on the shared worker. No additional compiler copy was launched. A dependency wait for GrowingTenExitGuard ended after 125 seconds before compiling the guard. GrowingTenFourth is the requested direct interface for downstream inverse analysis. Its source has not run. Main, the registered Lean modules and earlier accepted dependencies are unchanged.
