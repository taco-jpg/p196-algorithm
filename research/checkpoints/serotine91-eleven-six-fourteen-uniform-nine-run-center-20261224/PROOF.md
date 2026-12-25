# Uniform first-four exit strictly before the SAME E center

Status: SOURCE_ONLY_UNCOMPILED. Parent UniformNineRun remains native-pending. P196 remains UNRESOLVED.

The public arguments retain the supplied a/e/u rows, admissibility, widths E=A+1,L=E+1, actual growth agreements A→E→U, three U/T/R nongrowth bits, 和 the original NineRunState at i with phase k. The explicit additional room condition is 2i+1<=E.

Set m=floor((E-1)/2), n=m-i. Positivity 和 the width equations give i<=m<A, so the existing same_rows_nine_run_or_first_four applies through m. Its complete first-exit state, earlier-nine interval 和 outgoing profiles are preserved.

The all-nine-state outcome is impossible at m. If E=2m+1, NineRunState requires E_m=9 at an admissible center, contradicting parity. If E=2m+2, its low carry E_(m+1)=0 和 reflected carry E_(E-(m+1))=1 are the SAME carry value.

The remaining finite alternative supplies an actual first U-four at x=i+r+1<=m. The strict bound x<m requires a separate contradiction at equality.

At x=m with E=2m+1, L=2m+2. OutgoingNineProfile gives T-low_(m+1)=0 和 T-back_(m+1)=1 at identical actual indices. Contradiction.

At x=m with E=2m+2, the preceding NineRunState gives E_(m-1)=9, E-low_m=0,E-back_m=1. The actual growth emission has delayed high digit (9+1)%10=0. U_m=4 therefore gives E_m%10=4. The reflected column equation 和 coefficient/binary bounds force E_m=14; hence E-low_(m+1)=1. Reflection gives E_(m+1)=14. The accepted even-growth center formula then gives U_(m+1)=2*((14+1)%10)=10. OutgoingNineProfile supplies U-low_(m+1)=0, so the actual next carry U-low_(m+2)=1. Its U-back_(m+1)=0 is the SAME index because L=2m+3. Contradiction.

The conclusion retains the SAME first-exit witness r, phase, all earlier U nines 和 every outgoing profile through the exit, adding i+r+1<floor((E-1)/2). No independent carry assignment, orbit occurrence, or global contradiction is asserted. The full imported audit expands both NineRunState 和 OutgoingNineProfile directly from their parent definitions; alternatingPhase remains the same named arithmetic function.
