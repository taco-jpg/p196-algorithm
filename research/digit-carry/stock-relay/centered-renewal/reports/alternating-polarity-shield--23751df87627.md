# Phase-synchronized shielded alternating release

This extends alternating-polarity-contact.md, combining the same-sign neutral C3 split and the conjugate alternating islands with actual head and center. Python finite checks plus the analytic carry-loop argument; not Lean-compiled.

## Synchronized endpoint

Extend the v=0 contact trajectory from 122 to 144 clocks. Calendar (FFFG)^36, true center returns; every row still has an odd pair sum. For all n>=2 and stock lengths >=200, the exact output stock types are 18, n-2 copies of 9, 18 if n even or 0 if n odd, followed by the original terminal extreme. The exponents are respectively u_1+16, u_i+24, u_n+16, z-18.

The walls for n=2 have lengths 61,90,61 and charges 6,6,6 mod9. For n>=3 the lengths are 61,85, n-3 copies of 80,85,61; charges 6,3, n-3 copies of 0, (3 if n even, 6 if odd), (6 if n even, 3 if odd). Thus all genuinely internal double-contact walls are neutral at a synchronized phase. The endpoint wall words themselves are computed by the exact certificate. The same state-loop and repeated tile proof covers arbitrary independent nine exponents and arbitrary island count.

## Exact shielded splice with the original same-sign C3

Let T=24k+144, k>=0, and start with the true full folded word

    A 9^U B 18^H C3 0^W S(n;u_i;6k;z),

where C3 is the verified neutral 53-entry wall from P53NeutralSplitRelay; the center is that of S. Take U,u_i>=200, z>=200+3k, H>=2T+200, W>=T+2. This is an actual positive finite decimal seed. For all T clocks the real head has calendar FFFG, the suffix S undergoes exactly its own complete-step trajectory, and the center is the exact suffix center. At T the original outer cap is precisely A 9^(U+6k+36) B followed by a surviving high shield. Interior release creates the new high/zero stock and the neutral double-contact walls described above, with exponents u_i+6k plus the indicated increments; terminal exponent z-3k-18. This proves an interior resource exchange without killing the original P53 clock.

### Proof of coupling (no fixed-width assumption)

A carry crossing a raw q<9 is forced to zero; a carry crossing q>9 is forced to one. Thus agreement of two prefixes through a shared non-nine column determines all preceding outward high carries and the growth bit, as well as the usual inward low carries. After one step they agree on at least the prefix ending immediately before that column (also for G because the emitted high digit is delayed by just one column). A homogeneous 0 or 18 run survives at every index whose two adjacent columns and itself lie in that run: both digit carries and the delayed high digit then have the corresponding constant values. In particular the original run loses at most one column per edge per clock as a guaranteed subinterval.

Compare the full word with the isolated actual reference A 9^U B 18^H, center 18. The certificate checks the 24-clock self-macro A 9^(U+6) B 18^(H-3), center 18, for arbitrary U,H>=200 via stock loop insertion. Hence it generates the calendar and exact phase head for T clocks by iteration. The two words initially agree on L=104+U+H columns. At time t their prefix agrees through at least L-t columns by induction: column L-t-1 lies in the surviving 18 interval for t<T, so the next shared prefix has at least L-t-1 columns. H>=2T+200 ensures this condition and enough common high stock at the endpoint. The reference begins exactly A 9^(U+T/4) B at t=T.

Let j be the fixed initial index at which S starts. If the current suffix from j coincides with the standalone suffix, the high carry at j is its standalone growth bit, since its inward center and all columns to the right agree. Two zero columns before j ensure the incoming low carry is zero; for G the preceding high digit equals that bit (the last zero's high output is 0+h_j). Therefore the complete incoming state at j is exactly the standalone initial state, and the true local emissions and terminal agree, because the externally generated growth clock equals the standalone clock. The last zero immediately before j still emits zero: for F its high incoming carry is zero; for G its delayed high output from the preceding zero is zero and its low output is zero. The remaining zero guard loses at most one column on the left per step. W>=T+2 proves the coupling at every clock. The suffix index j does not move, because every paired input emits one paired output and any extra column is terminal. This reasoning uses only true digit carries.

The fixed middle region between surviving matched high and zero stock cuts stays charge-neutral: summing the local carry equations modulo9 gives output sum congruent to twice input sum plus the difference of l-h at the two cuts, and (for G) the difference of delayed high digits. At both uniform matched extremes l=h, and delayed digits are 0 or 9, so all boundary terms vanish mod9. Initial middle charge is sum(C3)=0 mod9. This does not imply its word or width returns.

### Replay and exact scope

Run python3 alternating-polarity-shield.py after the contact certificate. Finite checks include arbitrary tile and column loop boundaries, all 144 actual clocks, a separate isolated head macro, and five directly coupled examples. The arbitrary-T guard proof is mathematical, not a bounded numerical extrapolation; it requires guard lengths growing with T. No finite-root all-depth result follows. The remaining task is to replace the outer high and zero shields or regenerate the timer from the produced interior stocks with exact returned walls, using a resource inequality nonnegative for repeated clocks. Current result preserves the exterior through one variable-time release only.
