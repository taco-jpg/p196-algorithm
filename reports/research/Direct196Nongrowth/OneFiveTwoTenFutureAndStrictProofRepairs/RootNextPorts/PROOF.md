# SAME one-five-two next ports

Status: complete Lean source, author57 checks/9 findings, independent review pending, native compilation pending. P196 UNDECIDED.

The full25 theorem `ten_zero_nine_ten_ports` fixes only the actual K/J/C/B nongrowing frame at one index: K=10,J=0, incoming lows0011, reflected carries1000, 和 F=9or10. The exact equations force C=1,B=4, next lows1000, next reflected K/J/C011, 和 next reflectedB+9=F. Thus the next B reflected bit remains0 on F9 和1 on F10.

The full23 theorem `low_one_three_high_small_profiles` takes the following frame K≤9, incoming lows1000 和 reflected0111. All four maps remain on the SAME functions. It proves F≤11 with complete alternatives:
K4/J9/C9/B9/F9;
K6/J14/C9/B9/F9;
K8/J17or18/Cbetween14and17/Bbetween9and15;
K9/J9/C9/B9/F9.
The K8 branch also obeys the common F≤11. Therefore F≠9 forces K8.

The author checker scans the complete local coefficient domain K10 times all16 next reflected-bit tuples for full25, giving exactly two rows. For full23 it scans K0..9 times all16 next reflected-bit tuples, giving exactly16 rows. Each next low carry is uniquely determined by the actual low inequalities, each current reflected carry is checked against its named next reflected bit, 和 each output is computed from the actual nongrowing equation. These domains are explicit overapproximations of admissible global histories; no global realization is claimed. No old multi-column producer is rerun.

The imported audit applies all25/23 original caller arguments. Both statements are Foundation-only. The original24 owner must supply the exact current-low/current-reflected tuples 和 the existing matched-growing upper bound for K. No original196 entry, future guard, or branch closure is assumed.
