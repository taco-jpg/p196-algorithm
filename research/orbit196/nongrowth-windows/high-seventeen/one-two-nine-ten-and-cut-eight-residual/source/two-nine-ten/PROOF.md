# Exact one-arm two-to-nine/ten composition

Status: complete Lean source; author review48 checks/8 findings; native compilation pending. P196 remains UNDECIDED.

The full22 theorem `three_growing_two_small_nine_ten` uses the SAME functions F,A,E,D, their three growing maps at one index i, admissibility widths N,N+1,N+2, 和 0<i<N. Previous values are F=2,A=7,E=16; incoming low carries are0/0/1 和 previous reflected carries are0/0/1. The existing older result supplies3≤F_i≤10. The shared future transition supplies D_i∈{7,8}. There is no new guard or finite-data premise.

Write n_X for the next low carry 和 b_X for the current reflected carry. The actual growing equations become
A_i+10n_F=F_i+2+b_F,
E_i+10n_A=A_i+7+b_A,
D_i+10(n_E+1)=E_i+17+b_E.

The A low-carry inequality10n_A≤A_i gives E_i≥7. The last equation with D_i∈{7,8}, n_E≤1, b_E≤1 和 the reflected upper bound forces n_E=b_E=1 和 E_i=D_i+2∈{9,10}.

The A low 和 reflected inequalities force n_A=b_A. If n_A=0 then A_i=E_i−7∈{2,3}; if n_A=1 then A_i=E_i+2∈{11,12}. The F equation, its low/reflected inequalities 和3≤F_i≤10 eliminate A_i=2 和 leave exactly these complete rows:

| F_i | A_i | E_i | D_i | n_F | b_F | n_A | b_A |
|---|---|---|---|---|---|---|---|
|9|11|9|7|0|0|1|1|
|9|12|10|8|0|1|1|1|
|10|3|10|8|1|1|0|0|

Every row also has n_E=b_E=1. Thus F_i∈{9,10}. The proof preserves all correlated A/E/carry information for continued research.

Nine newly evaluated universal integer implications close443 negated clauses with460 checks; both executions produce the identical complete report. This is arithmetic/source evidence, not Lean compilation. No old finite producer or accepted theorem is re-executed. The full22 imported audit applies every caller argument; native verification must still succeed.

The original actual24 owner must compose this point theorem at i15 with the current older full30 theorem, the shared101 full30 transition, 和 the existing actual growing frame. The older source requires internally deriving the stronger width bound from SAME symmetry; no extra original caller premise is authorized.
