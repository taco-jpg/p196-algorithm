# Same-row first-four center gap

Status: complete Lean source; independent review and native verification pending.
P196 remains unresolved. No actual196 selector or global contradiction is claimed.

The public statement retains the entire conclusion and every hypothesis of
`same_rows_after_first_four_with_ordinary_cover`. The only added hypothesis is
`i+1 < A/2`; the additional conclusion is `(i+1)+1 < A/2`. The SAME a/e/u rows,
widths and phase are retained. Write j=i+1, z=j+1 and w=z+1. If the new strict
inequality fails, the existing half-width inequality gives z=A/2, so A=2z or2z+1.

## Even A

The width chain gives L=2w, hence L-w=w. Each reflected outgoing carry is its
corresponding next low carry. Every outgoing alternative is contradictory:

|U_z|T_z|R_z|Q_z|Conflict|
|---:|---:|---:|---:|---|
|4|9|9|9|U upper1, low0|
|7|14|9|9|R upper1, low0|
|7|15|10|0|U upper1, low0|
|7|15|10|1|U upper1, low0|
|7|15|11|2|U upper1, low0|
|8|16|12|4|T upper0, low1|
|8|17|14|9|U upper1, low0|

## Odd A

Now E=2w and L=2w+1. Admissible E reflection gives e(w)=e(z). The retained
first-four phase gives carry e z=1. The carry recurrence and accepted even-center
overflow formula imply `u(w)=2*((e(z)+(e(z)+1)/10)%10)`.

All five E alternatives are retained: E_z9 gives U_w0; E_z2 or11 gives U_w4;
E_z3 or12 gives U_w6. Since U low at w=0 and L-w=w+1, the actual U upper
carry is0. Five alternatives contradict their explicit U upper1.

The remaining U_z7/T_z14 alternative gives U_w4. The accepted odd-center
nongrowth formula gives T_w8. T low at w=1 forces T upper at w+1 to0,
contradicting its specified1. For U_z8/T_z16, U_w6 gives T_w12. T low at w=1
forces T upper to1, contradicting its specified0. Both parity cases are exhausted.

The full imported audit expands all parent predicates, including incoming
NineRunState. No A-phase family is removed. No scalar table, interval invariant,
or orbit premise is added. The original parent is returned as the first conjunct.

Parent source owner: 1a3f246321716627fc2552ee27a112c9f06c51cf, directory
research/checkpoints/serotine91-after-first-four-20261224. Source SHA256:
5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c.
Accepted Foundation APIs: even_center_overflow and odd_center_no_overflow.
