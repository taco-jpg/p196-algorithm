# Private carry modulo normalization

The existing internal carry-bit bound gives c = carry P (W - 17) <= 1. Nat.mod_eq_of_lt establishes (8+c)%10=8+c, and the inserted rewrite normalizes only the local emit17 equality. The unchanged row recurrence, digit bound and quotient split then distinguish P17=1 with c=0 from P17=10 with c=1. The delayed next digit remains at most2 and the same U18<=11 conclusion follows.

The original failure kept (8+c)/10 opaque inside its nested modulo expression. No declaration header, hypothesis, public suffix, other proof body, import, option or complete literal audit changes. All failed originals remain exact. Eighteenth copies the same private body and receives the identical insertion; Eighteenth itself has not run natively. These DATA checks and this explanation are not Lean acceptance. The full compile, same-object replay and literal audit remain pending. P196 is UNDECIDED.
