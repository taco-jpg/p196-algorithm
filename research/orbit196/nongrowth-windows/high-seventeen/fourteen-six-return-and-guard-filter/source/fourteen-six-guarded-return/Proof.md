# Guarded fourteen/six return

SOURCE_ONLY_UNCOMPILED. Full17 reuses the complete Q14/S6 full13 interface 和 adds two auxiliary carry sums with the existing previous/current DoubleLowGuard.

The existing DoubleLowGuard excludes coefficient residue3 modulo5. Thus Sprevious13 和 Scurrent8 are impossible. In the small branch, Sprevious4 with ordinary carry0/reflected carry1 makes its first guard inlet1; previousAux is at least1. Scurrent11 gives exactly2*next-reflected-S+currentAux<=5. Scurrent12 gives next-reflected-S0 和 currentAux<=1.

In the remaining Qprevious18/Qcurrent9 branch, Scurrent9 retains current/following S reflected equality. Sprevious14 has preceding ordinary carry0; its reflected carry is at most1 by the existing carry_bounded application. The residue4 guard forces that reflected carry1, so the following reflected carry is also1. Three correlated Qcurrent choices1,2,9 remain, with Sprevious/current4/11,4/12,14/9.

All five original common carry fields are retained. The actual consumer must use the guards already returned universally by its original24 context. No S-growth or later-room premise is added. Author126/11 used one comparison with0corrections; compilation 和 independent review remain pending. Historical Double carrier evidence does not establish its current runtime/Std join.
