# Guarded E6 positive twelfth profiles

The generic theorem uses the SAME actual rows17 through22 with width at least12. The original R5/LOW/N14/E6 wrapper retains width at least13 plus both later guards Q27[6] != 10 and Q36[4] = 15. It invokes the already compiled guarded positive profile, not an additional global bridge.

Write Z=Q17[11], eta=H17(12), Y=Q18[11], X=Q19[11], E=Q20[11], F=Q21[10].
The actual17 stationary equation is Y=(Z+1)%10+(Z+eta)%10.
The actual18 clock1 stationary equation is X=Y%10+(4+H18(11))%10.
The actual19 stationary equation is E=(X+1)%10+(X+H19(12))%10.
The actual20 moving equation is F=E%10+(1+H20(11))%10.
Each high carry is the SAME original row quotient. H17(11)=1, H19(11)=0. The existing actual21 zero profile supplies F<=4 or F=9.

The finite kernel lemma covers every omitted carry independently. Its seven correlated rows are:

| Z | eta | Y | H18(11) | X | H19(12) | E | F |
|---|---|---|---|---|---|---|---|
| 9 | 1 | 0 | 0 | 4 | 1 | 10 | 2 |
| 10 | 0 | 1 | 0 | 5 | 0 | 11 | 3 |
| 10 | 0 | 1 | 0 | 5 | 1 | 12 | 4 |
| 11 | 1 | 4 | 0 | 8 | 0 | 17 | 9 |
| 14 | 1 | 10 | 1 | 5 | 0 | 11 | 3 |
| 14 | 1 | 10 | 1 | 5 | 1 | 12 | 4 |
| 16 | 0 | 13 | 1 | 8 | 0 | 17 | 9 |

When F is4 or9, the existing phase21 relation also forces H21(11)=0 and Q22[10]=9. Both physical coefficient9 crossings remain in the finite equations; none is dropped.

Verification: qualified local diagnostics passed. The finite lemma reports propext/Quot.sound; both actual endpoints report the standard three axioms. The first wrapper preparation failed only beta-expanded let/getD rewrites; all failed bytes, logs, records are preserved. Six explicit change transports repaired that elaboration boundary. Independent source review is pending. No official acceptance, ledger adoption, old-proof recompilation or global P196 conclusion is claimed.
