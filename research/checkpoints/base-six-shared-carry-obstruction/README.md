# Outer-prefix obstruction to a shared-carry base-6 to decimal lift

**Scope:** An independent elementary arithmetic proof, with an exact executable integer checker. This is not a proof of a decimal Lychrel seed, nor a general exclusion of periodic or asynchronous cross-base encodings. The bounded integer triangular contradiction is independently strict-Lean-4.19 and official-kernel verified in `BaseSixOuterResidual.lean` (theorems `bounded_affine`, `no_bounded_lift`, axioms only `propext` and `Quot.sound`). The base-6 provider and physical carry adapter are independent symbolic/arithmetic evidence from `check.js` and the argument below, not a new Lean theorem about the complete base-6 orbit or its cross-base translation.

## Selected genuine base-6 provider

Use only the first family $x(m)$ of Tyler B. Hughes, *Two Infinite Families of Base-6 Lychrel Numbers: Carry Proofs and Six-Orbit Counts* ([preprint](https://hexagonmath.org/pdf/2612.02859v1), [pinned Families.lean](https://github.com/mathdiscoveries/lychrel-base6/blob/89664a694d1fb3bd2b3186a644ab03f634e8323c/LychrelBase6/Families.lean), definitions `xForm0`, `xFam_zero_eq`). The checker reconstructs the 98-digit center from the exact base-10 numeral in the pinned theorem, rather than relying on a PDF transcription. The true base-6 template is $A5^mM0^mZ$, with $A=133535$, $Z=003443$.

We independently verify the symbolic return: opposite 5/0 stocks transmit either carry unchanged. Process the LSD cap, lower stock, center, upper stock, and MSD cap in this order, applying ordinary base-6 carry addition to the three fixed blocks. Let $g$ denote the actual overflow. A flat step preserves the fixed block lengths. A growth step prepends 1 to the new MSD cap, moves one output high-stock digit into the start of the center and one output low-stock digit into the LSD cap; both stocks lose one digit in the resegmented representation. The check of twelve such finite block transitions has alternating $F,G$ clocks and terminal regrouping $A5^6, 5^3M0^3, 0^6Z$, with $m-6$ unabsorbed stock digits on each side. Thus for every $m\ge6$ it yields $x(m+3)$ and is nonpalindromic at each proper phase by the opposite stock pair (remaining stock length at least 1). The six exceptional $m=0,\ldots,5$ are checked by ordinary integer digit addition.

## Obstruction

Suppose an actual decimal orbit has the same width and growth calendar as this base-6 trajectory, and at every sufficiently late clock shares its incoming/outgoing carries on the **first four two-ended columns**. No global digitwise encoding or stock constraint is assumed. At corresponding low/high digits write $d_{10}=2d_6-s$. Because true digits lie in their base-specific ranges, each integer residual $s$ is bounded ($-9\le s\le10$). With a shared incoming bit $c_{\rm in}$ and outgoing bit $c_{\rm out}$, exact addition gives
$$
 s'=s_i+s_{\rm ref}+c_{\rm in}-2c_{\rm out}.
$$
On growth the new leading digit is 1 in each base, hence residual 1.

Let (S_i) be the sum of low and reflected high residuals at outer index $i\in\{0,1,2,3\}$. Write $a_i,b_i$ for the signed carry correction $c_{\rm in}-2c_{\rm out}$ on the low and high members of the pair (both read in the true physical carry direction). In a flat step:
$$
 S'_i=2S_i+a_i+b_i.
$$
In a growth step, the actual reflected column shifts by one:
$$
 S'_0=1+S_0+a_0,\qquad S'_i=S_i+S_{i-1}+a_i+b_{i-1}\quad(i\ge1).
$$
These formulas use only the selected actual outer four pairs; they do not require an interior digit correspondence.

The independent symbolic provider check gives the following four-clock waveform repeated throughout the twelve-clock cycle, for all sufficiently large $m$ (the cap lengths are at least six, and each outside-facing carry is constant across the opposite stock).
 
| Phase | Clock | $a_0,a_1,a_2,a_3$ | $b_0,b_1,b_2,b_3$ |
|---|---|---|---|
| 0 | F | 0,-2,-1,-1 | 1,-1,-1,-2 |
| 1 | G | -2,1,0,0 | -2,0,1,-1 |
| 2 | F | 0,-2,-1,-1 | 1,-1,-1,-2 |
| 3 | G | -2,1,0,-2 | -2,0,1,-2 |

Composition gives the exact triangular four-clock map (superscript $+$ denotes the next macro):
$$
\begin{aligned}
 S_0^+&=4S_0,\\
 S_1^+&=4S_1+8S_0-9,\\
 S_2^+&=4S_2+8S_1+4S_0-21,\\
 S_3^+&=4S_3+8S_2+4S_1-24.
\end{aligned}
$$
Any bounded forward sequence under $u^+=4u+v$, for constant $v$, is the unique fixed value $u=-v/3$ (otherwise displacement from it grows by a factor of 4 at every macro). Apply this recursively to the displayed triangular system. Boundedness forces $S_0=0, S_1=3, S_2=-1$ throughout the late aligned macros. Then boundedness forces $3S_3=20$, contradicting integral residuals.

Thus this selected base-6 outer carry waveform cannot persist in any actual decimal trajectory with the stipulated shared outer carry and clock correspondence, even if the residual digits vary arbitrarily, the center is different, or a higher multiple of the twelve-clock period is attempted. The method excludes neither a different carry waveform nor a genuinely asynchronous base conversion.

Run `node check.js` for the independent symbolic and arithmetic checks.
