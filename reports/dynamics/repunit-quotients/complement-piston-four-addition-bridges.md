# Two new four-addition X07 bridges

**PAPER PROOF with finite, independently checked carry certificates.**

Let $S(n)=n+\operatorname{rev}(n)$ use ordinary decimal reversal, and let
$M_h=10^h-1$. An X07 guarded input satisfies
$$
N=M_hq,\qquad 0<q<10^h,\qquad q\equiv2\pmod9.
$$

The following two explicit infinite families give four-addition, palindrome-free returns to exponent $h+1$:

| Source widths | Returned quotient $Q$ | Exact identity |
|---|---|---|
| $h=9+10m$, $m\ge0$ | $71\cdot10^{h-1}-6$ | $S^4(M_hq_m)=M_{h+1}(71\cdot10^{h-1}-6)$ |
| $h=13+22m$, $m\ge0$ | $221\cdot10^{h-2}-12$ | $S^4(M_hq_m)=M_{h+1}(221\cdot10^{h-2}-12)$ |

Both returned quotients satisfy $Q\equiv2\pmod9$ and have full length: $10^h\le Q<10^{h+1}$. Thus these bridges return directly to the boundary of the guard, rather than producing a short quotient with a long intervening guarded phase.

**Limitation.** Indefinite iteration of these identities remains unproved. Neither family supplies a proven decimal Lychrel number. No Lean verification is claimed.

## 1. Explicit source construction

Write words from least to most significant digit position. A minus sign negates every entry of a word, and a tilde reverses its order.

For family A, use
$$
\begin{aligned}
D_A&=(7,9,-6,3),\\
U_A&=(0,-3,-3,-9,-7),\\
V_A&=(0,7,9,-6,3).
\end{aligned}
$$

For family B, use
$$
\begin{aligned}
D_B&=(5,-5,-3,-7,-1,-9),\\
U_B&=(0,9,-8,-2,-6,-4,-4,-6,-2,-8,9),\\
V_B&=(0,-9,-1,-7,-3,-5,-5,-3,-7,-1,-9).
\end{aligned}
$$

Let $T_m$ consist of the first $m$ blocks of the alternating list
$U,V,U,V,\ldots$. Put
$$
B_m=DT_m,\qquad r_m=B_m\,(0)\,(-\widetilde B_m).
$$
Its length equals $9+10m$ in family A, or $13+22m$ in family B.

Initially set $a_i=\max(r_i,0)$. The middle entry of $r$ vanishes. Replace the middle digit of $a$ by the least residue of
$$
8-\sum_i a_i\pmod9.
$$
This residue lies in $\{0,\ldots,8\}$. Finally define
$$
A_m=\sum_{i=0}^{h-1}a_i10^i,
\qquad q_m=10^h-A_m,
\qquad N_m=M_hq_m.
$$

All entries remain decimal digits. The top digit of $A_m$ equals zero, while the bottom digit equals seven or five, so $0<A_m<10^{h-1}$. Consequently $q_m$ has exactly $h$ digits. The middle adjustment gives $A_m\equiv8\pmod9$, hence $q_m\equiv2\pmod9$.

The signed differences satisfy
$a_i-a_{h-1-i}=r_i$. The complete symmetric pair-sum word of $N_m$ therefore has first half $9+r_m$. This establishes the precise source used in the finite certificate; no search over a gauge fibre remains.

## 2. Smallest example

Family A at $m=0$ gives $h=9$, $q=993986903$, with the exact orbit

```text
993986902006013097
1784297502215702496
8726372624273627367
16363636348536363645
70999999932900000006
```

The endpoint equals
$$
(10^{10}-1)\cdot7099999994.
$$

Family B starts at $h=13$, $q=9462804999995$, with endpoint
$$
S^4\bigl((10^{13}-1)9462804999995\bigr)
=(10^{14}-1)22099999999988.
$$

## 3. Finite carry proof for every parameter

The actual length increments of both families are $(1,0,1,0)$. The proof handles the complete digits at every phase, including the midpoint.

### Ordinary digit columns

At a paired column, record four low incoming carry bits, four high outgoing carry bits, and the two high digits delayed by the length increases. A state can be written
$$
(c,e,z_1,z_3),
$$
where $c,e$ encode four binary carries. The root state equals $(0,5,1,1)$: low incoming carries vanish; the high outgoing carries match the clock $(1,0,1,0)$; a new leading digit equals one.

For raw paired coefficient $p$, low carry $c_t$, and high incoming carry $e'_t$, ordinary decimal normalization gives
$$
u= (p+c_t)\bmod10,\qquad
c'_t=\left\lfloor\frac{p+c_t}{10}\right\rfloor,
$$
$$
w=(p+e'_t)\bmod10,\qquad
e_t=\left\lfloor\frac{p+e'_t}{10}\right\rfloor.
$$
At a nongrowing step, the next paired coefficient equals $u+w$. At a growing step, the current high paired digit comes from the recorded delayed digit; $w$ becomes the next delayed digit. These equations completely determine each certified edge.

### Midpoint

The lengths pass through even, odd, odd, even, even parity. The source midpoint contains no unpaired digit. Its two meeting carries must agree. The first delayed high digit becomes the first odd midpoint; normalize its double at the next step. Normalize the resulting odd midpoint again at the following step, then append the second delayed high digit. The resulting two central digits undergo ordinary two-column normalization at the final step. The verifier checks these equalities explicitly.

### Folding the source and endpoint

Source coefficients on opposite sides of their first-half midpoint sum to 18. Endpoint low and high digits, with the one-column offset caused by the exponent increase, sum to nine. A two-ended certificate records these exact equalities, the physical carry ports, and the midpoint conditions.

The compact certificates contain a finite prefix followed by a closed carry-state cycle:

| Family | Prefix edges | Cycle edges | Accepted positions on the cycle | Width increase per full cycle |
|---|---:|---:|---|---:|
| A | 4 | 10 | 0, 5 | 20 |
| B | 6 | 22 | 0, 11 | 44 |

Each two-ended edge adds two source positions. The two accepted positions produce the intervening width classes, yielding every $h=9+10m$ or $h=13+22m$, respectively. The closed states permit arbitrarily many repetitions by induction.

Every repeated output high-half digit equals nine. The fixed high-half words are
$$
70\,9^{h-2}\,3,
\qquad
220\,9^{h-4}\,87,
$$
where the superscript denotes a repeated digit string. These words represent $Q-1$. The checked complement relation fixes the entire low half as $10^{h+1}-Q$, establishing both stated integer identities.

The finite proof requires 14 physical product edges for family A and 28 for family B, plus their root, cycle, midpoint, and terminal checks. It does not infer arbitrary parameters from sampled widths.

## 4. Nonpalindrome guard

Fixed outer digit inequalities persist through every insertion.

For family A, the least/most significant digit pairs at phases zero through four are
$$
(7,9),\ (6,1),\ (7,8),\ (5,1),\ (6,7).
$$
For family B, phases zero, one, and two have pairs $(5,9),(4,1),(5,6)$. At phase three, the second digits from the ends are zero and one; at phase four, they are one and two. Therefore every displayed phase remains nonpalindromic for all parameters.

## 5. Reproduction and independent audit

The [standalone verifier](../../../calculation/new_structures/dynamics/repunit-quotients/four-addition-bridges/four_step_bridges.py) loads the [compact certificates](../../../calculation/new_structures/dynamics/repunit-quotients/four-addition-bridges/four_step_bridges.json) from its own directory. From the repository root, run:

```bash
python3 calculation/new_structures/dynamics/repunit-quotients/four-addition-bridges/four_step_bridges.py
```

The portable verifier uses ordinary integer carry arithmetic to check the finite certificates. It includes separate true-integer controls at widths 49, 59, 101, and 123. Those controls validate implementation; the closed finite carry cycles establish the unbounded-parameter statement.

An independent reviewer implemented the arithmetic checks without importing the search transducer or product routines. That audit checked every local carry equation, the midpoint, product-memory updates, accepted cycle positions, complete source construction, and returned quotient formulas. It found no discrepancy.

## 6. Remaining recurrence obligation

The returned quotients do not begin another member of these four-step families at their next exits. Write $k=h+1$ for the new exponent.

For family A, put $X=10^{k-2}$. The guarded quotient $71X-6$ immediately exits:
$$
F(71X-6)=131X+87>10^k.
$$
Its input complement equals $29X+6$, giving the signed prefix $(4,-9,0,0)$.

For family B, put $X=10^{k-3}$. The exact quotient transitions are
$$
221X-12\longrightarrow431X+966\longrightarrow862X+832
\longrightarrow1724X+564.
$$
The first two arrows remain guarded; the third exits. The last guarded input complement equals $138X-832$, giving the signed prefix $(7,3,-6,0)$.

The explicit family entrances begin with signed pairs $(7,9)$ and $(5,-5)$. The actual next exits begin with $(4,-9)$ and $(7,3)$, respectively, so neither immediately starts either constructed family. This observation concerns the displayed constructions; no complete classification of four-addition returns is asserted.

This identifies the required missing connection: a different exact bridge must take one of those actual endpoint-induced exit states into a productive entrance family, with all intervening phases nonpalindromic. The present work supplies two new all-parameter bridge identities, not that connection or an all-time decimal orbit.

## 7. Novelty and provenance

The repository baseline checked for duplication was commit [`9959500fc224934d808725feff52f5175b6bdf1d`](https://github.com/taco-jpg/p196-algorithm/commit/9959500fc224934d808725feff52f5175b6bdf1d). The prior [Y13 renewal report](https://github.com/taco-jpg/p196-algorithm/blob/9959500fc224934d808725feff52f5175b6bdf1d/reports/AgentY13X07Renewal.md) already proves the rigid three-addition endpoint and an eleven-addition exponent-doubling construction. Neither result was re-derived here.

The new contribution consists of the two four-addition, full-quotient families above, their explicit alternating source blocks, and their finite all-parameter carry proofs. Their source widths begin at 9 and 13, respectively. These exact return identities are distinct from merely extending an old seed's finite survival horizon.

The source-to-endpoint bridge proof needs only ordinary digit arithmetic. Calling these returns *first* returns additionally uses the earlier Y13 no-return-before-three theorem and three-addition rigidity. The new phase-three words begin with 16 or 11, whereas the rigid three-addition endpoint begins with 10, so that earlier return cannot intervene.
