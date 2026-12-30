# X07 gauges and compatibility of the five specified bridge families

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [X07FiveReturn](../../../lean/registry.d/X07FiveReturn.json), [X07FiveReturnGauge](../../../lean/registry.d/X07FiveReturnGauge.json). See the [statement-level coverage evidence](../../../docs/FORMALIZATION_BACKLOG.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**LEAN-VERIFIED** for the explicit gauge source, its five-step return, nonpalindromicity, source residues, and equality of its complete orbit after step one with the original source. **PAPER PROOF** for the arbitrary-gauge extension, guarded predecessors, residue-reset example, and five-family compatibility theorem.

The five-addition return has odd-width gauges inside the scalar multiple-of-eleven invariant, including actual guarded predecessors in that invariant. Nevertheless, the five specified bridge families have an empty direct compatibility graph after completing their intervening guarded stages. This concerns the displayed families; decimal Lychrel existence remains **UNDECIDED**.

## 1. Definitions and scope

Write $S(n)=n+\operatorname{rev}_{10}(n)$, $M_h=10^h-1$, and $H=10^h$. An X07 guard means
$$
N=M_hq,\qquad 0<q<H,\qquad q\equiv2\pmod9.
$$
Let $R_h$ reverse exactly $h$ digits, including leading zeroes. For a full-length guarded quotient, put $A=H-q$ and write its padded digits as $a_0,\ldots,a_{h-1}$, least significant first. Its signed difference word is $r_i=a_i-a_{h-1-i}$.

The [X07 quotient identity](scalar-repunit-quotient-renewal.md) gives
$$
S(M_hq)=M_hF(q),\qquad
F(q)=q+1+R_m(10^m-q),
$$
where $m$ is the ordinary digit length of $q$. A guarded input is nonpalindromic. For $m=h$, put $\delta=R_h(A)-A$; then $F(q)=H+1+\delta$. An exit is the first addition with $F(q)\ge H$.

A **gauge** changes paired digits of $A$ by equal amounts, or changes the central digit at odd width, while keeping all digits legal and the guard valid. It preserves $r$, hence $\delta$ and the complete integer after the first addition. Therefore a previously proved bridge remains valid for every valid gauge of its source: only the initial integer changes, and that integer is already protected by the X07 guard.

The bridge families in this report are:

- **T3:** all three-addition returns classified by [Y13](repunit-quotient-eleven-step-exponent-doubling.md), with endpoint $M_{h+1}\,11\cdot10^{h-1}$.
- **T4A/T4B:** the two signed-word families in [the four-addition report](complement-piston-four-addition-bridges.md), including valid gauges of those words. Their widths are $h=9+10m$ and $h=13+22m$, respectively, with $m\ge0$.
- **T5:** the full signed-word family in Section 2, with $h\ge5$.
- **T11:** exactly the signed-word grammar $D B(a_1)\cdots B(a_b)(-\widetilde D)$ published in [Y13, Sections 2–3](repunit-quotient-eleven-step-exponent-doubling.md), including valid gauges. Its widths are even and at least 14. This notation does not mean every possible eleven-addition return.

The T4A/T4B source reference was read at commit [`9de8ceca325344b6f67fad0c02ca8c6cee2903db`](https://github.com/taco-jpg/p196-algorithm/commit/9de8ceca325344b6f67fad0c02ca8c6cee2903db). The T3/T11 reference was already present at `9959500fc224934d808725feff52f5175b6bdf1d`.

## 2. The entire five-step gauge family

Assume $h\ge5$ and
$$
r=(1,5,\underbrace{0,\ldots,0}_{h-4},-5,-1).
$$
The outer difference one forces $a_{h-1}\le8$, so $q$ has exactly $h$ digits. Direct expansion gives
$$
\delta=15\cdot10^{h-2}-51=\frac{3H}{20}-51,
\qquad
S(M_hq)=(H-1)\left(\frac{23H}{20}-50\right).
$$
This is the same first integer as for the canonical source $q_c=9\cdot10^{h-1}-52$. The [five-step theorem](../../../lean/P196/RepunitQuotients/FiveAdditionReturn.lean) consequently gives
$$
\boxed{S^5(M_hq)=M_{h+1}\,11\cdot10^{h-1}}.
$$
Every term through the endpoint is nonpalindromic: the new initial term satisfies the guard, and all later terms coincide with the checked canonical bridge. This proof covers every valid gauge, not only a particular choice of its digits.

### An explicit odd-width multiple-of-eleven gauge

For every $h\ge6$, set
$$
q_g(h)=575\cdot10^{h-3}+525.
$$
Its complement has the exact padded decimal word
$$
10^h-q_g(h)=424\,9^{[h-6]}\,475,
$$
where $9^{[j]}$ denotes $j$ digit characters. Its signed word is the T5 word above. Also $q_g\equiv575+525\equiv2\pmod9$ and $0<q_g<10^h$.

Modulo eleven,
$$
q_g(h)\equiv
\begin{cases}
0 & h\text{ odd},\\
5 & h\text{ even}.
\end{cases}
$$
Thus the nonzero residue of the canonical source does not exclude all odd-width five-step sources.

### An actual predecessor inside the same scalar invariant

For every odd $h\ge9$, put
$$
p(h)=3425\cdot10^{h-4}-5232.
$$
Then $0<p<10^h$, $p\equiv2\pmod9$, and $11\mid p$. Its complement and padded reversal are
$$
10^h-p=6575\cdot10^{h-4}+5232,
\qquad
R_h(10^h-p)=2325\cdot10^{h-4}+5756.
$$
The displayed digit blocks are disjoint because $h\ge8$. Adding gives the exact guarded transition
$$
\boxed{F(p(h))=q_g(h)}.
$$
For the remaining odd width $h=7$, the same conclusion has the explicit predecessor
$$
1243946\longrightarrow5750525.
$$
Indeed its complement is $8756054$, its padded reversal is $4506578$, and $1243946+1+4506578=5750525$. Both quotients equal 11 modulo 99. Consequently an odd-width T5 entrance can have a genuine guarded predecessor divisible by eleven; the residue condition alone is insufficient to exclude that route. This statement supplies a compatible incoming edge to T5 from a guarded scalar state, without asserting that any known bridge lands at that state.

## 3. What the eleven-divisibility invariant actually says

Digitwise complementation gives
$$
F(q)=10^m+q-R_m(q-1).
$$
Since $10\equiv-1\pmod{11}$,
$$
R_m(x)\equiv(-1)^{m-1}x\pmod{11},
\qquad
F(q)\equiv
\begin{cases}
0 & m\text{ odd},\\
2q & m\text{ even}.
\end{cases}
$$
Every scalar continuation from a quotient divisible by eleven therefore remains divisible by eleven.

For **every even-width T5 gauge**, however, $R_h(A)\equiv-A\pmod{11}$ and $\delta\equiv15-51\equiv8$. Hence $-2A\equiv8$, so $A\equiv7$ and
$$
\boxed{q\equiv5\pmod{11}\quad\text{for every even-width T5 gauge}.}
$$
This argument applies to the full gauge fibre. For odd widths, Section 2 explicitly supplies the contrary behaviour.

### Scope control: an actual bridge can reset the quotient residue

The invariant concerns scalar steps at a fixed exponent. It does not constrain a quotient extracted at a new exponent after an unguarded bridge.

For T4A at $h=9$, the published source is $q=993986903$, with padded complement `006013097`. Add three to each of positions 3, 4, and 5, counting from the units digit at zero. Positions 3 and 5 are mirrored, and position 4 is central. The new complement `006346097` preserves the entire signed word, with no carry in this digit edit. Its digit sum increases by nine, preserving the guard.

The resulting valid source is
$$
q^*=993653903\equiv0\pmod{11},\qquad q^*\equiv2\pmod9.
$$
Because the first addition is unchanged, the proved T4A bridge gives
$$
S^4\bigl((10^9-1)993653903\bigr)
=(10^{10}-1)7099999994,
$$
with every term nonpalindromic. The returned quotient satisfies $7099999994\equiv10\pmod{11}$. Thus quotient divisibility by eleven genuinely can change across a physical bridge. This does not change the compatibility result below, whose argument uses the actual next exit of each published endpoint.

## 4. Every directly composable family pair is excluded

Define an edge $T_i\to T_j$ to mean: take an endpoint of $T_i$, follow its guarded scalar continuation until its **first subsequent exit**, and require that last guarded input to be a source of $T_j$. Zero intervening guarded additions are allowed. Unknown unguarded excursions are outside this graph.

An integer cannot have two different guarded exponents. This is already the repunit-divisor bound in [the first-exit report, Section 1](repunit-quotient-three-step-return.md): if $k>h$ and $g=\gcd(h,k)$, then $M_k\mid M_hq$ implies $(M_k/M_g)\mid q$, whereas $M_k/M_g>10^{k-g}\ge10^h>q$. Thus relabeling a still-guarded integer at another exponent cannot evade the graph definition. This is an existing lemma, not a new result of this report.

The following necessary entrance conditions suffice:

| Target | Necessary condition |
|---|---|
| T3 | The exit difference $\delta$ ends in 5, by the complete three-step classification. |
| T4A | Source width $9+10m$ is odd; signed prefix $(7,9)$. |
| T4B | Source width $13+22m$ is odd; signed prefix $(5,-5)$. |
| T5 | $\delta=15\cdot10^{h-2}-51$ ends in 9; at even width, $q\equiv5\pmod{11}$. |
| T11 | Signed prefix $(7,-5,-2,7)$, with the ancestry restrictions proved in Y13. |

### Endpoints of T3 and T5

Both have exponent $k=h+1$ and quotient $11X$, where $X=10^{k-2}$. The exact continuation is
$$
11X\to11X+99\to22X+88\to44X+66\to88X+22\to176X-66.
$$
The last arrow is the first exit. Its complement is $12X-22$, with signed prefix $(7,6)$, and its difference is $76X-67$, ending in 3. This excludes T3/T5 by the final digit and T4A/T4B/T11 by their first two signed entries.

### Endpoint of T4A

Put $k=h+1$ and $X=10^{k-2}$. The returned quotient $71X-6$ immediately exits:
$$
F(71X-6)=131X+87.
$$
Its complement $29X+6$ has signed prefix $(4,-9)$, and its exit difference $31X+86$ ends in 6. Every target condition fails.

### Endpoint of T4B

Put $k=h+1$ and $X=10^{k-3}$. The exact continuation is
$$
221X-12\to431X+966\to862X+832\to1724X+564.
$$
The first two arrows remain guarded; the third exits. Its last guarded complement $138X-832$ has signed prefix $(7,3)$, and the difference $724X+563$ ends in 3. Every target condition fails.

### Endpoint of T11

Every published T11 source has even width $h\ge14$ and returns to exponent $k=2h$ with quotient 17039. This exponent is even and $17039=11\cdot1549$. Every subsequent guarded quotient remains divisible by eleven. Therefore its next exit cannot begin T4A/T4B, whose source widths are odd, or any T5 gauge, whose even-width quotient is 5 modulo eleven.

Y13, Sections 6–7, already excludes T3 and the published T11 grammar at this next exit. The exact reason is a finite, unrestricted-interior predecessor test: the T11 signed prefix has no two-step guarded ancestry, while the necessary T3 prefixes have no thirteen-step guarded ancestry. A five-digit quotient at exponent $k\ge28$ needs at least $k-5\ge23$ guarded additions before its last full-width input; the predecessor widths used by those tests remain at least eight. This paragraph invokes those proved predecessor exclusions; it does not rerun or enlarge their searches.

The resulting adjacency matrix is

| From / to | T3 | T4A | T4B | T5 | T11 |
|---|---:|---:|---:|---:|---:|
| T3 | 0 | 0 | 0 | 0 | 0 |
| T4A | 0 | 0 | 0 | 0 | 0 |
| T4B | 0 | 0 | 0 | 0 | 0 |
| T5 | 0 | 0 | 0 | 0 | 0 |
| T11 | 0 | 0 | 0 | 0 | 0 |

Consequently no infinite renewal certificate can be assembled solely by chaining these five specified bridge families through their intervening guarded phases. A different physical bridge, with an entrance compatible with one of the actual endpoint-induced exits, is required. The theorem does not exclude other four-step returns, other eleven-step returns, longer bridges, or decimal Lychrel numbers.

## 5. Reproduction

Run
```sh
python3 calculation/dynamics/renewal/five-addition-quotient-bridge/gauge_closure_check.py
```
The compact control uses ordinary integer decimal reversal, direct construction of the displayed digit strings, and actual integers $M_hq$. It checks the new gauge identities, the guarded predecessors, the quotient-residue reset, and the endpoint-induced signed prefixes over the explicitly printed widths. The all-width claims follow from the algebra above and the cited already-proved bridges; sampled controls supply no all-time conclusion on their own. The explicit gauge source is formalized in `lean/P196/RepunitQuotients/FiveAdditionGaugeReturn.lean`, with eight registered endpoints in `lean/registry.d/X07FiveReturnGauge.json`. In particular, `same_orbit_all_h` proves equality with the canonical source at every positive time, without a time cutoff. The complete five-family compatibility theorem and predecessor construction retain the PAPER PROOF label.

Publication verification: `python3 tools/verify.py --changed` passed with independent kernel replay. The check covered these four Lean modules and six already-published X07GuardBridge modules: 25 newly registered endpoints across the original five-step result, quotient invariant, explicit gauge source, and six-step quotient absorption; 40 endpoints were audited in total. Only `propext`, `Classical.choice`, and `Quot.sound` occur.

## 6. Bounded constructive repair attempt from the new four-step endpoints

**COMPUTED, exact stated predicate; full renewal remains UNDECIDED.** The separate [compact reproducer](../../../calculation/dynamics/renewal/five-addition-quotient-bridge/endpoint_repair_check.py) imports the existing N29 polynomial/template arithmetic and checks the eventual large-parameter digit branches of $(100X-1)(71X-6)$ and $(1000X-1)(221X-12)$, with $X=10^r$, through 80 additions after each endpoint. It finds no candidate factor $10^jX-1$ for any integer $j>2$ or $j>3$, respectively, no factor $10^jX^2-1$ for any integer $j$, and no repeated polynomial under an integral power-of-ten change of $X$. The affine test solves the exact rational quadratic roots by an integer discriminant, so there is no cutoff on $j$; the quadratic-factor test compares exact coefficients. A sufficient common digit threshold is $r\ge61$ for T4A and $r\ge53$ for T4B, corresponding to original family parameters $m\ge6$ and $m\ge2$; 324 independent ordinary-integer reversal comparisons validate the symbolic transcription. The [compact outcomes](../../../calculation/dynamics/renewal/five-addition-quotient-bridge/endpoint_repair_results.json) record these limits: arbitrary return exponents, parameter-dependent return times, smaller-width carry branches, and other endpoint families remain outside this test, and no all-time conclusion follows. Reproduce with `python3 calculation/dynamics/renewal/five-addition-quotient-bridge/endpoint_repair_check.py`.
