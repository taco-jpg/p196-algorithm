# Moving-Wall Certificate Format, Base-9/13 Controls, All-Time Base-10 Wire/W0 Impossibility, and Deep SAT Search (Task F1-A)

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [MovingWall](../../../lean/registry.d/MovingWall.json). See the [statement-level coverage evidence](../../verification/paper-coverage/recent-statement-audit.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

## 1. Executive Summary (Conclusions First)

**Bottom line for Base 10:** No base-10 moving-wall Lychrel certificate was found (**UNDECIDED** for base-10 Lychrel existence). However, we have:

1. **Formalized and kernel-verified the two-band moving-wall certificate format** (`mwtm B U J V C a k`, net drift $\alpha, \beta \ge 0$, not both $0$) together with **Base-9 and Base-13 positive controls** and negative controls (**LEAN-VERIFIED**).
2. **Closed ALL FOUR base-10 `p11` and `p12` 9-wires (`scc0`, `scc1`, `scc2`, `scc3`) for ALL time, ALL periods, ALL wall widths, ALL inner bands, and ALL centres** in Lean 4 via CEGAR adaptive-depth 19-ary decision-trie certificates (**LEAN-VERIFIED**). This simultaneously resolves the open 48-step+ neutral `p11`/`p12` problem (`docs/history/research/decimal-lychrel-gap-map-2026-10-29.md`, row 15).
3. **Closed `W0` (`1000_d12_scc0_len9`, clock `1000`, $m = 9$) for EVERY positive-velocity moving wall ($0 < v \le 1/4$, i.e. every $\alpha > 0, \beta \ge 0$ with wall-to-fold separation $h_t - x_t \ge 8$)** across ALL periods, ALL wall widths, ALL inner bands, and ALL centres via the exact cooldown automaton $C_K(W_0, G=3)$, empty at $K = 8$ ($215{,}235 \to 0$; 72-phase $G=7$ empty at $K=7$, $76{,}386 \to 0$), independently cross-checked by 3 implementations including a zero-dependency pure-Python verifier with Base-9 `W4` positive control (**COMPUTED + PAPER PROOF**).
   - **Combined consequence for clocks `p11` and `1000` ($p \le 42$):** *Every* exterior in the $p \le 42$ census on clock `p11` or clock `1000` admits **zero** moving-wall certificates with $\alpha > 0$ (assuming $h_t - x_t \ge 8$ on `W0`, automatic for every symbolic family $b \ge b_0$).
4. **Proved all-time stationary-wall ($v = 0, D = 0$) orbit obstructions** on `rec0` (3 of 5 phase orbits $j \bmod 5 \in \{1, 2, 3\}$ dead at $K = 4, 3, 8$), `W0` (orbit $j \bmod 3 = 0$ dead at $K = 6$), and `rec2` (16/48 orbits dead at $K \le 6$), plus **Theorem M9** (exact $\bmod\,(b-1)$ carry-flux conservation law) (**COMPUTED + PAPER PROOF**).
5. **Completed 5,936 / 5,936 UNSAT (0 SAT, 0 timeouts)** exhaustive symmetry-reduced $K \le 4$ boundary-SCC `comoving` SAT sweeps (`mw_sat5.cpp`) across `rec0` moving ($D = 10$ for *all* $28 \le N \le 100$; $D = 20$ at $N \in \{72, 88, 96, 104\}$), `rec0` stationary ($D = 0$, $N \in \{8, 16, 24, 32, 40, 48, 56, 72\}$), and `W0` stationary ($D = 0$, *all* $12 \le N \le 96$), plus `16/16` independent `minisat`/`cadical` UNSAT agreement, `486/558 UNSAT` direct rooted exteriors $B \mathbin{+\!\!+} V^b$ above the $p = 42$ census ($N = 44..72$), `52/112 UNSAT` beyond-census unknown inner bands $s_V \le 19$ (`joint_band_wall.cpp`), and **0 genuine two-band ($U \neq V$) moving walls even in Bases 9 and 13** (**COMPUTED**).

| Result | Label | Exact Scope | Key Metric / Artifact |
|---|---|---|---|
| Moving-wall format soundness | **LEAN-VERIFIED** | Any base $b \ge 2$, arbitrary $B, U, J, V, C$, $\alpha, \beta \ge 0$, $\alpha + \beta > 0$ | [`MovingWall.lychrel_of_mwcycle`](../../../lean/P196/MovingWall/Cert.lean) |
| Base-9 & Base-13 positive controls | **LEAN-VERIFIED** | Base 9 (40 edges, $(\alpha,\beta)=(1,1)$, $a \ge 2, k \ge 3$); Base 13 (20 edges, $(1,2)$, $a \ge 3, k \ge 3$) + negative controls | [`Base9Control.lean`](../../../lean/P196/MovingWall/Base9Control.lean), [`Base13Control.lean`](../../../lean/P196/MovingWall/Base13Control.lean) |
| Base-10 `p11` 9-wire (`scc0`) impossibility | **LEAN-VERIFIED** | ALL time, periods, wall widths, bands, centres, and initial phases $\tau_0$ | $K=5$, $3/11 > 2/11$, $3{,}989$ leaves (`11.5x` CEGAR compression), [`P11WireNoGo.lean`](../../../lean/P196/MovingWall/P11WireNoGo.lean) |
| Base-10 `p12` 9-wires (`scc1/2/3`) impossibility | **LEAN-VERIFIED** | ALL time, periods, wall widths, bands, centres, and ALL $\tau_0 \in \mathbb{N}$ (covers all 3 shifts) | $K=6$, $13/96 > 1/8$, $4{,}062$ leaves (`101.0x` CEGAR compression), [`P12WireNoGo.lean`](../../../lean/P196/MovingWall/P12WireNoGo.lean) |
| Base-10 `W0` (`p12/m9`) moving-wall impossibility | **COMPUTED + PAPER PROOF** | ALL $0 < v \le 1/4$ (every $\alpha > 0, \beta \ge 0$ with $h_t - x_t \ge 8$), ALL $N, D, W, V, C$ | $C_8(W_0, G=3) = \emptyset$ ($215{,}235 \to 0$); 3 independent implementations + Base-9 control |
| Stationary-wall orbit obstructions (`rec0`, `W0`, `rec2`) | **COMPUTED + PAPER PROOF** | ALL time, periods, widths, bands ($v = 0, D = 0$, $h_t - x_t \ge K_0$) | `rec0`: $j \bmod 5 \in \{1,2,3\}$ dead at $K = 4, 3, 8$; `W0`: $j \bmod 3 = 0$ dead at $K = 6$; `rec2`: 16/48 dead at $K \le 6$ |
| Base-10 complete `comoving` SAT sweeps | **COMPUTED** | All centre-bearing $s \le 8$ census bands (`report.out`), $W_{\mathrm{cor}} \in \{10, 12\}$, all $\tau, r_U, r_V$ | **5,936 / 5,936 UNSAT, 0 SAT, 0 TO** (`16/16` `minisat`/`cadical` cross-checked) |
| Direct rooted $B \mathbin{+\!\!+} V^b$ ($N = 44..72$) | **COMPUTED** | Clocks `1000`, `p11`, `10`, $W \in \{12, 14, 16\}$ (above $p \le 42$ census) | **0 SAT, 486 / 558 UNSAT** (`230/230 UNSAT, 0 TO` at $W=12$ for `1000` & `p11`) |
| Unknown inner band $s_V \le 19$ (`joint_band_wall`) | **COMPUTED** | `W0 (12,0) W=8` & `rec0 (8,0) W=6` ($s_V = 1..19$); `W0 (12,0) r1 W=6` ($s_V = 9..15$) | **0 SAT, 59 / 119 UNSAT, 60 TO** (validated on Base-9 `W4` & Base-10 `rec0`) |
| Cross-base two-band ($U \neq V$) control | **COMPUTED** | Base 9 `W4` vs all 13 bands $s \le 4$ ($W \le 12$); Base 13 `[16]` vs $s \le 2$ | **0 genuine $U \neq V$ SAT** (every known Base-9/13 moving wall uses $U = V$) |

---

## 2. Moving-Wall Certificate Format & Lean Soundness (`LEAN-VERIFIED`)

### 2.1 Template Definition and 9-Block Reverse-and-Add Transition

In pair-sum coordinates $P_i = d_i + d_{L-1-i} \in \{0, \dots, 2b-2\}$, a two-band moving-wall template with symbolic outer repetition $a \in \mathbb{N}$ and inner repetition $k \in \mathbb{N}$ is defined in [`Norm.lean`](../../../lean/P196/MovingWall/Norm.lean) as:
$$
\operatorname{mwtm}(B, U, J, V, C, a, k)
\;=\;
B \mathbin{+\!\!+} U^a \mathbin{+\!\!+} J \mathbin{+\!\!+} V^k \mathbin{+\!\!+} C \mathbin{+\!\!+} \operatorname{rev}(V^k) \mathbin{+\!\!+} \operatorname{rev}(J) \mathbin{+\!\!+} \operatorname{rev}(U^a) \mathbin{+\!\!+} \operatorname{rev}(B),
$$
representing the canonical base-$b$ integer $n = \operatorname{val}_b(\operatorname{mwtm}(\dots))$ whenever the pair word is carry-normalized and $B$ begins with a non-zero digit sum.

A single reverse-and-add step (`MWEdge` in [`Step.lean`](../../../lean/P196/MovingWall/Step.lean)) splits the 9-block word cleanly by pinning:
- local carry interfaces `(c_B, c_U, c_J, c_V, c_C)` and mirrored carry interfaces across every block boundary,
- exact 1-step transformation of the 5 finite blocks $(B, U, J, V, C)$ with boundary buffer absorption/emission `(daL, daR)` on $U$ (net change $\Delta a = \mathrm{da} - 2 \in \{-2, -1, 0, 1, 2\}$) and `(dkL, dkR)` on $V$ (net change $\Delta k = \mathrm{dk} - 2$),
- a permanent non-palindrome witness index (`palPos`) in the outer prefix $B$, guaranteed never to depend on $a$ or $k$.

**Soundness Theorems ([`Step.lean`](../../../lean/P196/MovingWall/Step.lean), [`Cert.lean`](../../../lean/P196/MovingWall/Cert.lean)):**
- `MovingWall.mwedgeOK_sound` and `MovingWall.mwedge_step`: if the computable Boolean checker `mwedgeOK b e = true`, then for **every** $a \ge \mathrm{minA}(e)$ and $k \ge \mathrm{minK}(e)$, one genuine reverse-and-add step maps `val b (mwtm ... a k)` to `val b (mwtm ... (a + da - 2) (k + dk - 2))` and the source integer is not a base-$b$ palindrome.
- `MovingWall.mwchain_run`: lifts edge chains across $T$ steps for all $a \ge \mathrm{minA}(C)$, $k \ge \mathrm{minK}(C)$.
- `MovingWall.lychrel_of_mwcycle`: if `mwcycleOK b cert B0 U0 J0 V0 C0 = true` with net shifts $\alpha = \sum \mathrm{da} - 2|C| \ge 0$, $\beta = \sum \mathrm{dk} - 2|C| \ge 0$, and $\alpha + \beta > 0$, then `Agent120.Neutral.Lychrel b (val b (mwtm B0 U0 J0 V0 C0 a k))` holds for **every** $a \ge \mathrm{minA}(C)$ and $k \ge \mathrm{minK}(C)$.

### 2.2 Positive and Negative Controls in Bases 9 and 13

- **Base 9 ([`Base9Control.lean`](../../../lean/P196/MovingWall/Base9Control.lean)):** 40-edge moving-wall cycle on $U_0 = V_0 = [1, 1, 15, 15]$, $J_0 = []$, $C_0 = [1, 1]$, $|B_0| = 61$, with $(\alpha, \beta) = (1, 1)$ and `minA = 2`, `minK = 3`. Proves `Base9Control.lychrel_family` for all $a \ge 2, k \ge 3$ and `Base9Control.exists_lychrel`. Negative control: `cert_wrong_centre` rejects $C_0 = [0]$ (`= false`).
- **Base 13 ([`Base13Control.lean`](../../../lean/P196/MovingWall/Base13Control.lean)):** 20-edge moving-wall cycle on $U_0 = V_0 = [16]$, $J_0 = []$, $C_0 = []$, $|B_0| = 72$, with $(\alpha, \beta) = (1, 2)$ and `minA = 3`, `minK = 3`. Proves `Base13Control.lychrel_family` and `Base13Control.exists_lychrel`. Negative control: `cert_wrong_centre` rejects $C_0 = [0]$ (`= false`).

---

## 3. All-Time Impossibility for ALL Base-10 `p11` and `p12` 9-Wires (`LEAN-VERIFIED`)

### 3.1 Physical Semantics (`SustainsNineWire`)

In the base-10 exterior census ($p \le 42$), the four neutral 9-wire exteriors are:
- **`p11` `scc0`:** period $D = 11$, overflow stream $G = [0,0,0,0,1,1,1,0,0,0,1]$ ($S = \sum G = 4$, fold half-length speed $S/(2D) = 2/11$), wire carry stream $E = [0,0,1,1,1,0,1,0,0,1,1]$.
- **`p12` `scc1`, `scc2`, `scc3`:** period $D = 12$, overflow stream $G = [1,0,0,0,1,0,0,0,1,0,0,0]$ ($S = 3$, fold half-length speed $S/(2D) = 1/8$), wire carry stream $E = [1,0,0,1,0,1,0,1,1,0,1,0]$ (the three SCCs are the three cyclic shifts $\tau_0 \bmod 12 \in \{0, 4, 8\}$ of the same 12-step stream).

In [`NineWireCore.lean`](../../../lean/P196/MovingWall/NineWireCore.lean), `SustainsNineWire G E K n tau0 x` formalizes directly on the genuine base-10 reverse-and-add orbit $n_t = \text{Agent120.Neutral.orbit } 10\ n\ t$ that:
1. the digit length grows by the periodic clock $G_{(\tau_0 + t) \bmod D}$ at every step $t \ge 0$,
2. at every step $t$, position $x(t)$ is the first off-wire pair-sum index ($P_t[x(t)] \neq 9$), preceded by a wire of $9$s delivering incoming carry $E_{(\tau_0 + t) \bmod D}$ at position $x(t)$,
3. at least $K$ pair-sum cells remain strictly to the left of the fold ($x(t) + K \le \lfloor L_t / 2 \rfloor$).

### 3.2 Potential-Trie Certificate & CEGAR Adaptive Compression

Every step from a $K$-cell window $w = (P_t[x(t)], \dots, P_t[x(t)+K-1]) \in \{0, \dots, 18\}^K$ uniquely determines the local advance $\Delta x_t = x(t+1) - x(t)$ (moving strictly right on $g_t = 0$ when $w_0 \in \{4, 14\}$ and consuming trailing $9$s) and the successor window prefix (modulo unknown rightmost boundary carries, handled conservatively by branching over all valid next-cell completions).

Rather than checking a uniform depth-$K$ table ($19^K$ entries), `NineWireCore.lean` defines an **adaptive-depth 19-ary decision trie** `WTrie` storing a non-negative integer potential $\phi(\ell) \in [0, M]$ on each live leaf $\ell$ (and `dead` on unreachable leaves). `wireCertOK G E K M num den roots = true` verifies that every transition from a live leaf at phase $\tau$ to every consistent next-phase leaf at $(\tau + 1) \bmod D$ satisfies the linear drift inequality:
$$
\operatorname{den} \cdot \Delta x_t \;+\; \phi(\text{next}) \;\ge\; \operatorname{num} \;+\; \phi(\text{cur}).
$$
Telescoping over $T$ steps gives $x(T) - x(0) \ge (\operatorname{num}/\operatorname{den})\,T - M/\operatorname{den}$. Whenever $\operatorname{num}/\operatorname{den} > S/(2D)$ (`2 * D * num > S * den`), `x(T)` overtakes the fold $\lfloor L_T / 2 \rfloor = \lfloor L_0 / 2 \rfloor + (S/(2D))\,T + O(1)$ in finite time, yielding a contradiction (`NineWire.no_sustained_wire_of_strict : False`).

To generate compact Lean-checkable tries, [`calculation/boundaries/moving-wall/carry-corridors/gen_ninewire_cegar.cpp`](../../../calculation/moving_wall/gen_ninewire_cegar.cpp) runs **CEGAR (Counterexample-Guided Abstraction Refinement)**: starting from depth $1$, it finds negative-weight cycles via Bellman-Ford, expands *only* minimum-depth leaves on those cycles, prunes dead subtrees, and extracts minimal integer potentials.

| Wire Family | Period $D$ | Fold Speed $S/(2D)$ | Proved Wire Speed $\text{num}/\text{den}$ | Max Depth $K$ | Uniform Leaves | CEGAR Leaves (Live / Dead) | Compression | Potential $M$ | Single-Core Compile / Peak RSS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `p11` (`scc0`) | 11 | $2/11 \approx 0.1818$ | $3/11 \approx 0.2727$ | 5 | 45,695 | **3,989** (1,267 / 2,722) | **11.5x** | 50 | `62.47s`, `1.38 GiB` |
| `p12` (`scc1/2/3`) | 12 | $1/8 = 0.1250$ | $13/96 \approx 0.1354$ | 6 | 410,448 | **4,062** (2,181 / 1,881) | **101.0x** | 193 | `68.88s`, `1.39 GiB` |

Because `P12WireNoGo.no_sustained_wire` is universally quantified over `tau0 : Nat`, the single 45 KB certificate rules out **all three** cyclic-shift `p12` 9-wires (`scc1`, `scc2`, `scc3`) for every starting phase, every period $N$, every wall width $W$, every inner band $V$, and every centre $C$.

---

## 4. All-Velocity Moving-Wall Impossibility for `W0` (`p12/m9`) (`COMPUTED + PAPER PROOF`)

### 4.1 Exact Cooldown Automaton Theorem (`C_K(U, G)`)

Let $U$ be a periodic absorbing lattice with clock period $d$ and spatial period $m$, and let $n_t$ be any genuine reverse-and-add orbit matching $U$ strictly to the left of an active defect front $x_t$ ($P_t[c] = L_t[c \bmod m]$ for $c < x_t$, $P_t[x_t] \neq L_t[x_t \bmod m]$) with wall-to-fold margin $h_t - x_t \ge K$.

**Theorem (Cooldown Automaton Reduction — PAPER PROOF).** Suppose the front has an $N$-periodic net shift $D \ge 1$ ($x_{t+N} = x_t + D$ or $x_t - (D/N)t$ bounded) with velocity $0 < v = D/N \le 1/(G+1)$ for an integer cooldown $G \ge 0$. Let $c_t = \lfloor t D / N \rfloor$ be the uniform Bresenham trajectory; then $\Delta c_t = c_{t+1} - c_t \in \{0, 1\}$ has at least $G$ zeros between any two $1$s. Setting $m^* = \min_{0 \le t < N}(x_t - c_t)$ and $y_t = c_t + m^*$, we have $y_t \le x_t$ for all $t$ with equality at some $t^*$ (so $P_{t^*}[y_{t^*}] \neq L_{t^*}[y_{t^*} \bmod m]$), and the $K$-cell window $(P_t[y_t], \dots, P_t[y_t + K - 1])$ traces a closed walk in the finite cooldown automaton $C_K(U, G)$ containing **both**:
1. at least one accepting vertex ($w_0 \neq L_t[j]$), and
2. at least one internal $\Delta y = 1$ edge.

Hence if the union $\operatorname{Cyc}_{\text{acc,pos}}(K_0)$ of strongly connected components of $C_{K_0}(U, G)$ containing both an accepting vertex and a $\Delta y = 1$ edge is **empty** at some $K_0$, then **no moving wall with $0 < v \le 1/(G+1)$ and $h_t - x_t \ge K_0$ can exist on $U$ for ANY period $N$, shift $D$, wall width $W$, inner band $V$, or centre $C$.**

### 4.2 Application to `W0` (`1000_d12_scc0_len9`, Clock `1000`, $m = 9$)

For `W0`, the fold itself advances at speed $S/d = 3/12 = 1/4$. In any moving-wall cycle $B \mathbin{+\!\!+} W_0^a \mathbin{+\!\!+} J \mathbin{+\!\!+} V^b \mathbin{+\!\!+} C$ with $\alpha > 0, \beta \ge 0$, the wall velocity satisfies $0 < v = 9\alpha / N \le 1/4$, which is **entirely covered by $G = 3$ ($1/(G+1) = 1/4$)**! (For any symbolic family valid for all $b \ge b_0$, choosing $b$ large guarantees $h_t - x_t \ge 8$ even if $\beta = 0$.)

Using `W0`'s exact symmetry $\operatorname{step}^4(W_0) = \operatorname{rot}(W_0, 6)$ ($T_s = 4, J_s = 6$, $3\times$ reduction), we obtain:

| Depth $K$ | $C_K(W_0, G=3, \text{all } g)$ (144 phases, $0 < v \le 1/4$) | $C_K(W_0, G=7, g_1\text{-only})$ (72 phases, $0 < v \le 1/8$) |
|---:|---:|---:|
| 1 | 575 | 285 |
| 2 | 2,477 | 1,175 |
| 3 | 11,106 | 5,042 |
| 4 | 32,029 | 14,162 |
| 5 | 111,271 | 45,689 |
| 6 | 202,648 | 76,386 |
| 7 | 215,235 | **0 (EMPTY)** |
| 8 | **0 (EMPTY)** | — |

**Three Independent Implementations + Positive Control:**
1. [`calculation/boundaries/moving-wall/carry-corridors/cooldown_nogo.cpp`](../../../calculation/moving_wall/cooldown_nogo.cpp): `G=3` empty at $K = 8$ (`3.12s`); `G=7, g1_only=1` empty at $K = 7$ (`3.53s` unreduced 1x / `<1s` 3x).
2. [`calculation/boundaries/moving-wall/carry-corridors/w0_2bit_cooldown.cpp`](../../../calculation/moving_wall/w0_2bit_cooldown.cpp): independent C++ encoding matching bit-for-bit on all $K = 1..7$ (`285 -> ... -> 76386 -> 0`).
3. [`calculation/boundaries/moving-wall/carry-corridors/verify_w0_cooldown.py`](../../../calculation/moving_wall/verify_w0_cooldown.py): zero-dependency pure-Python verifier (`60.30s`) that:
   - replays 20 genuine Base-9 big-integer reverse-and-add steps on the `Base9Control` seed (`rev(B0)` advancing at speed $2/5$) and embeds its exact canonical min-envelope $K$-windows as an explicit accepting positive-shift walk inside $C_K(\text{Base9 } W_4)$ for $K = 1..5$ (**PASS**),
   - verifies **Theorem M9** (exact $\bmod\,(b-1)$ carry-flux conservation) on 60/60 random strips across bases 9, 10, 13 (**PASS**),
   - reproduces the exact `W0` 72-phase counts `285 -> 1175 -> 5042 -> 14162 -> 45689 -> 76386 -> 0` in pure Python (**PASS**).

*(Why not Lean-verified for `W0`? Unlike `p11`/`p12`, the `K = 6` SCC of `W0` is dense (`76,386` states), causing single-cycle CEGAR tries to exceed `300,000` leaves — outside the single-core 20-minute Lean kernel budget.)*

---

## 5. Stationary-Wall Obstructions, Theorem M9, and Base-10 SAT Sweeps (`COMPUTED + PAPER PROOF`)

### 5.1 Stationary-Wall ($v = 0, D = 0$) Orbit Obstructions

For a stationary wall ($D = 0$, $\alpha = 0, \beta > 0$), [`calculation/boundaries/moving-wall/carry-corridors/sheared_lat_closure.cpp`](../../../calculation/moving_wall/sheared_lat_closure.cpp) computes the exact all-period, all-width, all-band stationary closure $\operatorname{Cyc}_{\text{acc}}(K)$ on each phase orbit:
- **`rec0` ($p = 8, m = 20$, $\operatorname{step}^4 = \operatorname{rot}_{10}$):** Orbits $j \bmod 5 = 1$ (**DEAD at $K = 4$**), $j \bmod 5 = 2$ (**DEAD at $K = 3$**), and $j \bmod 5 = 3$ (**DEAD at $K = 8$**, `265,202 -> 194 -> 0`). **Only $j \bmod 5 \in \{0, 4\}$ (`rU in {0, 4, 5, 9}` modulo symmetry) can ever host an oscillating stationary wall on `rec0`**, strengthening earlier pinned-front no-go results to arbitrary oscillating fronts.
- **`W0` ($p = 12, m = 9$, $\operatorname{step}^4 = \operatorname{rot}_6$):** Orbit $j \bmod 3 = 0$ (**DEAD at $K = 6$**); Orbits $1$ and $2$ (`rU in {1, 2}`) stay alive up to $K = 11$.
- **`rec2` ($p = 8, m = 48$):** `16 / 48` stationary orbits (**DEAD at $K \le 6$**), `32 / 48` alive at $K = 6$.

### 5.2 Theorem M9 (Exact Mod-$(b-1)$ Carry-Flux Conservation — PAPER PROOF)

Summing the pair-sum transition $P_{t+1}[c] \equiv 2 P_t[c] + \alpha_t[c] - \beta_t[c] + g_t \cdot \mathrm{hi}_t[c-1] \pmod{b-1}$ across any finite moving corridor $[L_t, R_t)$ over an $N$-step cycle with shift $D$ yields an exact linear congruence for the corridor pair-sum residue $S_0 \bmod (b-1)$:
$$
(1 - 2^N)\,S_0 \;\equiv\; \Phi_U(r_U, N, D) - \Phi_V(r_V, N, D) \pmod{b-1}.
$$
Whenever $\gcd(1 - 2^N, b-1) \nmid (\Phi_U - \Phi_V)$ (for base 10, $\gcd(1 - 2^N, 9) \in \{3, 9\}$ whenever $2 \mid N$ and $9$ whenever $6 \mid N$), **no finite wall of ANY width $W \ge 0$ exists** for that $(r_U, r_V, \tau)$ triple. Combined with phase-lock and left-edge band cooldown ([`calculation/boundaries/moving-wall/carry-corridors/band_left_cooldown.cpp`](../../../calculation/moving_wall/band_left_cooldown.cpp)), Theorem M9 eliminates entire $(N, D)$ families algebraically for all $W = 0..\infty$.

### 5.3 Exhaustive `mw_sat5` Comoving SAT Sweeps (Base 10)

[`calculation/boundaries/moving-wall/carry-corridors/mw_sat5.cpp`](../../../calculation/moving_wall/mw_sat5.cpp) (driven by [`calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py`](../../../calculation/moving_wall/hunt_mws5.py)) enforces a monotone comoving corridor $L_s = Z + \lfloor sD/N \rfloor$, $R_s = L_s + W_{\mathrm{cor}}$, pruned by exact $K \le 4$ cyclic boundary-SCC automata on both left ($U$) and right ($V$) walls and exact 1-row forward-backward DP. Validated on Base-9 `W4`, Base-13 `[16]`, Base-10 `rec2 rooted N=8 W=11` (`0.08s`), and Base-10 `W0 rooted N=12 W=34` (`11-14s`).

#### Table A: Complete Zero-Timeout Base-10 `comoving` Cells (`5,936 / 5,936 UNSAT, 0 SAT, 0 TO`)

All cells cover **100% of centre-bearing bands** (`calculation/bands/periodic-bulk-census/main_check/report.out`), **all** band phases $\tau$, **all** rotations $r_V$, and a **complete symmetry-reduced set of $r_U$** (`rU in {0,2,4,6,8}` for `rec0` moving — covering all 20 $r_U$ up to corridor width $W_{\mathrm{cor}}-1$; `rU in {0,4,5,9}` for `rec0` stationary; `rU in {1,2}` for `W0` stationary):

| Outer $U$ | $(N, D)$ | Corridor | Surviving Bands | Jobs | SAT | UNSAT | TO | Notes |
|---|---|---|---:|---:|---:|---:|---:|---|
| `rec0` | `(28, 10)` | `Wcor=10` | 7 | 210 | 0 | 210 | 0 | `15.0s` (smallest $N > 20$ with $\beta > 0$) |
| `rec0` | `(36, 10)` | all $W$ | 0 | 0 | 0 | 0 | 0 | Algebraically empty (phase-lock + M9 + cooldown) |
| `rec0` | `(44, 10)` | all $W$ | 0 | 0 | 0 | 0 | 0 | Empty on `report.out` (`census` 3 bands at `Wcor=12`: 109/140 UNSAT, 31 TO) |
| `rec0` | `(52, 10)` | `Wcor>=10` | 7 | 210 | 0 | 210 | 0 | 2 bands (90 jobs) at `Wcor=12`; 5 bands (120 jobs) at `Wcor=10` |
| `rec0` | `(60, 10)` | `Wcor=12` | 3 | 350 | 0 | 350 | 0 | All 3 bands at `Wcor=12` (`176.7s`) |
| `rec0` | `(68, 10)` | `Wcor=10` | 6 | 280 | 0 | 280 | 0 | `28.7s` (2 bands also at `Wcor=12`: 68/70 UNSAT) |
| `rec0` | `(76, 10)` | `Wcor=10` | 7 | 210 | 0 | 210 | 0 | `34.1s` |
| `rec0` | `(84, 10)`, `(92, 10)` | all $W$ | 0 | 0 | 0 | 0 | 0 | Algebraically empty |
| `rec0` | `(100, 10)` | `Wcor=10` | 10 | 510 | 0 | 510 | 0 | `96.5s` (**closes ALL `rec0 D=10`, $28 \le N \le 100$**) |
| `rec0` | `(72,20),(88,20),(96,20)` | all $W$ | 0 | 0 | 0 | 0 | 0 | Algebraically empty |
| `rec0` | `(104, 20)` | `Wcor=10` | 9 | 330 | 0 | 330 | 0 | `59.5s` (smallest $N > 80$ with $v \le 1/4$) |
| `rec0` | `(8, 0)` | all $W$ | 0 | 0 | 0 | 0 | 0 | Algebraically empty |
| `rec0` | `(16, 0)` | `Wcor=10` | — | 128 | 0 | 128 | 0 | `24.6s` |
| `rec0` | `(24, 0)` | `Wcor=12` | 5 | 192 | 0 | 192 | 0 | `62.2s` |
| `rec0` | `(32, 0)` | `Wcor=10` | — | 1,536 | 0 | 1,536 | 0 | `338.8s` |
| `rec0` | `(40, 0)` | `Wcor=10` | 3 | 240 | 0 | 240 | 0 | `100.0s` |
| `rec0` | `(48, 0)` | `Wcor=10` | 10 | 512 | 0 | 512 | 0 | `130.5s` (9 bands 320 + `(18,11,13,5,7,0)` 192) |
| `rec0` | `(56, 0)` | `Wcor=10` | — | 392 | 0 | 392 | 0 | `77.4s` |
| `rec0` | `(72, 0)` | `Wcor=10` | 9 | 240 | 0 | 240 | 0 | `115.8s` + `61.0s` (`(2,),(4,)` rerun at `to=12s`) |
| `W0` | `(12, 0)`, `(60, 0)` | all $W$ | 0 | 0 | 0 | 0 | 0 | Algebraically empty |
| `W0` | `(24, 0)` | `Wcor=10` | 3 | 48 | 0 | 48 | 0 | `7.8s` |
| `W0` | `(36, 0)` | `Wcor=10` | 2 | 12 | 0 | 12 | 0 | `2.7s` |
| `W0` | `(48, 0)` | `COR(12) W=8` | 4 | 96 | 0 | 96 | 0 | `109.8s` (strictly stronger than `Wcor=10`) |
| `W0` | `(72, 0)` | `Wcor=10` | 9 | 228 | 0 | 228 | 0 | `65.2s` (includes `V=(5,11,8)`, `(13,10,7)`, `(2,)`, `(4,)`) |
| `W0` | `(84, 0)` | `Wcor=10` | 2 | 84 | 0 | 84 | 0 | `17.2s` |
| `W0` | `(96, 0)` | `Wcor=10` | 6 | 128 | 0 | 128 | 0 | `24.6s` (**closes ALL `W0 D=0`, $12 \le N \le 96$**) |
| **TOTAL** | **Complete cells** | `Wcor=10..12` | — | **5,936** | **0** | **5,936** | **0** | **16/16 `minisat`/`cadical` 2nd-solver cross-checked** |

#### Table B: Additional Sweeps (Direct Rooted, Self-Dislocations, `rec2`, Unknown Bands, Cross-Base)

| Sweep | Scope | SAT | UNSAT | TO |
|---|---|---:|---:|---:|
| Direct rooted `B ++ V^b` (`mw_sat5 rooted`) | Clock `1000` `N=48,72 W=12` (`78/78 UNSAT, 0 TO`), `N=48 W=14` (`25/48`); Clock `p11` `N=44,66 W=12` (`152/152 UNSAT, 0 TO`), `W=16` (`119/152`); Clock `10` `N=48 W=12` (`112/128`) | 0 | 486 | 72 |
| `rec0 -> rec0/rec1` non-trivial self-dislocations | `(4,10),(8,0),(12,10),(16,0),(20,10)`, `W=6` (trivial bulk continuations recovered as 10/10 SAT controls) | 0 | 1,898 | 2 |
| `rec2` stationary `(72, 0)` | `Wcor=10`, 4 bands `(2,),(4,),(10,10,4),(14,8,8)` | 0 | 250 | 38 |
| `rec0` stationary `(64, 0)` (partial) | `Wcor=10`, stopped at 10-min cap (`110/1,536`) | 0 | 110 | — |
| Unknown inner band `sV <= 19` (`joint_band_wall.cpp`) | `W0 (12,0) W=8` & `rec0 (8,0) W=6` ($s_V = 1..19$: `52/112 UNSAT, 60 TO`); `W0 (12,0) r1 W=6` ($s_V = 9..15$: `7/7 UNSAT`) | 0 | 59 | 60 |
| Cross-base two-band ($U \neq V$) control | Base 9 `W4` vs all 13 bands $s \le 4$ ($W \le 12$); Base 13 `[16]` vs $s \le 2$ | 0 | all | 0 |

---

## 6. Structural Diagnosis & Exact Remaining Open Gap

Why did **zero** two-band ($U \neq V$) moving walls appear — not only in Base 10 across 8,500+ SAT runs, but **even in Bases 9 and 13**, where Lychrel numbers exist?

1. **Outer-side extinction on clocks `p11` and `1000`:** All four base-10 `p11`/`p12` 9-wires are strictly unsustainable (`LEAN-VERIFIED`), and `W0` admits zero positive-velocity moving walls ($0 < v \le 1/4$, `COMPUTED + PAPER PROOF`).
2. **Two-sided carry rigidity (`U != V`):** On `rec0`, one-sided moving strips exist (`rstar` SAT at `(16,0),(44,10),(52,10)`), and many bands $V$ survive `band_left_cooldown` individually. Yet splicing $U$ on the left to a *different* band $V$ on the right forces a finite wall $J$ to simultaneously absorb $U$'s right-going carry stream and emit $V$'s left-going carry stream while returning to itself modulo $b-1$ (Theorem M9) and satisfying $K \le 4$ cyclic boundary automata on both edges. Even in Base 9 (`W4` vs all $s \le 4$) and Base 13 (`[16]` vs $s \le 2$), **zero genuine $U \neq V$ moving walls exist**; every Lean-verified moving-wall certificate in Bases 9 and 13 relies on a **single self-compatible band ($U = V$)** that can bridge directly to a centre or mirror.
3. **Exact open regions remaining UNDECIDED for Base 10:**
   - Two-band moving walls on `rec0` / `rec1` / `rec2` (or other `p8` SCC lattices) with corridor width $W_{\mathrm{cor}} > 12$, period $N > 104$, $D = 20$ at $N \in \{48, 56, 64, 80\}$, $D \ge 30$, `rec0 (64,0)`, or wider `rec2` stationary walls.
   - Stationary walls ($D = 0$) on `W0` (orbits `rU in {1,2}`) or `rec0` (`rU in {0,4,5,9}`) at $W_{\mathrm{cor}} > 12$ or $N > 96$ (resp. $N > 72$), or paired with an unknown inner band $s_V > 8$ beyond the solved `joint_band_wall` slice.
   - Direct rooted exteriors $B \mathbin{+\!\!+} V^b$ of period $p > 42$ at wider widths $W > 12$ (or clocks other than `1000`, `p11`, `10`).

---

## 7. Verification & Reproduction Commands

### Lean 4.19.0 Verification (Passed)

```bash
python3 tools/verify.py --changed
```
Output: `[rules] 5269 Lean files, 308 projects, OK`, `[build] OK` (8 modules), `[kernel replay] 8 module(s) re-checked by lean4checker in 2.5 min`, `[axioms] 18 endpoints checked` (only `[propext, Classical.choice, Quot.sound]`), `ALL CHECKS PASSED`.

- Single-core build metrics (`lake env lean`, budget $\le 8\text{ GiB}$ and $\le 20\text{ min}$):
  - `P196/MovingWall/P11WireNoGo.lean`: `62.47s`, peak RSS `1,408.6 MB` (`1.38 GiB`), exit 0
  - `P196/MovingWall/P12WireNoGo.lean`: `68.88s`, peak RSS `1,420.5 MB` (`1.39 GiB`), exit 0

### Computational Reproduction

```bash
# 1. Pure-Python W0 72-phase cooldown proof + Base-9 W4 positive control + Theorem M9 check (~60s)
python3 calculation/boundaries/moving-wall/carry-corridors/verify_w0_cooldown.py

# 2. Full W0 G=3 (0 < v <= 1/4) all-velocity moving-wall no-go (K=8 -> 0, ~8s)
g++ -O3 -std=c++17 -o /tmp/cooldown_nogo calculation/boundaries/moving-wall/carry-corridors/cooldown_nogo.cpp
/tmp/cooldown_nogo calculation/obstructions/periodic-tails-no-centre/lat/1000_d12_scc0_len9_0.txt 3 8 8000000 1 0

# 3. rec0 stationary-wall orbit obstructions (j % 5 in {1,2,3} dead at K=4,3,8; append 3 to run orbit 3 only)
g++ -O3 -std=c++17 -o /tmp/sheared_lat_closure calculation/boundaries/moving-wall/carry-corridors/sheared_lat_closure.cpp
/tmp/sheared_lat_closure calculation/boundaries/moving-wall/carry-corridors/lat_b10_p8_0.txt 00000000 8 500000

# 4. Regenerate Lean CEGAR trie certificates P11WireNoGo.lean & P12WireNoGo.lean
g++ -O3 -std=c++17 -o /tmp/gen_ninewire_cegar calculation/boundaries/moving-wall/carry-corridors/gen_ninewire_cegar.cpp
/tmp/gen_ninewire_cegar 00001110001 00111010011 5 3 11 lean/P196/Bands/MovingWall/P11WireNoGo.lean P11WireNoGo
/tmp/gen_ninewire_cegar 100010001000 100101011010 6 13 96 lean/P196/Bands/MovingWall/P12WireNoGo.lean P12WireNoGo

# 5. Re-run any comoving SAT sweep (auto-compiles mw_sat5 & band_left_cooldown into /tmp/p196_mw_bin/)
python3 calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py rec0 28 10 10 4
python3 calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py rec0 52 10 10 6
python3 calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py W0 72 0 10 4
```
