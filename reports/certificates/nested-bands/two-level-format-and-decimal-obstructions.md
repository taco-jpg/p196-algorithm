# Task F1-C: Two-Level Hierarchical (Nested-Centre) Certificate Format and Base-10 Obstruction Analysis

## Executive Summary & Conclusions

- **Base-10 Lychrel existence via two-level nested-band templates**: **UNDECIDED** (no decimal certificate found; no claim about 196).
- **Two-level format soundness & base-9 positive controls (`LEAN-VERIFIED`)**:
  - Formalized the general two-level absorbing-band template format $\mathrm{tm}_2(B, W, J, V, C; q, r) = B \Vert W^q \Vert J \Vert V^r \Vert C \Vert \overline{V}^r \Vert \overline{J} \Vert \overline{W}^q \Vert \overline{B}$ in Lean 4.19.0 (`lean/P196/NestedBand/{Step,Cert,Base9Control}.lean`, kernel-replayed by `lean4checker`, 17 audited endpoints, axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).
  - Main soundness theorem `NestedBand.lychrel_of_ncycle` proves `Lychrel b (val b (tm2 ... q r))` for **all** $q \ge \text{needQ}, r \ge \text{needR}$ whenever a finite checked cycle satisfies non-shrinking outer/inner drifts ($\Delta q \ge 0, \Delta r \ge 0$) and the non-palindrome guard — covering **both** stationary ($\Delta q = 0, \Delta r > 0$) and moving ($\Delta q > 0, \Delta r > 0$) junctions with arbitrary block rotations.
  - Positive controls in base 9 (`W0 = [1,1,15,15] != V0 = [15,15,1,1]`, `J0 = [1,1]`, `C0 = [15,15]`): stationary 20-edge certificate (`lychrel_base9_stat`, $\Delta q = 0, \Delta r = +1$, all $q, r \ge 2$), moving 40-edge certificate (`lychrel_base9_mov`, $\Delta q = +1, \Delta r = +1$, all $q, r \ge 2$), and negative perturbation control (`bad_rejected`).
- **Complete All-Time Closure of `p11` Exteriors (`LEAN-VERIFIED` + `COMPUTED` + `PAPER PROOF`)**:
  - `THEOREM WIRE-P11`: On the decimal `p11` 9-wire (`00001110001`, $d = 11$, $v_{\text{fold}} = 2/11$):
    - **Stationary ($\Delta q = 0$)**: **LEAN-VERIFIED** universal 28-step finite-time death (`p11_wire_stat_28step_nogo`, valid even for aperiodic/quasi-periodic orbits of any depth $\ge 2$) and all-period stationary impossibility (`p11_wire_stat_no_periodic`, $K = 2$, `[11, 0]`).
    - **Moving ($0 < \Delta q / N < 2/11$)**: **COMPUTED** `Bud=5` ($0 < v \le 1/5$) moving-frame closure empty at $K = 7$ (`[265, 689, 1749, 3955, 5720, 6341, 0]`, 0.04 s; dual C++ `mc_shift_wire` + independent Python `indep_wire_mc.py`, genuine big-integer selftest 0 mismatches, 8/8 neutral-wire positive controls alive), justified by the **LEAN-VERIFIED** `envelope_moving` lemma.
  - Combined with `P11P12PeriodicLeftPartsNoCentre` ($IF(11)$ tail completeness & fold-speed $v = 2/11$ death at $K = 6$) and `ExteriorUniquenessP9P11m`: **100% ALL-TIME CLOSURE** of every $k$-level hierarchical certificate ($k \ge 1$, stationary, moving, or fold-speed; any period $N$, any junction width $|J|$, any inner band $V$ even $s_V > 8$) on every rooted `p11` infinite closed history of period $L \in \{11, 22, 33, 44\}$ and every rooted `p11` 9-wire / uniform-band exterior of period $L \in \{11, 22, 33, 44, 55\}$.
- **Complete All-Time Moving-Seam Closure of Clock-`1000` Exteriors (`LEAN-VERIFIED` + `COMPUTED` + `PAPER PROOF`)**:
  - `THEOREM WIRE-P12`: On the decimal `p12` 9-wire (`(1000)^3`, $d = 12$, $v_{\text{fold}} = 1/8$, all 3 time rotations `scc1, scc2, scc3`):
    - **Stationary ($\Delta q = 0$)**: **LEAN-VERIFIED** universal 25-step finite-time death (`p12_wire_stat_25step_nogo`) and all-period impossibility (`p12_wire_stat_no_periodic`, $K = 2$, `[12, 0]`).
    - **Moving ($0 < \Delta q / N \le 1/8$)**: **COMPUTED** `strict_shift Bud=8` empty at $K = 4$ (`[384, 1007, 1327, 0]`, 0.01 s) and `shift Bud=8` empty at $K = 7$ (`[384, 1007, 1472, 1136, 1500, 391, 0]`, 0.01 s), bit-for-bit identical in C++ and independent Python.
  - Combined with `P12M9SlowFrameDepth6` (`p12m9` `Bud=8` moving death at $K = 7$, independently confirmed here with shift-SCC filtering and Python exact counts for $K = 1..4$) and `P11P12PeriodicLeftPartsNoCentre` ($IF(12)$ tail completeness & fold-speed $K = 6$): **100% ALL-TIME CLOSURE** of every moving-seam ($\Delta q > 0$) $k$-level hierarchical certificate (any $N, |J|, V$) on every rooted clock-`1000` exterior of period $L \in \{12, 24, 36\}$.
- **Stationary `p12m9` Birth-Tower Closure for All $N \le 71$ (`THEOREM OC-B`, `COMPUTED`)**:
  - Over the 9-cycle interfaces of `p12m9` (clock `0001`), every non-periodic birth tower dies (`inf=0, capped=0`): $L=24$ (63/63 die, $\max K=39$), $L=36$ (360/360 die, $\max K=24$), $L=48$ (2,155/2,155 die, $\max K=39$), $L=60$ (13,376/13,376 die, $\max K=23$). Since $12 \nmid N$ is impossible, no stationary $k$-level hierarchical certificate exists on `p12m9` for any $N \le 71$ (any $|J|$, any $V$ even $s_V > 8$).
- **Top-Anchored Inner-Band Closure Across All 186 Centre-Bearing Census Bands (`COMPUTED` + `PAPER PROOF`)**:
  - Clock `1000` (73 bands, 43 complement/orbit classes): **35/73** bands (22/43 classes) closed `ALL_DEAD` in stationary mode ($\max K_0 = 3..25$, leaving only **6 bands / 4 classes** with $T_V \mid 72$); **13/73** bands (8/43 classes) closed `DEAD` in `strict_shift Bud=8` ($K_0 = 4..8$, independent of outer lattice $W$).
  - Clock `10` (113 bands, 64 complement/orbit classes): **38/113** bands (23/64 classes) closed `ALL_DEAD` in stationary mode ($\max K_0 = 2..25$, leaving only **10 bands / 6 classes** with $T_V \mid 48$); **28/113** bands (17/64 classes) closed `DEAD` in `strict_shift Bud=4` ($K_0 = 3..14$, Tier 1 + Tier 2); **2 more** of the 9 surviving `rec0`-moving ($\delta = 10, N \le 100$) classes closed at $(N=60, \delta=10)$ for all phases, all $|J|$, and all $W \neq V$ via `sched_mc top` + the Phase-Shifted Envelope Lemma (`[15,7,9,11,3]` at $K=11$; `[6,6,0,6,0]`/`[15,12,12,15,0]` across all 6 even and all 6 odd $\tau$ phases at $K \le 13$), leaving **7 complement classes** open for `rec0` moving ($\delta = 10, N \le 84$).
  - On `rec2` ($s=48$) and `rec0` ($s=20$) themselves as inner bands (`stat`): **20/24** `jE` symmetry classes (40/48 cuts) of `rec2` and **3/5** (12/20 cuts) of `rec0` die at $K=1..12$ resp. $K=2..5$.
- **Direct Seam Search & Ballistic Defect Explosion (`COMPUTED`)**:
  - **13,916,360** exhaustive full-phase cone-trimmed trajectories (`seam_scan exh`, $T_{\max} = 120$, all $N \le 120$, all $\delta \ge 0$, all relative phases, all transients) across all 6/6 `p12m9 stat N=72` survivors ($L_J \le 3$: 6,646,320 orbits, `min_w@120 = 61`) and all 11 surviving `rec0 stat N=48` / `mov d=10 N<=84` classes ($L_J \le 2$ on all 11, $L_J \le 3$ on 3: 7,270,040 orbits, `min_w@120 = 66`): **0 hits**, universal ballistic defect growth ($\sim 0.5$–$0.7$ columns/step).
  - Beyond-census Free-Inner-Band SAT (`free_band_sat.py`), wider-junction SAT ($L_J = 4, 5, 6$), and simulated-annealing `BEAM` ($L_J = 6, 12, 20$) results are tabulated in Section 6.

---

## 1. Two-Level Hierarchical Format & Lean 4 Soundness (`LEAN-VERIFIED`)

### 1.1 Template Definition
For base $b \ge 2$ and digit-pair lists $B$ (rooted head, non-empty, nonzero leading entry), $W$ (non-empty two-sided absorbing outer band), $J$ (finite outer-to-inner junction), $V$ (non-empty two-sided absorbing inner band), and $C$ (palindromic centre), define for symbolic counts $q, r \in \mathbb{N}$:
$$\mathrm{tm}_2(B, W, J, V, C; q, r) = B \Vert W^q \Vert J \Vert V^r \Vert C \Vert \overline{V}^r \Vert \overline{J} \Vert \overline{W}^q \Vert \overline{B}.$$

In `lean/P196/Bands/Nested/Step.lean`:
- Two-sided absorption of $W$ and $V$ (`(norm b W 1).2 = (norm b W 0).2` and similarly for $W^{\text{rev}}, V, V^{\text{rev}}$) decouples carry propagation across $W^q$ and $V^r$ as soon as $q \ge 2, r \ge 2$:
  - `NestedBand.step_tm2_raw`: proves the exact integer step identity $\mathrm{step}_b(\mathrm{val}_b(\mathrm{tm}_2(B, W, J, V, C; q, r))) = \mathrm{val}_b(\mathrm{tm}_2(B_{\text{raw}}, W_{\text{raw}}, J_{\text{raw}}, V_{\text{raw}}, C_{\text{raw}}; q-2, r-2))$ directly against `Agent120.Neutral.step`.
  - `NestedBand.not_isPal_tm2`: proves non-palindromicity for all $q \ge 1, r \ge 1$ from a single finite check on $B$ and one copy of $W$ (`(LB b B W).take (RB b B W).length != (RB b B W).reverse`).

### 1.2 Cycle Soundness & Base-9 Positive Controls
In `lean/P196/Bands/Nested/Cert.lean`:
- Each edge `e : NEdge` re-associates the raw output with optional rotations $(k_W, k_V)$ and block counts $(p_1..p_4, s_1..s_4)$ via `reassoc_tm2`, shifting $(q, r) \mapsto (q - q_{\text{sub}} + q_{\text{add}},\, r - r_{\text{sub}} + r_{\text{add}})$.
- `NestedBand.lychrel_of_ncycle`: any closed edge cycle passing `ncycleOK b es = true` with $\sum q_{\text{sub}} \le \sum q_{\text{add}}$ and $\sum r_{\text{sub}} \le \sum r_{\text{add}}$ proves `Lychrel b (val b (tm2 ... q r))` for every $q \ge \text{needQ}(es)$ and $r \ge \text{needR}(es)$.
- Positive & negative controls (`lean/P196/Nondecimal/Base9/NestedBand/Control.lean`), all verified with `W0 = [1,1,15,15] != V0 = [15,15,1,1]`, `J0 = [1,1]`, `C0 = [15,15]`:
  1. `lychrel_base9_stat`: 20-edge stationary cycle ($\Delta q = 0, \Delta r = +1$, $\text{needQ} = 2, \text{needR} = 2$).
  2. `lychrel_base9_mov`: 40-edge moving-junction cycle ($\Delta q = +1, \Delta r = +1$, $\text{needQ} = 2, \text{needR} = 2$).
  3. `bad_rejected`: perturbing a single entry of $J$ causes `ncycleOK = false`.

---

## 2. Lower-, Upper-, and Phase-Shifted Envelope Lemmas

### 2.1 Bottom-Anchored Lower Envelopes (`LEAN-VERIFIED`)
For any periodic outer-seam front $c : \mathbb{N} \to \mathbb{N}$ satisfying $c(t + N) = c(t) + \delta$ with $N > 0$:
1. **Stationary ($\delta = 0$, `envelope_stat`)**: $F = \min_{0 \le u < N} c(u)$ satisfies $F \le c(t)$ for all $t$ and $F = c(t^*)$ for some $t^* < N$.
2. **Moving ($0 < \mathrm{Bud} \cdot \delta \le N$, `envelope_moving`)**: $f(t) = \lfloor \delta t / N \rfloor + \min_{0 \le u < N}(c(u) - \lfloor \delta u / N \rfloor)$ satisfies $f(t) \le c(t)$ for all $t$, attains $f(t^*) = c(t^*)$ at some $t^* < N$, advances by $f(t+1) - f(t) \in \{0, 1\}$, shifts by $\delta$ every $N$ steps, and enforces at least $\mathrm{Bud}$ steps between any two $+1$ jumps (`floor_cooldown`). When $\mathrm{Bud} \cdot \delta < N$ (`strict_shift`), the cooldown register $\beta \in \{0, \dots, \mathrm{Bud}-1\}$ must additionally traverse at least one zero-cooldown stay edge ($\beta = 0 \to 0$).

### 2.2 Dual Upper Envelopes & Phase-Shifted Envelopes (`PAPER PROOF`)
- **Top-Anchored Dual (`top_band_mc2`)**: For the rightmost off-$V$ column $d(t)$ with $d(t + N) = d(t) + \delta$, $g(t) = \lfloor \delta t / N \rfloor + \max_{0 \le u < N}(d(u) - \lfloor \delta u / N \rfloor) + 1$ satisfies $g(t) > d(t)$ for all $t$ (so columns $\ge g(t)$ match $V$ exactly), attains $g(t^*) - 1 = d(t^*)$ (accepting top cell below $V$), and obeys the identical $+1$ cooldown $\mathrm{Bud}$ (with $d(t)$ moving strictly slower than fold speed $v_{\text{fold}}$, giving `Bud=8` on clock `1000` and `Bud=4` on clock `10`).
- **Phase-Shifted Envelope Lemma (`sched_mc`)**: For any integer phase shift $r \in \{0, \dots, N-1\}$, shifting the time origin to $u = t - r$ yields a valid deterministic-schedule envelope $f^{(r)}(u)$ / $g^{(r)}(u)$ anchored at band phase $(\tau_0 + r) \bmod T$ with exact shift pattern $ds(u) = \lfloor \delta(u+1)/N \rfloor - \lfloor \delta u / N \rfloor$. Consequently, if for every clock-0 band phase $\tau_0$ there exists at least one shift $r$ whose fixed-schedule graph (`sched_mc`) dies for all spatial cuts $j_0$ (in particular, if **all** even-$\tau$ OR **all** odd-$\tau$ classes die), then **no** $(N, \delta)$ periodic seam exists of any width $|J|$ or any partner band.

---

## 3. Complete Closure of `p11` and Moving Clock-`1000` Exteriors

### 3.1 Real-Arithmetic Stationary 9-Wire Death (`LEAN-VERIFIED`)
In `lean/P196/Bands/Nested/WireNoGo.lean`:
- `wire_step2_sound` links `Agent120.Neutral.step 10`, `val 10`, `digits 10`, and `pairs` directly to the 2-cell stationary transition `wireStep2`.
- `headP11_stream_ok` (`|B|=29`) and `headP12_stream_ok` (`|B|=53`) verify inside the kernel that the rooted heads emit `sP11 = 00111010011` and `sP12 = 100101011010`.
- `wireStep1_nine_trap` proves $w_0 = 9$ is an absorbing trap. Outside $w_0 = 9$, single-pass kernel-checked rank witnesses (`rank1P11`, `rank2P11`, `rank1P12`, `rank2P12`) prove the $K=1$ graph collapses onto a unique cycle in $\le 9$ (`p11`) / $\le 10$ (`p12`) steps, and the restricted $K=2$ graph is a shallow DAG of height $19$ (`p11`) / $15$ (`p12`).
- Hence `p11_wire_stat_28step_nogo` (28 steps) and `p12_wire_stat_25step_nogo` (25 steps, covering all 3 time rotations via $t_0$) prove **universal finite-time death** even for aperiodic/quasi-periodic orbits of any depth $\ge 2$, yielding `p11_wire_stat_no_periodic` and `p12_wire_stat_no_periodic`.

### 3.2 Moving-Seam Closures (`COMPUTED`, Dual C++ + Independent Python)
| Exterior | Mode | Cooldown $\mathrm{Bud}$ | Speed Covered | Depth $K_0$ | Per-Level $|C_{\text{acc}}(K)|$ | Time | Verification |
|---|---|---|---|---:|---|---:|---|
| `p11` 9-wire | `stat` | 1 | $v = 0$ | **2** | `11, 0` | 0.00 s | **LEAN-VERIFIED** + C++ + Python |
| `p11` 9-wire | `shift` | 5 | $0 < v \le 1/5$ | **7** | `265, 689, 1749, 3955, 5720, 6341, 0` | 0.04 s | C++ + Python ($K \le 5$) + big-int |
| `p12` 9-wire (`scc1..3`) | `stat` | 1 | $v = 0$ | **2** | `12, 0` | 0.00 s | **LEAN-VERIFIED** + C++ + Python |
| `p12` 9-wire (`scc1..3`) | `strict_shift` | 8 | $0 < v < 1/8$ | **4** | `384, 1007, 1327, 0` | 0.01 s | C++ + Python ($K = 1..4$) + big-int |
| `p12` 9-wire (`scc1..3`) | `shift` | 8 | $0 < v \le 1/8$ | **7** | `384, 1007, 1472, 1136, 1500, 391, 0` | 0.01 s | C++ + Python ($K = 1..7$) + big-int |
| `p12m9` ($m=9$) | `shift` | 8 | $0 < v \le 1/8$ | **7** | `3360, 13185, 53535, 147735, 472062, 787989, 0` | 15.1 s | C++ + Python ($K \le 4$); confirms `P12M9SlowFrameDepth6` |

Controls (`indep_wire_mc.py` + `reproduce.sh`):
- Genuine big-integer selftests: `p11` (11,925 stay, 1,000 shift), `p12` (11,272 stay, 1,007 shift), `b26` (9,823 stay, 276 shift): **0 mismatches**.
- Positive controls: all **8/8** Lean neutral-wire certificate bases (`b2, b4, b8, b11, b16, b17, b26, b32`) stay **ALIVE** under `mc_shift_wire` at their fold cooldowns (while non-certificate SCCs `b4/b8/b16/b32 scc0` die at $K=2,2,4,4$, matching `tails_no_centre`).

---

## 4. Top-Anchored Inner-Band Closure (`COMPUTED` + `PAPER PROOF`)

Deduplicated audit across all **186** centre-bearing census bands (`BandCentresClock1000T24`, $s \le 8, T \le 400$), with **0** complement-pair inconsistencies, genuine big-integer selftest (0 mismatches across base 9 & base 10), and **9/9** bit-for-bit exact C++/Python state-count agreement (`indep_top_py.py`):

| Clock | Census Bands (Classes) | `stat` `ALL_DEAD` | `strict_shift` `DEAD` | Survivors Matching Target Periods |
|---|---:|---:|---:|---|
| `1000` | 73 (43) | **35 / 73** (22 / 43), $K_0 = 3..25$ | **13 / 73** (8 / 43), $\mathrm{Bud}=8, K_0 = 4..8$ | `p12m9 stat N=72`: **6 bands (4 classes)**: `[8,8,2]`, `[11,8,5]`/`[13,10,7]`, `[7,2,15,14,16,0]`, `[16,7,7,16,1,1]`/`[17,17,2,11,11,2]` |
| `10` | 113 (64) | **38 / 113** (23 / 64), $K_0 = 2..25$ | **28 / 113** (17 / 64), $\mathrm{Bud}=4, K_0 = 3..14$ | `rec0 stat N=48`: **10 bands (6 classes)**: `[2]`, `[10,10,4]`, `[10,10,2,2]`, `[13,13,1,1]`, `[9,15,15,9,3,3]`, `[18,11,13,5,7,0]` |

- **Fixed-`(N=60, delta=10)` `sched_mc top` closures (all phases, all $|J|$, all $W \neq V$)**:
  - Among the 113 clock-10 census bands, 9 complement classes survive `strict_shift Bud=4` and match `rec0`'s $\delta = 10$ twist at $N \le 100$.
  - `V = [15,7,9,11,3]` ($s=5, T=20$, 1 distinct clock-0 phase $\tau = 0$): **5/5 `j0` DEAD at $K = 11$** (4.61 s).
  - `V = [6,6,0,6,0]` / `[15,12,12,15,0]` ($s=5, T=60$, 6 distinct even $\tau$ and 6 distinct odd $\tau$): **5/5 `j0` DEAD at $K = 13$ on ALL 6 even $\tau \in \{0,2,4,6,8,10\}$** AND **5/5 `j0` DEAD at $K \le 13$ ($K=12$ on $\tau=3,9$) on ALL 6 odd $\tau \in \{1,3,5,7,9,11\}$**.
  - This reduces `rec0` moving ($\delta = 10, N \le 84$) to **7 open complement classes**: `[10,10,4]` ($N=52,76$), `[2]` ($N=60,84$), `[17,16,16,17,0]` ($N=60$, 2/5 cuts dead at $K \le 10$), `[2,6,2,0,0]` ($N=60$, 1/5 cut dead at $K \le 6$), `[1,10,1,0,0]` ($N=60$), `[17,2,2,17,0,10,0]` ($N=68$), `[17,6,9,1,7,14,0]` ($N=68$).
- **Non-census `rec2` ($s=48$) and `rec0` ($s=20$) as inner bands (`top_band_mc2`)**:
  - `rec2 stat`: **20/24** `jE` symmetry classes (40/48 spatial cuts) die at $K = 1..12$; only 4 classes (`jE = 26, 40, 41, 47 mod 24`) stay alive; `rec2 strict_shift Bud=4` caps at $K = 8$ (252,226 states).
  - `rec0 stat`: **3/5** `jE` classes (12/20 cuts) die at $K = 2..5$; `rec0 strict_shift Bud=4` caps at $K = 8$ (318,852 states).

---

## 5. Stationary Birth-Tower Closures (`THEOREM OC-B`, `COMPUTED`)

Using patched `calculation/periodic/interface-towers/closed-history-chains/src/ifc.cpp` (`calculation/bands/nested-band-junctions/ifd_sub.patch`, restricting births to the target lattice's hard interface cycle):
- **`p12m9` stationary (clock `0001`, 9-cycle interfaces `p12m9_hard.txt`)**:
  - $L = 24$: `63/63` distinct birth rotclasses die (`inf=0, capped=0, maxK=39`, 0.1 s).
  - $L = 36$: `360/360` die (`inf=0, capped=0, maxK=24`, 0.5 s).
  - $L = 48$: `2,155/2,155` die (`inf=0, capped=0, maxK=39`, 6.8 s).
  - $L = 60$: `13,376/13,376` die (`inf=0, capped=0, maxK=23`, 24.2 s).
  - Since `p12m9` has period $12$, no $12 \nmid N$ can return stationary. Thus **no stationary $k$-level hierarchical certificate exists on `p12m9` for any $N \le 71$** (any $|J|$, any $V$ even $s_V > 8$). At $L = 84$, `602,680` distinct birth classes arise (`UNDECIDED`).
- **`rec0`/`rec1` stationary (clock `01`)**:
  - $N \in \{8, 16, 24, 32, 40\}$ are closed for ALL clock-`01` infinite closed histories by `BirthTowersT16T55` ($L=16$) and `IchTowersT24T32T40T56` ($L=24, 32, 40$).
  - At $L = 48$ (`5,408` birth classes, capped at tower 25 in 90 s due to period-24 doubling towers) and $L = 56$ (`22,644` birth classes, deep tower 0), stationary `rec0` remains **UNDECIDED**.

---

## 6. Direct Seam Searches & Ballistic Defect Growth (`COMPUTED`)

### 6.1 Full-Phase Exhaustive Cone-Trimmed Seam Scan (`seam_scan exh`)
Validated by `seam_scan selftest` (base-9 stationary/moving controls + **800/800** random multi-band `(tauW, tauV)` exact 1..50-step comparisons against a naive 400-wide strip: **0 mismatches**). Every run covers **all** relative clock-aligned `(tauW, tauV)` phase orbits (deduplicated modulo simultaneous complement), **all** `(rotW, rotV)` spatial rotations, **all** periods $N \le 120$, **all** shifts $\delta \ge 0$, and **all** preperiodic transients:

| Outer $W$ | Inner $V$ (Target Slice) | $L_J$ Covered | Total Trajectories | Hits | `min_w@120` |
|---|---|---|---:|---:|---:|
| `p12m9` | `[8,8,2]` (`stat N=72`) | `0..3` | 390,960 | 0 | 66 |
| `p12m9` | `[11,8,5]` (`stat N=72`) | `0..3` | 390,960 | 0 | 65 |
| `p12m9` | `[13,10,7]` (`stat N=72`) | `0..3` | 390,960 | 0 | 63 |
| `p12m9` | `[7,2,15,14,16,0]` (`stat N=72`) | `0..3` | 781,920 | 0 | 67 |
| `p12m9` | `[16,7,7,16,1,1]` (`stat N=72`) | `0..3` | 2,345,760 | 0 | 62 |
| `p12m9` | `[17,17,2,11,11,2]` (`stat N=72`) | `0..3` | 2,345,760 | 0 | 61 |
| **Subtotal `p12m9`** | **All 6/6 `N=72` survivors** | **`0..3`** | **6,646,320** | **0** | **61** |
| `rec0` | `[2]` (`stat N=48`, `mov N=60,84`) | `0..3` | 868,800 | 0 | 77 |
| `rec0` | `[10,10,4]` (`stat N=48`, `mov N=52,76`) | `0..3` | 868,800 | 0 | 77 |
| `rec0` | `[10,10,2,2]` (`stat N=48`) | `0..3` | 2,316,800 | 0 | 71 |
| `rec0` | `[9,15,15,9,3,3]` (`stat N=48`) | `0..2` | 182,880 | 0 | 74 |
| `rec0` | `[13,13,1,1]` (`stat N=48`) | `0..2` | 365,760 | 0 | 72 |
| `rec0` | `[18,11,13,5,7,0]` (`stat N=48`) | `0..2` | 365,760 | 0 | 77 |
| `rec0` | `[17,16,16,17,0]` (`mov N=60`) | `0..2` | 381,000 | 0 | 66 |
| `rec0` | `[2,6,2,0,0]` (`mov N=60`) | `0..2` | 1,143,000 | 0 | 72 |
| `rec0` | `[1,10,1,0,0]` (`mov N=60`) | `0..2` | 457,200 | 0 | 78 |
| `rec0` | `[17,2,2,17,0,10,0]` (`mov N=68`) | `0..2` | 106,680 | 0 | 73 |
| `rec0` | `[17,6,9,1,7,14,0]` (`mov N=68`) | `0..2` | 213,360 | 0 | 70 |
| **Subtotal `rec0`** | **All 11 priority classes** | **`0..2` (`0..3` on 3)** | **7,270,040** | **0** | **66** |
| **Grand Total** | **17 surviving `(W, V)` pairs** | **`0..2` / `0..3`** | **13,916,360** | **0** | **61** |

### 6.2 Simulated-Annealing `BEAM` Search (`L_J = 6, 12, 20`)
Across **43** full-phase `seam_scan beam` runs ($T_{\max} = 120$, $100{,}000$ evaluations each, **4,300,000** evaluations total):
- `p12m9` $\to$ `[8,8,2]`, `[11,8,5]`, `[13,10,7]`, `[7,2,15,14,16,0]` ($L_J \in \{6, 12, 20\}$) and `[16,7,7,16,1,1]` ($L_J = 6$): **13 runs, 0 hits**, `best_w@120` $\in [63, 70]$.
- `rec0` $\to$ `[2]`, `[10,10,4]`, `[10,10,2,2]`, `[9,15,15,9,3,3]`, `[17,16,16,17,0]`, `[17,2,2,17,0,10,0]` ($L_J \in \{6, 12, 20\}$): **18 runs, 0 hits**, `best_w@120` $\in [68, 84]$.
- `rec2` $\to$ `[2]`, `[10,10,4]`, `[10,10,2,2]` ($L_J \in \{6, 12, 20\}$): **9 runs, 0 hits**, `best_w@120` $\in [77, 85]$.
- **`rec0` $\to$ `rec2`** (N01's two-band pair, $L_J \in \{6, 12, 20\}$): **3 runs, 0 hits**, `best_w@120` $= 77, 80, 85$.

### 6.3 Beyond-Census Free-Inner-Band & Wider-Junction SAT
- **Free-Inner-Band SAT (`rec0`, $N=44, \delta=10$, `forbid_W_eq=True`, `cadical195`, no census assumption on $V$)**:
  - $s_V = 1, L_J \in \{0, 1, 2\}$, **all 20 rotations** `rotW=0..19`: **60/60 `UNSAT`** (45.2 s, 53.0 s, 93.5 s).
  - $s_V = 2, L_J = 0$, **all 20 rotations** `rotW=0..19`: **20/20 `UNSAT`** (168.0 s).
  - $s_V = 3, L_J \in \{0, 1, 2\}$ and $s_V = 4, L_J = 0$ (`rotW = 0`): **4/4 `UNSAT`**.
- **Wider-junction SAT (`rec0 -> [10,10,4]`, $N=52, \delta=10$, 4 sampled rotation pairs, `max_conf=80000`)**:
  - $L_J = 4$: **3/4 `UNSAT`**, 1 `TIMEOUT` (156.1 s); $L_J = 5$: 4/4 `TIMEOUT` (marking the current SAT conflict frontier).

---

## 7. Exact Scope of Remaining Open Slices (`UNDECIDED`)

Combining the Lean-verified and computed theorems above with prior repo closures (`P11P12PeriodicLeftPartsNoCentre`, `P12M9SlowFrameDepth6`, `ExteriorUniquenessP9P11m`, `IchTowersT24T32T40T56`), any base-10 two-level hierarchical certificate must lie in one of these exact open slices:

1. **Clock `1000`, `p12m9` stationary ($\Delta q = 0$) at $N \ge 72$** ($12 \mid N$): moving seams ($\Delta q > 0$) and all $N \le 71$ are 100% closed. At $N = 72$, only **6** census bands ($s_V \le 8$) survive `top_band_mc2 stat` — all 6 have 0 hits for $L_J \le 3$ across all phases, leaving $L_J \ge 4$ or $s_V \ge 9$ or $N \ge 84$.
2. **Clock `10`, `rec0`/`rec1` stationary ($\Delta q = 0$) at $N \ge 48$** ($8 \mid N$): $N \in \{8, 16, 24, 32, 40\}$ are closed. At $N = 48$, **6** census classes (`10` bands) survive `top_band_mc2 stat` — all 6 have 0 hits for $L_J \le 2$ (3 through $L_J \le 3$), leaving $L_J \ge 3..4$, $s_V \ge 9$, or $N \ge 56$.
3. **Clock `10`, `rec0`/`rec1` moving ($\Delta q > 0$)**:
   - $\delta = 10, N \in \{44, 52, 60, 68, 76, 84\}$: 0 census bands match $N=44$ ($s_V = 1, 2$ closed for $L_J = 0$..2/0 across all 20 rotations); **7** census classes survive for $N \in \{52, 60, 68, 76, 84\}$ — all 7 have 0 hits for $L_J \le 2$ (2 through $L_J \le 3$); `sched_mc bot` kills `3/20` cuts at $N=52$.
   - $\delta \ge 20, N \ge 88$ ($N = 88$ has 0 compatible census bands; $N = 96$ has 3 classes `[2]`, `[10,10,2,2]`, `[13,13,1,1]`, already scanned at $L_J \le 2..3$).
4. **Clock `10`, `rec2` ($s = 48$) and 83 big-SCC `IF(8)` lattices**: stationary $N \ge 48$ (with 38/113 census bands closed independent of $W$, and 20/24 `rec2` inner cuts closed) and moving $\delta \ge 32, N \ge 132$ (`rec2`: $\delta \ge 48, N \ge 200$; with 28/113 census bands closed independent of $W$).
5. **Unexplored clocks / periods $p > 42$** (including capped `(01)^16` and open words in `ExteriorPeriods41to56`).

---

## 8. Deliverables & Reproduction

- **Lean 4.19.0 (`python3 tools/verify.py --changed` -> `ALL CHECKS PASSED`, 17 endpoints kernel-replayed by `lean4checker`)**:
  - `lean/P196/Bands/Nested/Step.lean`
  - `lean/P196/Bands/Nested/Cert.lean`
  - `lean/P196/Nondecimal/Base9/NestedBand/Control.lean`
  - `lean/P196/Bands/Nested/WireNoGo.lean`
  - `lean/registry.d/nondecimal/base9/nested-band/NestedBand.json`
- **Reproducible Computation (`bash calculation/bands/nested-band-junctions/reproduce.sh` -> `ALL REPRODUCE CHECKS PASSED` in ~2 min; `--full` ~6 min)**:
  - `calculation/bands/nested-band-junctions/mc_shift_wire.cpp` & `calculation/bands/nested-band-junctions/indep_wire_mc.py`
  - `calculation/bands/nested-band-junctions/top_band_mc2.cpp` & `calculation/bands/nested-band-junctions/indep_top_py.py`
  - `calculation/bands/nested-band-junctions/sched_mc.cpp`, `calculation/bands/nested-band-junctions/seam_scan.cpp`
  - `calculation/bands/nested-band-junctions/ifd_sub.patch` (51-line diff on `calculation/periodic/interface-towers/closed-history-chains/src/ifc.cpp`), `p12m9_hard.txt`, `rec0_hard.txt`, `bands_1000.txt`, `bands_10.txt`, `reproduce.sh`
- **Result Note**: `results/certificates/nested-bands/two-level-format-and-decimal-obstructions.md` (10 lines).
