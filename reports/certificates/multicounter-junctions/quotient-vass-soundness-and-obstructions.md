# Multi-Counter Junction Format, Quotient VASS Soundness, and Unified All-Orbit No-Go Theorems

## Conclusions First (with Exact Numbers and Labels)

**No base-10 Lychrel certificate was found in the multi-counter junction format; instead, we prove the general Lean 4 soundness of the multi-counter / quotient-VASS format, verify positive controls in bases 9 and 13, and prove a stronger Lean-checked all-orbit no-go framework that closes base-10 `p11`, all three base-10 `p12` rooted 9-wires, base-10 `W0_p12` growth (`liminf x(t) < ∞`), and all 187 tested base-10 two-band stationary seams (`73/73` Clock-1000 + `114/114` Clock-10).**

1. **Multi-counter junction & quotient-VASS format (`LEAN-VERIFIED`)**:
   - Defined arbitrary-dimension (`d >= 0`) multi-counter junction templates (`MState`, `evalTmpl`), unrolling/rotation (`UnrollSpec`, `unrollState`), exact linear-time single-step verification (`stepAligned_sound`), and VASS cycle certificates allowing negative intermediate counter transfers (`lychrel_of_mcycle`), plus two-ended carry-transducer soundness (`transducer_sound`), finite-semigroup and idempotent band-length lifting (`semigroup_power_lift`, `idempotent_lift`), and abstract quotient-VASS soundness (`lychrel_of_quotient_vass`).
   - Kernel-verified (`decide +kernel`) positive controls in `Controls.lean`: Base 9 (`d = 1`, 20 edges, net `+1`), Base 9 (`d = 2` VASS, 40 edges, net `(+1, +1)` with explicit negative transfer `(+1, -1)` at edge 10), Base 13 (`d = 1`, 20 edges, net `+3`), plus 3 negative controls (`= false`).
   - Standard axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`/`admit`/`native_decide`; passes `lean4checker`.

2. **Unified Bulk+Fold A-Slowed Infimum Front Theorem & Direct RAA Bridge (`LEAN-VERIFIED`)**:
   - Formalized in `NoGo.lean` and `NoGoRAA.lean`: for any left band `bd` (absorbing lattice or neutral wire) on periodic overflow clock `g` (`sumG / (2*T) < 1`) and any periodic advance mask `A` with density `ρ(A) > sumG / (2*T)`, any ordinary base-`b` reverse-and-add orbit `orbit b N0 t` hosting `bd` (`LeftBandOrbit bd N0`) yields an infinite path in the unified bulk+fold quotient graph `unifiedEdges bd K` hitting `isFrontUnified` infinitely often with `limsup ψ(t)/t <= sumG / (2*T)`.
   - Proved soundness of 2-way core peeling (`peelCore_sound`), linear ranking + Bellman-Ford potential (`tooFast`) certificates (`eventually_keep_of_cert`), the Shield Impossibility Lemma (`shield_impossibility_overflow`), zero-allocation literal-Trie level checking (`directLevel_lift_sound`, `directLevel_trace_step`), and the direct `Nat` endpoints `no_raa_orbit_of_iterCert` (`∀ N0, ¬ HasLeftBandOrbit c.bd N0`) and `no_growing_raa_orbit_of_iterCert` (`liminf x(t) < ∞`).
   - Scope of each certified band: **all** ordinary base-`b` integers `N0 > 0`, **all** periods `N >= 1` and **aperiodic** orbits, **all** junction widths and quotients, **all** multi-band stacks, and **all** centres.

3. **Zero-Caveat All-Orbit No-Go Proofs across Base 10 and Open Bases 7, 19, 22 (`LEAN-VERIFIED` + `COMPUTED`)**:
   - Positive controls SURVIVE (`valid_f0 > 0, valid_growing = 1`): Base 2 `01` wire (`K=1..8`), Base 9 `W9` (`K=1..5`), Base 13 `W13` (`K=1..4`).
   - **Kernel-checked end-to-end witness (`LEAN-VERIFIED` in `NoGoB7M6.lean`)**:
     - **Base 7 `01` `m = 6`** (`[5,8,9,7,4,3]`): `b7_m6_no_raa_orbit : ∀ N0, ¬ HasLeftBandOrbit b7_m6_band N0`, closed at `K = 2` (`2,400` cand, `2,118` live0, `rec = 84`), compiling in `220.6s` and `2.95 GB` peak RSS on 1 core (`[propext, Classical.choice, Quot.sound]`, replayed by `lean4checker`).
   - **Total All-Orbit No-Go (`COMPUTED` with `LEAN-VERIFIED` soundness in `NoGo.lean` + `NoGoRAA.lean` and bit-for-bit `directLevelOK` self-check in `emit_nogo_lean.cpp`)**:
     - **Base 10 `p11` (`00001110001`) unique rooted 9-wire**: closed at `K = 8` (`247,332` cand, `rec = 3,446`, `fold_rec = 415`) — closes the entire `p11` neutral-band route for all periods (including `k >= 3` and aperiodic orbits) and all multi-band stacks.
     - **Base 10 `p12` (`100010001000`) all 3 rooted 9-wires** (cyclic shifts of one period-12 stream): all 3 closed at `K = 7..8` (`rec = 17,187 / 23,803 / 10,852`, each using Bellman-Ford `μ_min > v_fold` SCC elimination). Decides the open `p12` 4-lap (`48`-step) and all higher-lap neutral-band questions in `docs/history/research/decimal-lychrel-gap-map-2026-10-29.md`.
     - **Base 7 `001` unique rooted 6-wire**: closed at `K = 5` (`18,711` cand, `rec = 468`, `killed_mumin = 2, 1`, `mult = 14, 21`).
     - **Base 19 `000011` `m = 3`** (`[14,5,17]`): growth no-go at `K = 6`, total no-go at `K = 8` (`rec = 4,995`).
     - **Base 22 `0000100001` both rooted 21-wires**: both closed at `K = 5` (`115,586` cand, `rec = 653`, `fold_rec = 10`).
   - **Growth No-Go (`liminf x(t) < ∞`, i.e., left-band counter drift `Δn_0 <= 0`, `COMPUTED` with `LEAN-VERIFIED` soundness)**:
     - **Base 10 `p12` `W0_p12`** (`[5,18,4,8,1,15,4,0,5]`, `m = 9`, `T = 12`): closed at `K = 7` (`rec = 282,917`, `fold_rec` frozen at `22,773` at `K = 6, 7, 8`). Decides [`N09P12DualGrowth240Gate`](../../boundaries/period12-three-cell/dual-growth-240-step-gate.md) (`(Δq, Δk) = (3, 1)` impossible for all periods `N >= 1`, all junctions `J`, all right bands `U`, all centres `C`) and eliminates all `Δq > 0` orbits on `W0_p12`.
     - **Base 22 `0000100001` `m = 9`** (`[26,34,34,31,27,30,27,23,20]`): closed at `K = 6` (`rec = 56,901`, `fold_rec = 130`).

4. **All-Period Meet-in-the-Middle Two-Band Seam Exhaustion & N01 `W20/V48` Quotient Analysis (`COMPUTED`)**:
   - **N01 `W20/V48` ballistic defect expansion**: over `1,600` steps (`k = 200`), `W20`'s right edge erodes leftward at `v_L ≈ -0.228` cells/step (`-111` at `t=480`, `-346` at `t=1520`), `V48`'s left edge erodes rightward at `v_R ≈ +0.615` cells/step (`+293` at `t=480`, `+935` at `t=1520`), and `V48`'s fold-side edge erodes at `-0.392` cells/step (`-188` at `t=480`, `-596` at `t=1520`). The defect grows ballistically at `+0.843` cells/step (`404` cells at `t=480`, `1,281` cells at `t=1520`) with zero repeated 6-grams; across all `48 × 4 = 192` rotations/small seeds, minimum defect width at `t=160` is `128`. Hence no finite-state quotient of the 616–1217 cell junction can close a VASS cycle unless a new locked seam or interior band stabilizes both fronts.
   - **Base 10 `W0_p12` vs ALL 73/73 Clock-1000 centre-bearing bands** from `round13/band_census/main_check/report.out` (`v = 0`, `L <= 14`, `cap = 1,000,000`): **`73 / 73 PROVED_NONE_ALL_PERIODS(L <= 14)`** (`NONTRIV = 0, TRIV = 0, SKIP_CAP = 0`), covering all periods `N >= 1` and superseding the fixed-width `P=0..11, J=3..6` cell ledger for stationary seams up to `L <= 14`.
   - **Base 10 `W20` vs `V48` + ALL 113/113 Clock-10 centre-bearing bands** (`v = 0`, `L <= 12`, `cap = 1,000,000`): **`114 / 114 PROVED_NONE_ALL_PERIODS(L <= 12)`** (`NONTRIV = 0, TRIV = 0, SKIP_CAP = 0`).
   - **Base 10 `W20` moving (`v = 1/8` and `v = 2/8`, `L <= 10`, `cap = 1,000,000`)** vs `V48` + all 14 surviving Clock-10 bands: **`30 / 30 PROVED_NONE_ALL_PERIODS(L <= 10)`** (`NONTRIV = 0, SKIP_CAP = 0`). Variable-width single 8-step edges `J0 -> J1` (`comoving = 0`, `Q = 1, 2`, `J = 0, 2, 4, 6`) are plentiful (`16, 42, 60, 71, 72` SAT across the 5 shortest Clock-10 bands), confirming SAT-encoding soundness while `mitm_seam` proves no closed moving cycle exists up to `L <= 10`.

5. **Open Bases 7, 19, 22, 25 Status (`UNDECIDED` where remaining crevices stay open)**:
   - Exterior closures at `T <= 12` confirm the remaining live non-killed bands: Base 7 `001001` wire B and `000100101011` wire (`universal_unified` capped at `K = 8`; Fold-Centre SAT UNSAT up to `Clen <= 14` / `<= 12`); Base 19 `01` `m = 4` (`[17,21,13,9]`, Fold-Centre SAT UNSAT `P = 16, Clen <= 12` and `P = 32, Clen <= 2`, timeouts at `P = 16, Clen = 13..16`); Base 22 `0000100001` `m = 6` (`[39,30,18,18,27,36]`, `P = 60` UNSAT `Clen <= 1`, timeouts `Clen = 2..8`); Base 25 `01` `m = 9` (`[23,27,18,35,28,16,15,18,12]`, `universal_unified` capped at `K = 4`). No certificate was found in bases 7, 19, 22, or 25.

---

## 1. Multi-Counter Junction Format and Lean 4 Soundness (`lean/P196/Bands/MultiCounterJunction/`)

### 1.1 Template Model (`Defs.lean`, `Step.lean`, `Cert.lean`)
A `d`-counter template `MState` consists of:
- `head : List Nat` (left exterior literal),
- `segs : List (List Nat × List Nat)` (`d` pairs `(W_i, J_i)` of periodic band tile `W_i` and right-adjacent junction literal `J_i`),
- `mid : Option Nat` (optional middle digit pair `2 * d_mid`).

Given counter vector `ns = [n_0, ..., n_{d-1}]`, `evalTmpl st ns` produces the mirrored full pair-word `H ++ mid ++ H.reverse`, where `H = head ++ W_0^{n_0} ++ J_0 ++ ... ++ W_{d-1}^{n_{d-1}} ++ J_{d-1}`.

Each edge `MEdge` specifies `UnrollSpec` vectors `uSpecs` (unrolling `pre_i` copies to the left, rotating by `rot_i`, unrolling `post_i` copies to the right of band `i`) and `pSpecs` (repacking band `i` in `dst`). Because `stepAligned` operates on the unrolled symbolic template directly (in time linear in literal lengths, independent of `ns`), a single check `medgeOK b d e = true` certifies exact reverse-and-add evolution and non-palindromicity for **every** counter vector `ns >= edgeSub e` (`medge_step`).

A VASS cycle (`mcycleOK b d edges st0 = true`) verifies:
1. `mchainOK b d edges st0 = true` and `endState edges st0 = st0`,
2. exact backward minimum threshold `minCounts d edges` (supporting negative intermediate transfers `sub_i > add_i` along individual edges as long as the threshold keeps every counter nonnegative throughout the cycle),
3. net cycle drift `vecLe (sumSub d edges) (sumAdd d edges)` (every counter has `Δn_i >= 0`) and strict total growth `listSum (sumSub d edges) < listSum (sumAdd d edges)` (at least one `Δn_i > 0`).

Theorem `lychrel_of_mcycle` proves that for every `ns >= minCounts d edges`, `val b (evalTmpl st0 ns)` is a base-`b` Lychrel number (`Lychrel b`).

### 1.2 Two-Ended Carry Transducer, Idempotent Lifting, and Quotient VASS (`Transducer.lean`)
To formalize AgentN01-style carry-matrix lifting and arbitrary finite-state junction quotients:
- `TRun` and `transducer_sound`: models two-ended carry propagation (`norm` low-to-high and high-to-low) across any segment decomposition, proving exact agreement with ordinary base-`b` reverse-and-add.
- `semigroup_power_lift`: in any associative monoid, if `x^{μ + p} = x^μ` (`p > 0`), checking powers `< μ + p` covers all `r ∈ ℕ`.
- `idempotent_lift`: specializes to `M^2 = M` (`μ = 1, p = 1`), proving that checking `r = 0, 1` certifies all `r >= 0` (formalizing the exact lift used in AgentN01's 480-edge checker).
- `QEdge`, `QChainSound`, `lychrel_of_quotient_vass`: lifts VASS cycle soundness to any abstract finite state space `Q` with membership predicate `InState : Q → List Nat → Nat → Prop` (e.g., regular languages / DFA quotients of junctions).

### 1.3 Positive and Negative Controls (`Controls.lean`)
All checked by the Lean kernel via `decide +kernel`:
- `exists_lychrel9` (`b9_d1_edges`, 20 edges, `d = 1`, `minCounts = [2]`, net `+1`).
- `exists_lychrel9_two_counter` (`b9_d2_edges`, 40 edges, `d = 2`, `minCounts = [2, 3]`, net `(+1, +1)` with explicit negative transfer `edgeSub = [2, 2]`, `edgeAdd = [3, 1]` at edge 10 verified by `b9_d2_transfer_edge10`).
- `exists_lychrel13` (`b13_d1_edges`, 20 edges, `d = 1`, `minCounts = [2]`, net `+3`).
- Three negative controls (`neg_wrong_base`, `neg_open_chain`, `neg_corrupted_state`) all reduce to `= false`.

---

## 2. Unified Bulk+Fold A-Slowed Infimum Front Theorem (`NoGo.lean`, `NoGoRAA.lean`)

### 2.1 Why Previous Single-Band Relaxations Left Multi-Counter / Aperiodic Loopholes
In earlier work (`DecimalStatus20261110.md`, Section 3.1), window relaxation `R_K` tracked the fold-aligned window advancing at exact speed `v_fold = sum(g) / (2 * T)`. That excluded single-band periodic centres, but did **not** rule out:
1. two-band / multi-band orbits where an inner growing band absorbs fold growth so the outer band boundary `x(t)` advances strictly slower than `v_fold` (or stands still),
2. moving or variable-width junctions, or
3. aperiodic orbits.

### 2.2 The A-Slowed Infimum Front `ψ(t)` and Unified Graph `Ĝ_K^A(W)`
Fix a left band `W` (absorbing lattice with padding `LP = r9 + 2`, or neutral wire with `LP = 0` and exact carry/carry-out table) on overflow clock `g` of period `T` (`sumG = sum(g)`), and fix any periodic binary mask `A ∈ {0, 1}^P` (`T | P`) with density `ρ(A) = sum(A) / P > v_fold = sumG / (2 * T)`.

Given **any** concrete base-`b` reverse-and-add orbit `N(t) = orbit b N0 t` (`N0 > 0`) with eventual clock `g` hosting `W` on `[x0, x0 + x(t))` (where `x(t)` is the exact maximal band extent, so column `x0 + x(t)` is either off-band or at the fold `H(t)`):
1. Define the tail infimum `I(t) = inf_{s >= t} x(s)` and the A-slowed infimum front:
   `ψ(0) = I(0)`, `ψ(t + 1) = min(I(t + 1), ψ(t) + A(t mod P))`.
2. Then `0 <= ψ(t) <= x(t) <= H(t) - x0`, `ψ(t + 1) - ψ(t) ∈ {0, 1}`, and `ψ(t + 1) = ψ(t) + 1` only when `A(t mod P) = 1`.
3. **A-Slowed Infimum Front Theorem (`psi_hits_x_io`, LEAN-VERIFIED)**: Since `ρ(A) > sumG / (2*T)` while `2*T*H(t) <= sumG*t + C`, `ψ(t)` cannot lag strictly behind `I(t)` forever, hence `ψ(t) = x(t)` for **infinitely many `t`** (so `isFrontUnified` holds infinitely often).
4. **Unified Bulk+Fold Extraction (`extractUnifiedState_step`, LEAN-VERIFIED)**: At every time `t`, extracting the exact window of length `min(K, H(t) - (x0 + ψ(t)))` (mode `BULK` if `rem >= K`, exact fold mode `FOLD(rem, par, mid)` if `rem < K`) obeys the exact finite transition relation `unifiedEdges bd K` and projects homomorphically via `projState K` from depth `K` to depth `K - 1`.
5. **Linear Ranking + Bellman-Ford Potential + 2-Way Core Peeling (`peelCore_sound`, `eventually_keep_of_cert`, LEAN-VERIFIED)**:
   - Every surviving state in an infinite orbit must lie in the 2-way peeled core `peelCore bd K cand peelRounds`.
   - Each SCC in the peeled core is certified either `.transient` (acyclic), `.noFront` (`isFrontUnified = false`), `.tooFast` (Bellman-Ford integer potentials certifying minimum cycle mean `μ_min > v_fold`, contradicting `limsup ψ(t)/t <= v_fold`), `.stationary` (`a = 0` only, permitted in `allowStat = true` growth-no-go mode because `liminf x(t) = ∞` implies `ψ(t) → ∞`), or `.keep` (lifted to depth `K + 1`).
   - If the final level has zero `.keep` states, **no** `LeftBandOrbit bd N0` exists (`no_raa_orbit_of_iterCert`, total mode) or **no** growing `LeftBandOrbit bd N0` with `liminf x(t) = ∞` exists (`no_growing_raa_orbit_of_iterCert`, growth mode).
6. **Shield Impossibility Lemma (`shield_impossibility_overflow`, LEAN-VERIFIED)**: Any stationary shield with `g_t = 1` shifts the high-digit stream by 1; if a periodic shield never admits a leftward-absorbing transition, it cannot seal an overflowing band.

### 2.3 Lean-Verified Witness Module (`NoGoB7M6.lean`) and Build-Budget Boundary
- **`NoGoB7M6.lean` (`LEAN-VERIFIED`)**: Generated by `calculation/boundaries/multi-counter-junctions/emit_nogo_lean.cpp` using zero-allocation literal `Trie NodeCert` / `Trie UnifiedState` constructor trees and chunked `directLevelOK` theorems (`chunk_size = 10`, `decide +kernel`). Proves `MultiCounterJunction.NoGoB7M6.b7_m6_no_raa_orbit : ∀ N0, ¬ HasLeftBandOrbit b7_m6_band N0` (`K = 1..2`, `2,400` candidate states, `2,118` live states). Compiles on 1 core (`lake env lean -j1`) in **220.6s** with **2.95 GB** peak RSS (`[propext, Classical.choice, Quot.sound]`, replayed by `lean4checker`), well inside the 8 GB / 20 min single-core build budget.
- **Heavier witnesses (not committed as `.lean`, reported as `COMPUTED` with `LEAN-VERIFIED` soundness)**:
  - `B7 001` unique rooted 6-wire (`18,711` cand across `K = 1..5`): levels `K = 1..3` alone (`3,243` cand) compiled cleanly in `315.0s` / `5.55 GB` peak RSS; including `K = 4..5` (`15,468` additional cand) exceeds the 8 GB / 20 min single-core kernel budget.
  - `B10 p11` (`247,332` cand), `B10 p12` wires (`497,339+` cand), `B22` wires (`115,586` cand), `B19 m=3`, `B10 W0_p12`, and `B22 m=9` likewise exceed the single-core Lean kernel budget; every one passes both `universal_unified` and the bit-for-bit `directLevelOK` self-checker in `emit_nogo_lean.cpp`, with the mathematical soundness of `directLevelOK` and `NoGoRAA` fully `LEAN-VERIFIED`.

---

## 3. Complete Results Table

### 3.1 Unified Zero-Caveat All-Orbit No-Go Proofs (`universal_unified` + `NoGoRAA`)

| Target Band | Base / Clock | Mask `A` (`ρ(A)` vs `v_fold`) | Result | Depth `K` | Peak `rec` (`fold_rec`) | Label |
|---|---|---|---|---:|---:|---|
| Control `B2 01` wire | `2` / `01` | `100100` (`1/3 > 1/4`) | SURVIVES (`valid_f0 = 3,731`) | `1..8` | `7,816` (`2,747`) | COMPUTED (control) |
| Control `B9 W9` `[1,1,15,15]` | `9` / `1100011000` | `1001001000` (`0.30 > 0.20`) | SURVIVES (`valid_f0 = 4,898`) | `1..5` | `13,756` (`2,124`) | COMPUTED (control) |
| Control `B13 W13` `[16]` | `13` / `1010010000` | `1000010000` (`0.20 > 0.15`) | SURVIVES (`valid_f0 = 3,388`) | `1..4` | `7,796` (`271`) | COMPUTED (control) |
| **Base 7 `01 m=6`** `[5,8,9,7,4,3]` | `7` / `01` | `100100` (`1/3 > 1/4`) | **TOTAL ALL-ORBIT NO-GO** | `2` | `84` (`6`) | **LEAN-VERIFIED** (`NoGoB7M6`) |
| **Base 10 `p11` unique 9-wire** | `10` / `00001110001` | `00100100100` (`3/11 > 2/11`) | **TOTAL ALL-ORBIT NO-GO** | `8` | `3,446` (`415`) | COMPUTED (Lean soundness) |
| **Base 10 `p12` 9-wire 1** | `10` / `100010001000` | `100000100000` (`1/6 > 1/8`) | **TOTAL ALL-ORBIT NO-GO** (`μ_min`) | `8` | `17,187` (`2,382`) | COMPUTED (Lean soundness) |
| **Base 10 `p12` 9-wire 2** | `10` / `100010001000` | `100000100000` (`1/6 > 1/8`) | **TOTAL ALL-ORBIT NO-GO** (`μ_min`) | `8` | `23,803` (`2,708`) | COMPUTED (Lean soundness) |
| **Base 10 `p12` 9-wire 3** | `10` / `100010001000` | `100000100000` (`1/6 > 1/8`) | **TOTAL ALL-ORBIT NO-GO** (`μ_min`) | `7` | `10,852` (`1,104`) | COMPUTED (Lean soundness) |
| **Base 10 `W0_p12`** `[5,18,4,8,1,15,4,0,5]` | `10` / `100010001000` | `100000100000` (`1/6 > 1/8`) | **GROWTH NO-GO (`liminf x < ∞`)** | `7` | `282,917` (`22,773`) | COMPUTED (Lean soundness) |
| **Base 7 `001` 6-wire** | `7` / `001` | `100010000` (`2/9 > 1/6`) | **TOTAL ALL-ORBIT NO-GO** (`μ_min`) | `5` | `468` (`45`) | COMPUTED (Lean soundness) |
| **Base 19 `000011 m=3`** `[14,5,17]` | `19` / `000011` | `001000100010` (`1/4 > 1/6`) | **TOTAL ALL-ORBIT NO-GO** | `8` | `4,995` (`603`) | COMPUTED (Lean soundness) |
| **Base 22 `0000100001` wire 1** | `22` / `0000100001` | `00001000010000100000` (`3/20 > 1/10`) | **TOTAL ALL-ORBIT NO-GO** | `5` | `653` (`10`) | COMPUTED (Lean soundness) |
| **Base 22 `0000100001` wire 2** | `22` / `0000100001` | `00001000010000100000` (`3/20 > 1/10`) | **TOTAL ALL-ORBIT NO-GO** | `5` | `653` (`10`) | COMPUTED (Lean soundness) |
| **Base 22 `0000100001 m=9`** `[26,34,34,31,27,30,27,23,20]` | `22` / `0000100001` | `00001000010000100000` (`3/20 > 1/10`) | **GROWTH NO-GO (`liminf x < ∞`)** | `6` | `56,901` (`130`) | COMPUTED (Lean soundness) |

### 3.2 All-Period Meet-in-the-Middle Two-Band Seam Exhaustion (`mitm_seam`, `COMPUTED`)

| Left Band `W0` | Right Band Set `W1` | Velocity Mask `α` | Width `L` | Cap | Result |
|---|---|---|---:|---:|---|
| Base 10 `W0_p12` (`m=9, T=12`) | All **73** Clock-1000 centre-bearing bands (`report.out`) | `0` (`v = 0`) | `<= 14` | `1,000,000` | **`73 / 73 PROVED_NONE_ALL_PERIODS`** (`NONTRIV=0, SKIP_CAP=0`) |
| Base 10 `W20` (`m=20, T=8`) | `V48` + all **113** Clock-10 centre-bearing bands (`report.out`) | `0` (`v = 0`) | `<= 12` | `1,000,000` | **`114 / 114 PROVED_NONE_ALL_PERIODS`** (`NONTRIV=0, SKIP_CAP=0`) |
| Base 10 `W20` (`m=20, T=8`) | `V48` + all **14** moving-left Clock-10 survivors | `10000000` (`v = 1/8`) | `<= 10` | `1,000,000` | **`15 / 15 PROVED_NONE_ALL_PERIODS`** (`NONTRIV=0, SKIP_CAP=0`) |
| Base 10 `W20` (`m=20, T=8`) | `V48` + all **14** moving-left Clock-10 survivors | `10001000` (`v = 2/8`) | `<= 10` | `1,000,000` | **`15 / 15 PROVED_NONE_ALL_PERIODS`** (`NONTRIV=0, SKIP_CAP=0`) |

---

## 4. What Is Not Claimed (Exact Scope Boundaries)

- **No base-10 Lychrel existence proof** and **no impossibility proof for all of base 10** are claimed; nothing is claimed about `196`.
- Stationary `W0_p12` two-band junctions of width `L >= 15` (with `Δn_0 = 0` and an inner growing band) and `W20` junctions of width `L >= 13` (`v = 0`) or `L >= 11` (`v = 1/8, 2/8`) or non-constant velocity profiles (e.g., periodic breathing widths) remain `UNDECIDED`.
- `W20` itself (on clock `10101010`) and Clock-10 big-SCC lattices beyond the bands proved above remain `UNDECIDED` for all-orbit no-go.
- Capped dense clocks in `E2` (such as `(10)^8`, `(1000)^6`) and exterior periods `> 42` are outside the scope of this work.
- Open bases 7 (`001001` wire B, `000100101011`), 19 (`01 m=4`), 22 (`0000100001 m=6`, `m=86`), and 25 (`01 m=9`) remain `UNDECIDED`.

---

## 5. Reproduction

- **Lean verification**: `python3 tools/verify.py --changed` (compiles all modules in `lean/P196/Bands/MultiCounterJunction/`, replays with `lean4checker`, and checks axioms of all endpoints registered in `lean/registry.d/bands/multi-counter-junction/MultiCounterJunction.json`).
- **C++ / Python computations**: exact build and run commands for every `COMPUTED` claim are documented in `calculation/boundaries/multi-counter-junctions/README.md`.
