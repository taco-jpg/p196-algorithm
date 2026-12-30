# Physical carry conservation with moving interval boundaries

**LEAN-VERIFIED.** This result supplies a kernel-checked necessary condition for an arbitrary-period translated interval in an ordinary reverse-add orbit. It closes the formal connection from actual canonical digits to the moving-boundary congruence used when searching for repeating interfaces. It supplies no returned interface, palindrome-avoidance theorem, or decimal Lychrel seed.

## Provenance and exact new scope

The fixed-interval mod-9 and mod-11 laws already appear in [`round12/t12_m1/flux.py`](../../../calculation/decimal_frontier/period12-seams/one-period-template-return-sat-exclusion/flux.py). [`Agent3CentreBoundaryFlux.md`](../../boundaries/centre-flux/centre-boundary-flux.md) gives weighted charge accounting with a fixed outer cut and a moving physical midpoint. [`MovingWallFormatAndWireNoGo.md`](../../boundaries/moving-walls/certificate-format-and-wire-impossibility.md), Section 5.2, states the moving-wall mod-9 consequence as PAPER PROOF.

The present addition formalizes ordinary-digit carry conservation with **both cuts moving independently**, retains every entering/leaving term, and proves the translated-return divisibility condition for arbitrary period. It does not claim discovery of the earlier basic charge law. The older `verify_mod_b1_flux` differential test uses fixed cuts; its generated displacement variable is unused, so that test alone does not validate moving-cut accounting. No error in the earlier paper theorem is asserted.

## Ordinary arithmetic, not independent carry symbols

Let `N_t` be `Agent120.Neutral.orbit b seed t`, with `b>=2` and `seed>0`. Let `D_t` be its canonical digit list, least significant first, of length `n_t`. Define

\[
P_t(i)=D_t(i)+D_t(n_t-1-i),\qquad
c_t(i)=\text{carry entering column }i\text{ in normalizing }P_t.
\]

The displayed definition of `P_t(i)` applies only when `0<=i<n_t`; set `P_t(i)=0` outside that range. The formal carries are computed by normalizing the actual prefix, `carryAt b P 0 i`. Put

\[
A_t(i)=c_t(i),\quad B_t(i)=c_t(n_t-i),\quad g_t=c_t(n_t)\in\{0,1\}.
\]

For every interior index with `c+g_t<n_t`, the proof derives the exact equation

\[
\begin{aligned}
P_{t+1}(c+g_t)={}&P_t(c+g_t)+P_t(c)\\
&+A_t(c+g_t)-bA_t(c+g_t+1)\\
&+B_t(c+1)-bB_t(c).
\end{aligned}
\]

`normalized_pair_digits` proves that the normalized word, with its actual overflow digit, is precisely the canonical digit list of the ordinary successor. Numbers ending in zero are included. `ordinary_orbit_columns` then derives the column relation directly from the existing ordinary-orbit definitions; no extra physical-soundness assumption is retained in the final theorem.

## Both moving cuts

Write `W_f(L,R)` for the oriented sum on `[L,R)`. It equals the ordinary finite sum when `L<=R`; reversing the cuts negates it. Finite digit fields use zero outside their lists. The final ordinary-orbit return theorem requires `L_t<=R_t` and `R_t+g_t<=n_t` at every `t<T`, followed by `L_T<=R_T<=n_T` at the endpoint. The extra overflow allowance excludes the old last source column on growth steps; it is stronger than merely placing the cuts within the digit row.

Let the current cuts be `L,R` and the next cuts be `L',R'`. Define

\[
\begin{aligned}
F_t={}&W_{P_t}(R,R+g_t)-W_{P_t}(L,L+g_t)\\
&+A_t(L+g_t)-A_t(R+g_t)+B_t(R)-B_t(L)\\
&+W_{P_{t+1}}(R+g_t,R')-W_{P_{t+1}}(L+g_t,L'),\\
K_t={}&W_{A_t}(L+g_t+1,R+g_t+1)+W_{B_t}(L,R).
\end{aligned}
\]

If `S_t=W_{P_t}(L,R)`, exact telescoping gives

\[
S_{t+1}=2S_t+F_t-(b-1)K_t.
\]

The final line in `F_t` accounts for mass crossing both output cuts. It cannot in general be deleted. `BoundaryExample.lean` checks the genuine decimal step `19 -> 110`: one moved interval has residue `3 mod 9`, while omitting these terms incorrectly gives `2 mod 9`. This is a regression example for the formula, not a finite-survival result.

## Arbitrary-period translated-return theorem

Define the weighted accumulation by

\[
\Phi_0=0,\qquad \Phi_{t+1}=2\Phi_t+F_t,
\]

so `Phi_T` is the sum of `2^(T-1-t) F_t` over `t<T`. `ordinary_orbit_accounting` proves the exact accumulated identity, including the analogous weighted internal carry sum.

Suppose the endpoint cuts are translated by a common nonnegative integer `shift`, and the actual endpoint pair row equals the starting row on that translated interval. Then `S_T=S_0`. For every integer `d` satisfying

\[
d\mid b-1,\qquad d\mid 2^T-1,
\]

`ordinary_orbit_translated_flux_dvd` proves

\[
\boxed{d\mid\Phi_T.}
\]

Its inputs are only the base/seed bounds, valid interval bounds at each time, the literal translated return, and the two divisibility facts. All digits, coefficients, carries, overflow values, and fluxes are defined from the actual ordinary orbit. The result permits arbitrary period and interval width. The period-76 decimal specialization proves `3 | Phi_76` because `3 | 9` and `3 | (2^76-1)`.

A candidate satisfying this necessary condition still needs exact root, interval, centre, phase and resource restoration, together with nonpalindromicity at every step. This theorem certifies the arithmetic condition used in that work; it does not construct such a candidate.

## Proof files and verification

| Module | Responsibility |
|---|---|
| `Core.lean` | Exact interval telescoping and both moving-cut corrections. |
| `Physical.lean` | Actual prefix carries, canonical normalization, ordinary one-step semantics. |
| `Cyclic.lean` | Arbitrary-period accumulation and literal translated-return divisibility. |
| `OrdinaryOrbit.lean` | Final endpoints entirely on ordinary reverse-add orbits. |
| `BoundaryExample.lean` | Kernel-checked example requiring the moving-cut terms. |

The project uses Lean 4.19.0, no Mathlib, and imports existing canonical-digit correctness. Registry endpoints permit only `propext`, `Classical.choice`, and `Quot.sound`; the concrete boundary examples use no axioms.

Reproduce the repository gate from its root:

```bash
python3 tools/verify.py --changed <parent-commit>
```

This checks registration and source policy, builds all changed modules, replays declarations with `lean4checker`, and audits endpoint axioms. The public result is limited to the theorems listed in the registry.
