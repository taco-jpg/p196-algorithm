# X07 zero-neighbor potential: scope, mechanism, intake

**Verified frozen source:** commit [`88dd5fc0146302409619782e7b1bbd383686fc8c`](https://github.com/taco-jpg/p196-algorithm/commit/88dd5fc0146302409619782e7b1bbd383686fc8c) passed the complete selected X07AdaptiveZeros project gate: **14 module builds, 14 fresh official kernel replays, 59 registered endpoint axiom audits, 和 source rules**. [Run51521569175](https://github.com/taco-jpg/p196-algorithm/actions/runs/51521569175), job159226377927, produced report artifact17742151846 和 source/object artifact17742151842. The pinned report is `evidence/github_51521569175_receipt.json` in the intake bundle. All14 proof sources, including `ReturnGrowth.lean` 和 `ZeroFrontReview.lean`, match its SHA256 entries. The intake changes only registry scope metadata 和 this report. Canonical integration 和 repository-wide verification remain separate; neither is claimed by this project receipt.

## Result 和 scope

Write
\[
N_r=11\,10^r(10^{r+2}-1),\qquad
T(n)=n+\operatorname{reverse}_{10}(n).
\]
`integer_no_return_potential` (`ReservePotential.lean`) states, for natural parameters,
\[
r\ge20,\quad 3h+38\le4r
\quad\Longrightarrow\quad
T^{16+h}(N_r)\ne N_s\quad\text{for every }s.
\]
All clocks count ordinary decimal additions. The finite exclusion window grows approximately as \(4r/3\). `return_time_potential` additionally states that any return at positive time \(m\), with \(s\ge2\), must satisfy \(4r<3(m-16)+38\); Lean uses natural subtraction. Existing early-time exclusion handles \(m<16\).

These statements concern the X07 family. They do not establish that the orbit starting at 196 reaches this family, that any member avoids every palindrome, or that a decimal Lychrel number exists.

## Actual carry geometry

A folded column is \(q_i=d_i+d_{L-1-i}\), with normalization carries \(c_i\) 和 terminal carry \(g=c_L\in\{0,1\}\). A zero band is \(q_i=0\) for \(a\le i<b\). `gapStep` (`Local.lean`) transports its endpoints by the actual carries:
\[
(a',b')=
\begin{cases}
(a+c_a,b-c_{L-b}),&g=0,\\
(a+1,b),&g=1.
\end{cases}
\]
`zero_gap_step` proves the transported zero predicate. `gapBounds` (`Trajectory.lean`) uses the actual `iterPairs` word 和 width at each iteration; `ordinary_zero_gap` connects it to a canonical decimal orbit. An empty or inverted tracked interval simply supplies a vacuous zero predicate.

The stronger neighbor formulas require \(a+2\le b\). For
\[
F(g,p,d)=
\begin{cases}
1,&g=0,\ \lfloor(p+d)/10\rfloor=1,\\
(p+d)\bmod10+p\bmod10,&g=0,\ \lfloor(p+d)/10\rfloor=0,\\
p\bmod10+\lfloor(p+d)/10\rfloor,&g=1,
\end{cases}
\]
`left_front_transition` (`Front.lean`) 和 `right_front_transition` establish
\[
q'_{a'-1}=F(g,q_{a-1},c_{a-1}),\qquad
q'_{b'}=F(g,q_b,c_{L-b-1}).
\]
`right_entry_carry` supplies \(c_{L-b}=\lfloor(q_b+c_{L-b-1})/10\rfloor\). Both sides arise from the same canonical word; freely chosen carry inputs are used only in the explicitly weaker relaxation below.

## Potential certificate 和 telescoping

`frontPotential` (`Potential.lean`) defines
\[
\phi(p)=\begin{cases}
0&p\le1,\\1&2\le p\le3,\\2&4\le p\le7,\\3&8\le p\le18.
\end{cases}
\]
The private `front_certificate`, evaluated by Lean's kernel, checks all \(2\cdot19\cdot2=76\) triples \((g,p,d)\). Public theorems `front_step_bounded` 和 `front_potential_step` give \(F\le18\) 和
\[
4\mathbf1_{g=0}\left\lfloor\frac{p+d}{10}\right\rfloor+
\phi(F(g,p,d))\le\phi(p)+(1-g).
\]
Set \(P_t=\phi(q_{a_t-1})+\phi(q_{b_t})\). The physical front identities imply `gap_potential_step` (`TemporalPotential.lean`):
\[
4a_{t+1}+4b_t+P_{t+1}
\le4a_t+4b_{t+1}+P_t+2+2g_t.
\]
`gap_potential_trajectory` telescopes this inequality while every source row has span at least two:
\[
4a_t+4b_0+P_t+2L_0
\le4a_0+4b_t+P_0+2t+2L_t.
\]
The established `DecimalWidthGrowth.width_upper_potential` supplies
\(2L_t\le2L_0+t+O(q_0)\). Consequently,
\[
4a_t+4b_0+P_t\le4a_0+4b_t+P_0+3t+O(q_0).
\]
The existing outer potential is reused directly. No terminal outer-potential term is inserted into this bound.

## Span bootstrap 和 the constant 38

`zero_gap_potential_reserve` (`ReservePotential.lean`) proves by strong induction that
\[
4a_0+3h+P_0+O(q_0)+5\le4b_0
\]
keeps every span through \(h\) at least two. `zero_gap_nonempty_potential` weakens the final reserve to **+2**, proving only \(a_h<b_h\). For each earlier \(j<h\), \(3j+5\le3h+2\), so the stronger source-span lemma applies wherever a physical front identity is needed. The last row may be a singleton; no singleton front identity is assumed.

At ordinary time16 the existing phase table gives \(L_0=2r+10\) 和 zero band \([8,r)\). `regular_front_values` (`PhasePotential.lean`) establishes
\[
q_0=8,\qquad q_7=3,\qquad q_r=5.
\]
`regular_initial_potential` evaluates
\(O(8)+\phi(3)+\phi(5)=1+1+2=4\).
Thus \(4\cdot8+3h+4+2\le4r\) becomes exactly \(3h+38\le4r\).

`regular_no_return_of_gap` (`Application.lean`) turns the surviving zero into a target contradiction. Any canonical target \(N_s\) has width \(2s+4\); current width at least \(2r+10\) forces \(s\ge r+3\). The established `W_zero_positions` permits zero pair-columns only at \(i=1\) or \(i=2s+2\). A tracked index in \([8,r)\) is neither. Canonical uniqueness 和 `PaperX07Predecessors.decimal_orbit_eq` transfer this contradiction to the ordinary integer orbit, including small target parameters automatically excluded by width.

## Prior work 和 verified quantitative corollary

The phase table, canonical correspondence, `W_value`, `W_length`, `W_zero_positions`, `early_no_return`, 和 both width potentials are inherited results. `late_no_return_sharper` in `PaperRegularNoReturn/Main.lean` already excludes \(2h+9\le r\). `ordinary_fast_reserve` in `PaperSharpReserves/Ordinary.lean`, specialized in `integer_no_return_fast_reserve` (`Reserves.lean`), supplies the stronger baseline \(\lceil3h/2\rceil+9\le r\). Those foundations are reused, not claimed as discoveries here.

`width_lower_terminal_potential` (`ReturnGrowth.lean`) retains the terminal term of the existing lower-width induction, using its established one-step law. `regular_target_outer` identifies target coefficient1, whose lower potential is4. Consequently, `regular_return_width` obtains
\[
h+8r+27\le8s
\]
for a late return. Combining it with the new time bound yields `integer_return_parameter_growth`:
\[
r\ge20,\ m\ge1,\ s\ge2,\ T^m(N_r)=N_s
\Longrightarrow 7r+11\le6s.
\]
`alltime_fixed_shift_exclusion` consequently excludes every positive return to \(N_{r+c}\) whenever \(6c<r+11\). `no_unbounded_variable_time_fixed_shift` allows the proposed return time to vary with \(r\).

Qualitative exclusion of unbounded fixed shifts already follows from combining the older paired reserve with the older width bound: \(13r+26\le12s\). The verified improvement is quantitative: the new bound is \(14r+22\le12s\), strictly stronger throughout \(r\ge20\). Larger target parameters remain possible under these necessary conditions.

## Collision boundary 和 limitations

`ZeroFrontReview.singleton_front_counterexample` uses canonical19010, whose next value is20101. This regression is included in the successful14-module gate. Its singleton zero pair-column has overlapping reflected carries; the predicted next neighbor is1 while the actual column is2. This refutes extension of the neighbor identity to span one. It does not refute `zero_gap_step`.

`JointCycle` studies independent carry inputs at the outer column 和 two fronts. `cycle_certificate` gives an eight-edge cycle with erosion6; `initial_reaches_cycle` connects phase data \((8,3,5)\) to it in six edges with erosion3. `joint_potential_rate_lower_bound` proves that any signed joint-state potential satisfying every relaxed edge inequality must obey \(3w\le4A\), where \(w\) weights erosion 和 \(A\) is the per-step allowance. For positive \(w\), this relaxation cannot certify a rate below \(3/4\). `JointCycle.phase16_prefix_reserve` (`JointCycleRepeat.lean`) keeps every source span at least two over \(n\) repetitions when \(r\ge6n+13\). Actual common-word carry compatibility remains unproved; these abstract cycles are not presented as decimal trajectories.

`zero_free_row_value` (`ZeroFreeRow.lean`) computes the actual \(N_{20}\) orbit at39 by `decide +kernel`. `no_zero_column_at_39` proves every folded pair-column positive; individual decimal digits can still be zero. `not_alltime_zero_criterion` therefore rules out perpetual existence of a zero pair-column on this orbit. Time39 lies beyond the guaranteed \(N_{20}\) window ending at30. This example proves neither a palindrome nor an X07 return.

The remaining collision obligation is to derive a useful post-collision invariant from one actual canonical word with coupled carries: resolve singleton overlap/exhaustion, then control the orbit after the tracked zero disappears. An independent-port relaxation or an assertion of permanent zero-column persistence does not discharge that obligation.

## Source map

All new modules below use namespace `X07AdaptiveZeros` unless noted. Prefix: `lean/P196/X07AdaptiveZeros/`. File stems above identify modules; public theorem names appear without a file-stem namespace prefix.

| Files | Role |
|---|---|
| `Local.lean`, `Trajectory.lean`, `Application.lean` | Actual gap transport, canonical bridge, target exclusion |
| `Potential.lean`, `Front.lean`, `TemporalPotential.lean` | 76-case certificate, physical neighbors, telescoping |
| `PhasePotential.lean`, `ReservePotential.lean`, `Reserves.lean` | Initial values, span bootstrap, reserve comparison |
| `ReturnGrowth.lean` | Verified terminal-aware target-growth corollaries |
| `ZeroFrontReview.lean` | Verified singleton audit; subnamespace `ZeroFrontReview` |
| `JointCycle.lean`, `JointCycleRepeat.lean` | Relaxation obstruction; subnamespace `JointCycle` |
| `ZeroFreeRow.lean` | Actual time39 zero-column limitation |

Prior source locations: `lean/P196/PaperRegularNoReturn/{Main,Values}.lean`, `lean/P196/PaperRegularFamily/`, `lean/P196/PaperSharpReserves/Ordinary.lean`, 和 `lean/P196/Foundations/LychrelDigitSums.lean`. The intake manifest pins every proof source to the successful project receipt. Its metadata/report correction does not claim a later canonical or repository-wide gate.


## Subsequent direct-width research checkpoint

The14-module verification above remains pinned to88dd5fc0. New LivePotential/WidthCharge sources are preserved on the dedicated branch, outside that successful gate. LivePotential compiled and passed official replay locally; full disk interrupted its final axiom audit. WidthCharge is a complete draft pending compiler/replay gates. Its candidate conclusion is6*r+8<=5*s. TargetWidthCharge is separately excluded under pending/, with a candidate target-specific constant improvement to6*r+10<=5*s. Neither candidate is claimed established here.

JointWidthCycle.lean passed local compilation, official replay and four axiom audits, with unchanged dependency hashes. Its16-edge independent-input relaxation cycle has10 erasures and4 overflows; any universal potential inequality weight*erosion+H(next)<=H(current)+allowance*overflow requires5*weight<=2*allowance. No ordinary decimal realization is asserted.
