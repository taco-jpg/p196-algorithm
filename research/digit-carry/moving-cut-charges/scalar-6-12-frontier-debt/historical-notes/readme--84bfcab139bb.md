# Arbitrary-calendar 6/12 scalar-tail matching and exact frontier debt

**Status: rigorous paper argument and finite executable controls; no decimal Lychrel seed has been found. No Lean kernel check is claimed.** This is an independent, spatial forward/backward boundary calculation, not a reimplementation of the native temporal cut-port graph. It covers any finite outer head or intervening complementary wall followed by an actual uniform scalar stock. It does not rule out other scalar-wall constructions. The current native #964/#965 issue records could not be retrieved (404); their reported counts are not used as proof premises. Serotine rejected registration at its agent limit. The repository's original foundations were readable; relevant definitions and exact equations are in `lean/P196/Foundations/LychrelDigitSums.lean`, namespaces `Lychrel196`, `DecimalDigits`, and `FoldedDecimal` (notably `next_column_no_overflow`, `next_column_overflow_interior`, `even_center_carry`, `odd_center_carry`, and the center emissions). No new axioms are proposed.

## 1. Exact semi-infinite model

Let `q=(q_0,q_1,...)` be folded mirrored digit sums, outermost first, with every coefficient in `[0,18]`, `q_0>0`, and eventual stock `b` in `{6,12}`. The whole finite head, including any interface between complementary phases, may be arbitrary. Set `H=1_{b>=10}`, `d=b-9H` (6 or 3), `B=2d=18-b`. Define the *minimal* frontier lengths

    r = min { j >= 0 : q_i=b for all i>=j },
    e = min { j >= 0 : q_i ≡ b (mod 9) for all i>=j },
    z = r-e.

`e<=r`; the congruence classes in the physical alphabet are `E_6={6,15}` and `E_12={3,12}`. Define actual forward carries `a_0=0`, `a_{i+1}=floor((q_i+a_i)/10)`; define backward carries `c_i=floor((q_i+c_{i+1})/10)` with `c_i=H` eventually. Both exist uniquely because every scalar coefficient forces its outgoing carry. All carries are bits. Define output digits

    u_i=(q_i+a_i) mod 10,
    v_i=(q_i+c_{i+1}) mod 10.

The *true* clock is `g=c_0`, not a freely chosen bit. For a length-preserving edge F (`g=0`), `q'_i=u_i+v_i`. For an overflow edge G (`g=1`), `q'_0=u_0+1` and `q'_i=u_i+v_{i-1}` for `i>0`. These are exactly the repository's folded emission equations when a scalar completion matches the center. The output is eventually `B`. A finite implementation need append only two scalar coefficients to the normalized head and remove trailing `B` from the output.

## 2. Exact frontier theorem (any clock)

For every admissible semi-infinite word above,

    F: r' = r + [a_r != H],
    G: r' = e+1 = r+1-z.

Moreover, following **every** G, `q'_{r'-1}` is not congruent to `B` modulo 9. In particular, a G cannot retreat merely because a local collar belongs to a cyclic SCC: its exact erasure is determined by the entire rightmost congruence run `z`.

**Proof for F.** If `r=0`, F implies `b=6`, and the result is the uniform `B`, as asserted. For `r>0`, `q'_r=B+a_r-H`, and all columns beyond `r` are stock. If `a_r!=H` this is the last defect. Otherwise let `x=q_{r-1}!=b`. If `x!=9`, its outgoing carry is independent of the incoming bit; since `a_r=H`, the high outgoing carry at this column is also `H`. If `x=9`, both carry directions pass their incoming bits through, and again both outgoing carries are `H`. Hence

    q'_{r-1}-B = 2(x-b)+a_{r-1}-H != 0.

The last inequality follows from `x!=b` and `a_{r-1}-H` in `{-1,0,1}`. Thus F never decreases the frontier. QED.

**Proof for G.** Define the sharp reduction `f(x)=x-9*1_{x>=10}` for `x!=9`; it belongs to `[0,9]`. If two adjacent coefficients `x=q_{i-1}` and `y=q_i` are both sharp (not 9), their outgoing carries are independently forced and direct cancellation in `u_i+v_{i-1}` gives

    q'_i=f(x)+f(y).

Both elements of `E_b` are sharp and have `f=d`. Therefore every `q'_i` for `i>=e+1` equals `B`. If `e>0`, put `x=q_{e-1} not in E_b`, `y=q_e in E_b`. When `x!=9`, the defect at `e` is `f(x)-d`, nonzero and strictly between -9 and 9. When `x=9`, put `a=a_{e-1}`, `K=1_{y>=10}`. The low carry through 9 is `a` and the high incoming carry is `K`, hence

    q'_e = d + a + 9 - 10K,
    q'_e-B = a + 9 - 10K - d.

For `d in {3,6}` and `a,K in {0,1}`, this is nonzero and strictly between -9 and 9. If `e=0`, all coefficients are in `E_b`; true G forces `q_0=d+9`, so `q'_0=d` (and every later output is `B`), with defect `-d`. This proves `r'=e+1`, and in every case the last defect is not in `E_B`. QED.

### Consequences for variable calendars

A growth edge with `z=0` always advances the frontier by one. Any erasing growth edge (`z>0`) requires the final old nonstock coefficient to be 15 when `b=6`, or 3 when `b=12`. `z=1` maintains the frontier, and `z>=2` retreats. F never retreats.

After G the last defect lies in `[d-1,d+10]`: `[5,16]` against new stock 12 or `[2,13]` against new stock 6. For F to produce a last defect congruent to the new stock, F cannot advance (an advancing F gives a defect of magnitude 1). The F formula above then forces, with incoming low carry `a=a_{r-1}`,

    old stock 6: old last defect x=1, a=1, giving new defect 3;
    old stock 12: old last defect x=17, a=0, giving new defect 15.

Neither 1 against 6 nor 17 against 12 lies in the post-G bounds. Thus, apart from a possible initial G, every G with `z>0` must be preceded by **at least two F edges since the previous G**. If there are exactly two F edges, neither can advance, and their initial last defect and the two successive incoming low carries must satisfy

    stock immediately after prior G = 6:  x=8,  a=1, a_next=0;
    stock immediately after prior G = 12: x=10, a=0, a_next=1.

Indeed the intermediate last coefficient must be 17 or 1 respectively, so `2x+a=17` or `2x+a-19=1`. These are backward matching conditions, not sufficient conditions for a head/center return. They retain the real incoming carry, not just the symbol.

## 3. Exact stock debt and a finite-seed existence criterion

Let `q^(t)` be the unique semi-infinite evolution of a finite initial head and scalar tail, `r_t` its frontier, and `G_t` the number of actual growth steps before time t. Put `D_t=2r_t-G_t` (integer, may be negative). The identity from Section 2 is

    D_(t+1)-D_t = 2[a_(r_t)!=H_t]             on F,
    D_(t+1)-D_t = 1-2z_t                      on G.

In particular, if `A_t` is the number of advancing F edges before t and `Z_t` the sum of z on G edges before t,

    D_t = D_0 + 2A_t + G_t - 2Z_t.

This is an exact arbitrary-calendar resource, not a rate approximation. Local recurrence with positive cumulative debt drift cannot preserve a finite scalar reserve. A prospective nonperiodic matched wall must control all prefixes, not just the average growth fraction. In particular any finite period of a genuinely repeatable weighted cut graph must have total debt <=0 to support a nondepleting periodic resource. For a finite directed graph with exact lift and exact integer debt edge labels, a reachable directed cycle of nonpositive total debt is necessary for an infinite walk with bounded-above cumulative debt: otherwise every cycle has positive integer weight and removing cycles leaves a bounded simple path. Such a cycle is sufficient for the resource condition alone, but does **not** itself prove real head/terminal lifting or safety.

### True-center matching, including zero reserve

At time t choose the physical width `N=N0+G_t` and `k=floor(N/2)`, `p=N mod 2`. Require `k>=r`. In the even case represent the first k coefficients as mirrored pairs, and in the odd case append the scalar center `q_k=b`, which is even. The incoming backward carry from the infinite stock at cut k is H.

* Even: the real center condition is `a_k=H`. It is automatic for `k>r`, but must be explicitly checked for `k=r`. This is the actual meeting of the forward and backward carry streams.
* Odd: the real center condition is `floor((b+a_k)/10)=H`, automatic because `b` is sharp; the physical central digit is `b/2`. The low incoming carry still matters for the next center emission.

Assume the next row also has `k'>=r'`, and the input even-center condition holds. All pair emissions away from the terminal are exact. For F on an odd input, the actual new center is `2*((b+a_k) mod 10)` instead of the infinite `u_k+v_k`. If `k>r`, then `a_k=H` and they agree. If `k=r`, `a_k!=H` would force `r'=r+1` on F, contrary to `k'=k>=r'`. Thus this center emission also agrees. For G on an even input, the actual new center is `2*v_(k-1)` rather than `u_k+v_(k-1)`. If `k>r`, the last pair is scalar and both digits equal d. If `k=r`, the input even-center condition implies `a_r=H`. The last defect cannot be in `E_b`: its other member has outgoing carry `1-H`. Hence `e=r` and `r'=r+1`, contradicting `k'=k>=r'`. The problematic case is excluded. For G on an odd input, the old center output plus the last delayed high digit is precisely the infinite `q'_k`; it becomes the final pair. The remaining even F case has no special emitted center. Thus whenever both successive rows satisfy the stated cut bounds and the input even match, their finite physical columns agree exactly. This argument uses both actual parities and does not infer a terminal from a cyclic prefix.

### Constructive all-time conditional theorem

Suppose a finite head with true semi-infinite evolution satisfies

1. `sup_t D_t < infinity`; and
2. for every t, `b_t=12` or `g_t=1` or some actual head coefficient is >=10.

Then a positive decimal Lychrel number exists for the original operation. Choose an integer `N0 >= max(2, 2+sup_t D_t)`, of either parity. Then every row has `N_t >= 2r_t+2`, so there is at least one complete scalar pair, `k_t>r_t`, and the carry/center conditions above hold automatically. For each pair coefficient `x` choose the high digit `min(9,x)` and the low digit `max(0,x-9)`; the outer high digit is positive since `q_0>0`. Use `b_0/2` for an odd center. A scalar pair is unequal in this realization, so the initial positive integer is nonpalindromic. At every subsequent step the folded columns agree with the stated trace by induction, with the true physical width `N_t`. The original no-overflow palindrome criterion is all coefficients <=9. The original overflow palindrome criterion is outer coefficient 11 and every coefficient in {0,11}. An actual scalar pair 6 or 12 excludes the latter, and condition 2 excludes the former. Hence no iterate, including time zero, is palindromic. QED (conditional).

Conversely, for an orbit realizing this semi-infinite model at all times with nonnegative scalar pair reserve `k_t>=r_t`, the debt must be bounded above by `N0`. Thus bounded debt is a necessary resource condition for that kind of matched completion. There is no asserted necessity for arbitrary Lychrel orbits or scalar walls that change their tail model.

## 4. Alternating phase charge and a sharp growth inverse

Define finite-support alternating charges `P=sum_i (-1)^i(q_i-b)`, `L=sum_i (-1)^i(a_i-H)`, and `R=sum_i (-1)^i(c_i-H)`. The carry equations, subtracting stock and shifting an alternating sum by one index, give

    F: P' = 2P + 11(L-R) + 9H,
    G: P' = -d + 11(L+R+H).

For G, the delayed high digit contributes `1-d` at the outside; the difference of the two output digit charges is `11(L+R+H)-1`. This explicitly includes the head port and is an exact integer identity, not just a residue. In particular `P'=-d (mod 11)` after G. In the sharp input subclass (`q_i!=9` for all i), `a_(i+1)=c_i=1_{q_i>=10}`, so `L+R+H=0` and the stronger exact equality `P'=-d` holds. This provides an exact backward scalar matching test in that subclass:

Given a normalized G-output word `w` with eventual stock `B=2d`, set `s_0=w_0`, `s_i=w_i-s_(i-1)` for i>=1. It has a sharp G-preimage with scalar stock b **iff** all `s_i` are in [0,9], `s_0>=1`, and `s_i=d` eventually. The latter is equivalent to `sum_i (-1)^i(w_i-B)=-d`. The recurrence is exact because `w_i=f(q_i)+f(q_(i-1))`, with `w_0=f(q_0)` in true sharp G. Conversely choose `q_0=s_0+9`; for all interior i choose a sharp representative of `s_i` from `{s_i,s_i+9}` (exclude 9), and eventually choose b. These choices are freely independent, and give exact G with actual head growth. For `s_i=0` use 0, for `s_i=9` use 18. This inverse provides a route for backward temporal-cap matching without enumerating a fixed period. The sharp restriction is essential; 9 transmits its input carry, so a general inverse must also match both actual carry histories.

For comparison, modulo-9 mass debt can be tracked by `M=sum_i(q_i-b)`, `K=sum_i ((a_(i+1)-H)+(c_i-H))`. Exact digit-sum balance for a physical scalar completion is `M'=2M-9K-g*d`. It follows by subtracting the baseline digit mass `N*b/2` and the baseline carry count `N*H`; the true scalar center adds no correction when there is a positive pair reserve. Neither this phase charge nor the alternating charge alone supplies the missing cap.

## 5. Independent controls and search scope

`verify.py` uses ordinary Python decimal integer reversal, not only the folded update, for both parities and center tests. The finite controls ran successfully:

- 12,996 normalized heads of length 0..3; all frontier formulas verified;
- 25,992 actual integer transitions with positive scalar-pair reserve, both parities, and exact safety classification;
- 12,656 additional exact transitions with zero pair reserve where the matching premises hold;
- 50,000 deterministic random trajectory edges; 504 erasing growth edges; 3,614 G edges after exactly two F, of which 422 erase; all stated clock filters passed.

The C++ programs are independent **forward spatial** searches, not native temporal graph composition. `scan.cpp` enumerated 246,924 normalized heads of width 0..4, stopping at unsafe edges, repeated states, or head width >14; no safe repeated state was found. Its largest nonmemoized exploration had 35 steps. `neutral_scan.cpp` additionally enumerated the last-coefficient neutral-G roots with length 1..6 (4,952,198 total, 2,613,660 true G), without fixing any calendar. Of the true-G roots, 2,186,922 hit width >14 and 426,738 hit unsafe edges; no repeat or horizon exhaustion occurred (maximum 35 steps). An exact repeated normalized head and stock would give a bounded-debt candidate if its entire repeated trajectory were safe; none was found in these bounded runs. Neither search excludes larger heads, larger intermediate widths, nor unbounded head trajectories with bounded debt. The C++ integer array is sized for the stated small bounds; do not increase its width beyond its allocation.

Reproduce:

    python3 verify.py
    g++ -O3 -std=c++17 scan.cpp -o /tmp/scalar_scan
    /tmp/scalar_scan 4 14
    g++ -O3 -std=c++17 neutral_scan.cpp -o /tmp/scalar_neutral_scan
    /tmp/scalar_neutral_scan 6 14

Logs are retained. The proofs above are paper proofs; no Lean binary was available in the execution environment. A full Lean implementation should connect the exact frontier identities and center induction to `FoldedDecimal.Admissible`, `BadWord`, and the original invariant/existence bridge in `LychrelDigitSums.lean`, and must separately establish a bounded-debt safe trajectory. Do not declare an existence theorem until that final witness is available and checked. No native/Lean proof status is inferred from these computational controls.

## 6. Immediate native handoff

For #964's exact cut-port composition, attach the debt increment `2*delta_frontier-g`, computed by the identities above; retain the `z` count as a run length, not a Boolean. Reject candidate SCC cycles with positive debt; retain only those with an actual head trace, actual terminal port match (even `a_k=H`, odd central equation and parity) and full safety. The erasing G gate and the two-F predecessor conditions can prune temporal edges before matching. Use sharp inverse alternating charge to seed backward cap products only when the entire input row is sharp; otherwise retain 9-transmission carry histories. An exact weighted bisimulation must preserve costs, true clock, parity, and terminal acceptance. Neither local SCC survival nor repeated head prefixes establish bounded debt of a common lifted path. The decisive missing step remains an actual finite initial prefix whose safe orbit has bounded debt, or an alternative complete invariant proving a positive seed.