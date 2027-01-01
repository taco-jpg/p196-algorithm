# Joint free-calendar physical stock synthesis (2026-12-31)

**OPEN.** Computed SMT results and a paper-level conditional construction, not a Lean certificate. No positive decimal Lychrel seed obtained. Read in conjunction with [previous checkpoint](../free-calendar-periodic-quotient-20261231/README.md) and original [folded transducer](../../../lean/P196/FoldedCarryTransducer/Definitions.lean). At initial inspection main 1552cb0d0683ea4f8caff3c9d4ab00c3a428a1f0 still stated existence unresolved. Newer verified neutral relay supplies a two-edge birth, not a recurrent seed.

## Constructive criterion with two independent reserves

The model does NOT fix a P53 port profile, period-24 temporal symmetry, growth calendar, stock values, or the allocation of growth to each stock. It does fix temporal period T, exterior/middle/center collar widths E,M,W > 0 and two spatial periods P,R > 0 (the code uses 5-bit phase indices; tested P,R <= 4).

At phase t, let g[t] be the true overflow bit and e[t] the true input-width parity. Put s[t]=g[t]*e[t]. Choose d[t] <= s[t] to allocate the new folded column to the first stock when d=1, and to the second when s-d=1. The cumulative gains are K[t]=sum_{i<t}d[i], J[t]=sum_{i<t}(s[i]-d[i]). The closing parity equation is e[t+1]=e[t] xor g[t], with e[0]=0 and g[0]=1 (cyclic phase rotation). Require K[T]=0 mod P and J[T]=0 mod R. The default strict model requires both gains positive. Non-strict permits one stock to stay fixed; total gain remains positive because e[0]=0, g[0]=1 and parity closes.

For arbitrary independent positive integer reserves r,u, take the folded coefficient word
  E_t ++ prefix(U_t^infinity,rP+K[t]) ++ M_t ++ prefix(V_t^infinity,uR+J[t]) ++ W_t,
with actual optional center 2c_t iff e[t]=1. Every coefficient is 0..18, actual first coefficient >0. Center c_t is a digit 0..9, not a free extra folded pair.

At each input pair q_i and carries l_i,h_i, exact normalized digits A_i,B_i satisfy
  q_i+l_i = A_i+10 l_(i+1)
  q_i+h_(i+1) = B_i+10 h_i.
A_i,B_i in 0..9, carries in 0..1. Initial ports l_0=0,h_0=g. At an even center l_end=h_end; at an odd center 2c_t+l_end=z_t+10h_end, z_t in 0..9. These are precisely original Transition and Terminal. All numeric bitvector sums in these constraints are <=19 (the highest phase increment is <=4 in tested models), so modulo-32 equality is exact integer equality.

For a flat step the folded output at i is A_i+B_i. For growth it is A_i+B_(i-1) with B_(-1)=1. A region whose left edge moves one cell inward has local output B_i+A_(i+1) instead. The true even-to-odd center is twice B_last; the true odd-to-even extra pair is B_last+z_t, already included in the moving W region. For a flat odd phase the next center is twice z_t. Every next phase is indexed modulo T, including the closing edge.

Exterior and stock U are left-fixed. Middle and stock V shift by d. W shifts by s. Carry ports match across all four joins and both periodic tile wraps. At E/U growth the actual B at the end of E equals U's periodic predecessor B. At U/M when d=1 the actual first A of M equals the virtual next A of U; at M/V when growth and d=0 the actual last B of M equals V's periodic predecessor B. When d=1 the last M output instead reads V's actual first A directly. At V/W when s=1 the actual first A of W equals V's virtual next A. Unshifted M or W reads the actual preceding periodic B. Phase indices j_U=K mod P and j_V=J mod R are tracked by recurrence, not reset except on their actual wrap.

These conditions imply the entire coefficient-row transition for ALL independent r,u>=1: repeat the exact carry tiles any number of times (the tile entry/exit carries match), apply the local output formula at each interior position, and use the stated seam equalities at the only positions whose neighbors differ from a periodic continuation. The actual center cases above finish the full word. Nothing depends on the number of repetitions. The final row is the initial phase with reserves (r+K[T]/P,u+J[T]/R), and these increments are nonnegative integers. Thus ordinary iteration repeats the phase invariant forever. Every phase enforces both a high coefficient >=10 and a coefficient outside {0,11}; the original carry criterion then excludes both palindrome-producing patterns. The initial symmetric row is realizable by genuine digits because its head is nonzero and the optional center is even; choose a nonzero high endpoint. Its ordinary normalized image is a positive nonpalindromic seed, and every later normalized image is likewise nonpalindromic. This is a conditional all-time proof, **not a proof of SAT**.

The single arbitrary-period stock model is the same construction with no middle seam and all odd-growth gain to the single stock. The homogeneous-nine model specializes to an opposed-carry stock with q=9 at every phase, but leaves its actual temporal port profile free.

## Actual computed results (Z3 4.13.3.0)

No SAT found. Solver statuses, not kernel-verified UNSAT certificates:

- Direct mixed P53 T48, both initial parities: widths 0..7 UNSAT (16 distinct instances). Even parity widths 8..16 and odd parity widths 8..10 UNKNOWN. Previous exhaustive T24 result alone did not imply this. No equality between the first and second 24 rows was asserted.
- Opposed-nine free-calendar single stock T=8,12,16,24 and (E,W)=(2,2),(4,3),(6,5): 10 UNSAT, 2 UNKNOWN.
- Arbitrary periodic single stock (E,W)=(3,3), T=8,12,16,24, P=2,3: 7 UNSAT, 1 UNKNOWN. Larger (E,W)=(6,4), T=24, P=2,3,4 and (8,5), T=24,36,48, P=3: all 6 UNKNOWN.
- Two independently growing arbitrary stocks (E,M,W)=(3,2,3), T=8,12,16,24, (P,R)=(1,1),(1,2),(2,2): all 12 UNSAT. Larger (6,4,4), P=R=1, T=24,36,48: all UNKNOWN.

Total 45 distinct bounded UNSAT statuses and 24 distinct UNKNOWN statuses (73 solver calls with repeats). These do not refute unbounded collar widths, longer temporal periods, or nonperiodic renewals. No UNSAT proof logs generated. No SAT model means the candidate-only physical replay path was not exercised on a satisfying instance. No Lean binary is available in this runtime. Serotine registration refused at its existing agent limit; no agents were stopped.

## Replay

The four adjacent scripts use Python standard library and system libz3 through ctypes. Run in a directory with all four sources. SAT branches save models to /mnt/data (create it first if needed) and the joint models check genuine full-word normalization, including every phase, four reserve choices, and ordinary integers over three laps. Even passing these finite controls would require the all-count gluing proof and Lean verification before claiming existence.

```sh
python p196_mixed_center_smt.py --multiple 2 --ep 0 --max-width 16 --timeout 1600
python p196_mixed_center_smt.py --multiple 2 --ep 0 --min-width 6 --max-width 9 --timeout 7000
python p196_mixed_center_smt.py --multiple 2 --ep 1 --max-width 10 --timeout 5000
for t in 8 12 16 24; do
 for pair in '2 2' '4 3' '6 5'; do set -- $pair
  python p196_free_calendar_joint_smt.py --T "$t" --E "$1" --W "$2" --timeout 2000
 done
 for p in 2 3; do
  python p196_periodic_stock_joint_smt.py --T "$t" --E 3 --W 3 --P "$p" --timeout 3000
 done
 for pr in '1 1' '1 2' '2 2'; do set -- $pr
  python p196_dual_stock_joint_smt.py --T "$t" --E 3 --M 2 --W 3 --P "$1" --R "$2" --timeout 3500
 done
done
for p in 2 3 4; do
 python p196_periodic_stock_joint_smt.py --T 24 --E 6 --W 4 --P "$p" --timeout 6000
done
for t in 24 36 48; do
 python p196_periodic_stock_joint_smt.py --T "$t" --E 8 --W 5 --P 3 --timeout 7000
 python p196_dual_stock_joint_smt.py --T "$t" --E 6 --M 4 --W 4 --P 1 --R 1 --timeout 7000
done
```

Next constructive target: use the already verified substantial exterior or true center as a fixed boundary, leaving the other boundary, stock calendar, and mixed temporal block independent; longer collars with unconstrained large SMT models timed out, so do not interpret them as exclusions. Alternatively replace the per-cell bitvector encoding by an exact carry-only temporal reconstruction to reduce unknown instances.
