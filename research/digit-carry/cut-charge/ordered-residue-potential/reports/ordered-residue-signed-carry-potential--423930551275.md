# Ordered-residue signed carry potential

**Status:** exploratory numerical synthesis, no positive certificate, no Lean theorem. The exact transducer identities below use ordinary decimal arithmetic. The original repository definitions are unchanged.

## Construction goal

For residue-zero inputs of width >=2, let q_0,...,q_(m-1) be the folded pair sums from the true outside inward, p be the width parity, and c the actual center (sentinel 10 for even width). Define prefix residues r_i=sum_(j<i)q_j mod 9. Seek rational weights for

    P = A_p(q_0) + sum_(1<=i<m) W_p(r_i,q_i) + C_p(r_m,c).

If P<=0 on both exact bad-input languages and P(step(n))>=lambda_g P(n) with lambda_0,lambda_1>0 for all canonical residue-zero inputs, then every nonpalindromic positive seed with P>0 is an actual Lychrel seed. Width never decreases; digit mass residue doubles modulo 9, hence residue zero is preserved. This is an unconditional implication from finite linear inequalities, but there is no accepted concrete solution.

The exact bad-input languages (a palindrome is produced on the next ordinary step) are:
* F: all q_i<=9, and c<=4 if odd.
* G: q_0=11, all q_i in {0,11}, and c=0 if odd.
See the adjacent checkpoint adversarial-head-center-suffix-game for the arithmetic derivation.

## Exact signed prefix identity

The physical port state after consuming i pairs (i>=1) is (l_i,h_i) in F and (l_i,h_i,b_(i-1)) in G. With the notation in the adjacent checkpoint, let r'_i be the mass of the first i output folded columns modulo 9. Telescoping the actual low and high incoming/outgoing carry equations gives

    sum_(j<i)(a_j+b_j) = 2 sum_(j<i)q_j
        + sum_(j<i)(l_j+h_(j+1)-10*l_(j+1)-10*h_j).

Since 10=1 mod 9, l_0=0, h_0=g, and G replaces the last high output in the prefix by the leading carry 1, this gives

    F: r'_i = 2 r_i - l_i + h_i (mod 9).
    G: r'_i = 2 r_i - l_i + h_i - b_(i-1) (mod 9).

Thus the two residue tracks are correlated, not independently guessed. A single residue and the actual physical transducer state determine the output residue. At the true center, the even-G newborn odd digit and odd-G newborn pair are handled exactly. The generator asserts the identity for every start, interior edge, and applicable residue-zero terminal.

## Finite linear conditions

For each mode and parity the graph has a path potential D(s,r) on exact local carry states plus input prefix residue. For each start, interior and terminal edge, let delta be the appropriate output weight minus lambda times the input weight. Require

    D(start state) <= delta_start
    D(target) <= D(source) + delta_interior
    D(terminal source) + delta_terminal >= 0.

Summation on a complete physical path proves P(output)>=lambda P(input). Terminal edges are restricted to the true center and total residue zero. For each exact bad language, an independent path upper bound B(r) with start, edge and terminal inequalities proves P<=0 on all residue-zero bad paths. There are no approximate transitions or bounded-width cutoffs in these implications. Some unreachable internal graph states are permitted; this only makes feasibility more restrictive.

## Computation

Run the two checked-in scripts together in this directory with Python, NumPy and SciPy:

    OPENBLAS_NUM_THREADS=1 python residue_carry_potential.py 1 1 19170 189 198

Base F graph: 4 states, 17 starts, 76 edges, 22 terminal choices.
Base G graph: 40 states, 19 starts, 760 edges, 220 terminal choices.
The residue/parity LP: 1,404 variables and 15,606 inequalities. All asserted modular identities passed construction.

The bounded-weight numerical optima for lambda_F=lambda_G=1:
    seed 19170: 1.1905809671475254e-11
    seed 189:   2.8791801597090453e-12
    seed 198:   2.979350099963085e-11

For seed 19170, further (lambda_F,lambda_G) trials:
    (0.5,0.5): -4.728439861878542e-12
    (0.5,2):   -1.8181120626054698e-12
    (2,0.5):   -4.386269125689068e-12
    (2,2):      2.6805868081166114e-15

All are numerical zero at solver tolerance; no positive potential was extracted. These are NOT exact infeasibility results. The solver uses floating-point HiGHS IPM. Rational extraction alone would not be enough: every inequality and a strictly positive seed value must be checked exactly, then formalized under the unchanged Lean definitions.

Other exploratory variants in the local session:
* Unconditioned single-column additive weights (92 variables): no positive objective in the first 15 completed multiplier pairs, and no positive objective in the subsequently completed (2,0.25) pair.
* Adjacent-pair additive weights, independent of parity (1,100 variables, 13,228 inequalities): no positive objective for the tested 11 seeds with (1,1).
* Parity-dependent adjacent-pair weights with exact bad-language duals (2,224 variables, 22,636 inequalities): (1,1) returned numerical zero for 19170 and 196 using IPM. Initial simplex attempts timed out; those are not negative results.
* Head/width-parity-dependent single-column weights (2,736 variables, 36,330 inequalities): numerical zero for 19170, 196, 879 at (1,1).

No Lean installation was available in the local execution environment, and no formal proof or actual positive decimal Lychrel seed is claimed.

## Follow-up

The exact ordered residue correlation avoids a full 81-way independent product. A useful next synthesis refinement would be to combine head phase with residue-dependent weights, or use several conditional polyhedral regions rather than a single globally positive scalar. Neither has been decided here.
