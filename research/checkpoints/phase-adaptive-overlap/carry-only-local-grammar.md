# Carry-only local grammar: automatic sliding-window consistency

Paper proof, not Lean-kernel-checked. No satisfying infinite grammar, concrete
Lychrel seed, or existence conclusion is claimed. Companion to
carry-defect-memory.md (commit f10c9816c0f08fe38785a78372e8cbf22ed018ff).

The intended distinct nonperiodic pivot is to eliminate all digit-state
variables, not just to replace them with another stationary collar. The
following reduction also removes explicit symmetrization-consistency clauses.

## Statement

Take positive integer widths w_t for t>=-21, a growth schedule
g_t=w_(t+1)-w_t in {0,1} with no four consecutive G, and arbitrary binary
carry fields c_(t,i), 0<=i<=w_t, with c_(t,0)=0 and c_(t,w_t)=g_t.
At this point no decimal digit row is specified.

In Z[z] write J_w P=z^(w-1)P(1/z) for a row polynomial of width w,
E_t=sum_(i=0)^(w_t-1)(c_(t,i)-10c_(t,i+1))z^i + g_t z^w_t,
K_t=E_t+J_(w_t+g_t)E_t, and T_t=1+z^g_t.
For t>=-1, define
R_t = sum_(s=t-20)^(t-1) (product_(j=s+1)^(t-1) T_j) K_s mod 32,
and take Q_t as the polynomial with coefficientwise least representatives
in [0,31], padded to width w_t. No digit variables enter this computation.

Impose ONLY the following actual-digit consistency conditions for t>=-1:
(a) every Q_t coefficient lies in [0,18];
(b) every coefficient of D_(t+1)=Q_t+E_t lies in [0,9], and its coefficient
at index w_(t+1)-1 is positive.
The initial row is D_0 reconstructed from t=-1.

Then for every t>=0, Q_t=D_t+J_(w_t)D_t, the prescribed binary carries
are exactly the actual ordinary decimal carries for D_t, and
value(D_(t+1)) = value(D_t) + reverse_decimal(value(D_t)).
The width is actual and the true center is retained.

If in addition the following nonpalindromicity tests hold for every t>=-1,
D_0 is a positive decimal Lychrel seed:
* F: at least one carry c_(t,i)=1.
* G: (1-z)Q_t + E_t - J_(w_t+1)E_t is a nonzero polynomial.

Conversely, any positive decimal Lychrel seed supplies such a carry-field
history by taking 21 actual steps as warmup and reindexing. Its reconstructed
root is the corresponding later iterate. The equivalence here is at the
existence level; the original seed need not be the reconstructed root.

## Proof of automatic consistency

Each term K_s is reciprocal with the declared width w_(s+1). Each T_j is
reciprocal of degree g_j. Hence each summand in R_t is reciprocal with
declared width w_t (zeros are retained). The coefficient residue operation
preserves this equality, so J_(w_t)Q_t=Q_t.

A direct comparison of the two consecutive 20-clock sums gives
R_(t+1) = T_t R_t + K_t (mod 32):
the only term removed from the old window is
(product_(j=t-19)^t T_j) K_(t-20).
The product spans 20 consecutive clocks, including at least five F, so
is identically zero modulo 32. No physicality assumption on the carries
was needed for this congruence.

Consequently D_(t+1)+J_(w_(t+1))D_(t+1)
= T_t Q_t+K_t = Q_(t+1) mod 32.
By (b), the left coefficients are in [0,18]. By (a), the right
coefficients are in [0,18]. Since this interval injects into Z/32Z,
the equality is over Z, not merely modulo 32. This proves Q consistency
for all t>=0, including the reconstructed initial row.

For each old column the output digit is q_i+c_i-10c_(i+1). Because this
is in [0,9], c_(i+1) is exactly floor((q_i+c_i)/10), by uniqueness of
Euclidean division. The prescribed c_0=0 fixes the actual carry sequence
uniquely. The appended digit, when g=1, is exactly 1, and positivity in
(b) rules out a spurious leading zero. Thus the original integer step
holds including at the true center and new top.

For F, symmetry of D_(t+1) is equivalent to all carries being zero:
c_i-c_j=10(c_(i+1)-c_(j+1)) for j=w_t-1-i forces both differences zero,
then c_0=c_1=0 and c_i=c_(i+2). For G, the displayed polynomial is exactly
D_(t+1)-J_(w_t+1)D_(t+1). These equivalences use only Q reciprocity, hence
also apply at t=-1 without assuming D_-1 is a real predecessor.

For the converse, ordinary exact carry arithmetic yields the recurrence;
20-clock expansion kills the initial contribution modulo 32, and actual
coefficients in [0,18] uniquely determine Q. No four consecutive G follows
from leading digit 1 after G and the low-digit transitions 8->9->0.

## Explicit bounded locality

For any target coefficient i in R_t, the contribution of a past K_s is
2^f sum_(j=0)^k binom(k,j) [z^(i-j)]K_s, where f,k count clocks from
s+1 to t-1. Every 20-clock window has k<=15. Thus only the columns
i-j and their true reflected columns w_(s+1)-1-(i-j), 0<=j<=15,
and their adjacent carry cuts, are inspected, with out-of-range
coefficients zero. Top injection is explicit. No width-dependent
arithmetic state is required; true reflection is mandatory. This yields
finite temporal depth and bounded spatial neighborhoods for all physical
transition checks, even when the width and clock schedule evolve.
Nonpalindromicity remains a global existence of an asymmetric digit pair
(or equivalently the stated carry test), so a concrete certificate must
enforce a witness at every clock, not merely enforce local digit validity.

Independent exact finite checks: 3,200 sliding-window congruences on
arbitrary binary carry fields with permitted growth schedules, and 3,200
actual row reconstructions on genuine decimal orbits. These do not
establish a satisfying infinite grammar.

Remaining obligation: produce a nonempty forward-inductive language of
carry-history rows with a finite positive reconstructed root and a
persistent F/G nonpal witness. This avoids redundant digit-symmetrization
variables and fixed cap enumeration, but the obligation is open.
