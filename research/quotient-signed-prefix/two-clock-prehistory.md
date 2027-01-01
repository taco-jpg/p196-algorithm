# Two-clock prehistory of the borrow-surplus obstruction

The family N_r in borrow-surplus-obstruction.md actually has two positive, exact reverse-and-add predecessors in succession, both divisible by 99. For positive even r, prescribe the half-column raw sums

    Q = [1,11,11,0,11] ++ 9^r ++ [6] ++ 9^(2r)

with true central raw sum 10 and reflected other half. Construct x_r with low digits max(0,q-9), high digits min(q,9), and central digit 5. Its leading digit is 1, true width 6r+13, and digit sum is 1+11+11+0+11+6+5+27r=45+27r. Its alternating digit sum is 1-11+11-0+11-6+5=11 for even r (the last central index is even; all 9-runs have even length). Thus x_r is divisible by 99.

For exact carry verification, fold from outside toward the center. At each folded column, let l be the actual low incoming carry, h the actual high outgoing carry, l' the low outgoing carry, h' the high incoming carry. For raw sum q, the next output pair sum p is

    l'=floor((q+l)/10),
    h=floor((q+h')/10),
    p=2q+l+h'-10(l'+h).

Here the five cap transitions (q, (l,h), (l',h'), p) are:

    (1,  (0,0), (0,1), 3)
    (11, (0,1), (1,1), 3)
    (11, (1,1), (1,0), 3)
    (0,  (1,0), (0,1), 2)
    (11, (0,1), (1,0), 2)

The first 9-run keeps (1,0) and outputs pair sum 9 throughout; q=6 takes (1,0) to (0,1) and outputs 14; the second 9-run keeps (0,1) and outputs pair sum 9. At the true center q=10 with incoming carry 0 and outgoing carry 1, the digit is 0. Both exterior carry bits are zero, hence there is no growth. The resulting F(x_r) has exactly the raw symmetric column-sum word of n_r in the preceding note. It need not equal the particular n_r digit assignment, but their original reverse-and-add results agree, since their raw column sums and true widths agree.

Consequently

    x_r -> F(x_r) -> N_r -> palindrome

is an actual three-clock trajectory at unchanged width. Every state remains divisible by 99. The state N_r has actual positive and negative quotient borrow prefix excursions +r and -r exactly as proved in the preceding note. Thus restricting to states with two exact residue-zero predecessor clocks still cannot make an excursion threshold sufficient for forward safety.

No claim of arbitrary predecessor depth or Lychrel existence. The signed identity and this parametric counterexample were proved by ordinary arithmetic; no new Lean theorem was compiled.
