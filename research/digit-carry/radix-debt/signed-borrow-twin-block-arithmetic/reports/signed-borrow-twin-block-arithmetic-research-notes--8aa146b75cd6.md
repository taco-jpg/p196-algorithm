# Signed borrow transfer and asymmetric twin-block arithmetic

Independent root exact replay of `signed_borrow_twin.py` blob 6afce8fed84bb05bcb9ee619718270da2d03efc8: Python3 exit0 PASS signed reversal, separated coefficient identities, conditional scale reset identity, asymmetric first GGG phases, palindromic contact example. No recurrence or search claim.

## Signed 11-block reversal
Take B=100 and E=11 Σ c_j B^j, -9≤c_j≤9, E>0. Let entering borrow b_j∈{0,1}, b_0=b_n=0, normalized block d_j=11c_j−b_j+100b_(j+1). Each two-digit reversed block equals d_j+9(b_(j+1)−b_j). Consequently padded decimal reversal is 11 times the signed coefficient reversal with c_j→c_j+10(b_(j+1)−b_j): negative borrow start is shifted +10, positive borrow closure −10, others unchanged. Coefficients stay in [-9,9]. This includes arbitrary disjoint mixed signs, not only nonnegative digit deficits.

For symmetric pair D=B^b−B^a with a+b=n−1 and a≥1, R_(2n)(11D)=99D. For N=B^n−1−11D, actual two G steps give 11(B^n−1−19D), using interior endpoint slack. The resulting signed quotient is not in general a palindrome. Alternating ±5 pal-position tapes can also cancel interior coefficients exactly, but the simplest example coalesces into a pal-quotient defect and gives no regenerative return.

## Separated two-coordinate map
N=C(10^L−1)−E(10^J−10^I), with s=L−I−J and separated coefficient digit windows. Let d=max(digits(C−1),digits(E−1)), d_C=digits(C−1) (0 for C=1), z=d−d_C, and hat x=10^d−rev_d(x−1). Exact padded reversal is hat C(10^L−1)−hat E 10^s(10^J−10^I); true reversal divides10^z. Thus when s≥z, C′=C+hat C/10^z, E′=E+hat E·10^(s−z). No claim once coefficient windows contact.

Example s2: (C,E)=(1,11)→(2,110)→(11,209)→(110,2189)→(209,14069). This is an exact finite symbolic phase sequence for sufficiently separated windows.

Conditional balanced reset: g=L−J+I even, C=C0(10^g+1), E=10^(g/2)(C0·10^(s/2)+E0) gives exact reexpression as C0(10^(L+g)−1)−E0·10^(g/2)(10^J−10^I). It would be nondepleting if reached, but no coefficient orbit achieving it proved. From C0=1 the separated outer map has 11|C after C reaches11 because C′≡0 mod11 for odd d_C and ≡2C for even d_C. Thus this particular constant-s balanced reset (even g) impossible. This does not exclude unequal shifts or other outer types.

Separated rank1 N=10^λ(a·10^L+b), positive a, nonzero signed fixed-size b: actual low constant 10^λ b has invariant sign and strictly growing absolute value after every reverse-add, independent of trailing-zero normalization. This excludes only fixed-constant projective cycles before coefficient contact.

## True asymmetric first phases
For a>c≥2, b≥a−c+1, let N be decimal digits 9^a 0^b 9^c. Direct carry arithmetic yields M=N+R(N), then N2=11R(N), R(N2)=99N, N3=99N+11R(N). All three clocks G and all four rows nonpalindromic. Since 11(10^k−1)=10·9^(k−2)·89 in digit strings, its reversal is99(10^k−1); the two blocks remain separate for b≥2. Later exact separated coefficient windows require additional slack and do not give a recurrent family.

The simple asymmetric reset identity A′=A0 10^k+a, with P=a10^(L−J)+P0 10^(J′−J), Q=(B−B0)/10^I+Q0 10^(I′−I), reexpresses A′10^L−B−P10^J+Q10^I at larger L. The smallest solved instance is palindromic 9 0^b 9→99 0^(b−1) 99 in two clocks, with zero gap shrinking. It is negative for the actual safety goal, not a Lychrel seed. No coefficient horizon search performed.
