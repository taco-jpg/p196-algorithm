# Exact one-column pal quotient overlap rank jump

Let H=10^a, a>=3. Let U be any literal decimal palindrome of width a+1, with leading and units digit d>0. Write U=dH+V, 0<=V<H. The palindrome property fixes the exact padded identity 10 R_a(V)=U−d, where R_a reverses a digits. Set N=(H−1)U.

If V>d, define k=v10(V−d) (positive, at most a−1). Then the literal digit blocks of N are
d | E−d | H−1−E, where E=V−1 and the lower two blocks are padded a digits. In particular E−d>=0, so the displayed leading digit d survives; width=2a+1. Its reversal is
( H−1−R_a(E) )·10H + 10 R_a(E−d)+d.
The equality U pal, and last digit V=d, give
R_a(E)=R_a(V)−H/10,
E−10 R_a(E)=(1−d)H+d−1.
Since V−d is positive divisible by10^k, subtracting one from its padded digits gives
R_a(E−d)= R_a(V−d)+H−11·10^(a−1−k),
and R_a(V−d)=R_a(V)−dH/10. Consequently
10(R_a(E−d)−R_a(E))=(11−d)H−11H/10^k.
Expanding N+rev(N) with the normalized blocks now yields
f(N)=11H²−11H/10^k=11·10^(a−k)(10^(a+k)−1).
This is exactly f(K(a+k,a−k+1)), with K(x,y)=(10^x−1)(10^y−1); K first-step identity established in independent-minus-factor-relays.

Safety: if N were palindrome then f(N)=2N retains H−1. But its residue mod H−1 is 11(1−H/10^k). Since H>=1000, for k1 the magnitude 11(H/10−1) is strictly between H−1 and 2(H−1), and for k>=2 it is positive and strictly below H−1. Thus not divisible. The final value ends zero and begins nonzero, also nonpal. Hence this is a genuine one-clock safe rank jump by k, not only factor divisibility. It loses old factor H−1 and gains new factor 10^(a+k)−1.

If V=d, then U=d(H+1), N=d(H²−1). For d>=2 its outer digits d−1 and 10−d differ; direct padded complement reversal yields f(N)=11(H²−1)=f(K(2a,1)). Treat as k=a. For d=1 the source is a palindrome and is not a safe edge; exclude it.

## Mixed product and the adjacent multiplier91
For c literal pal of h>=2 digits, b>=h, b+h=a+1, U=c(10^b+1) is a palindrome by disjoint copies, fitting the above branch, with k=v10(c−leading(c)). This supplies arbitrary allowed k without reconstructing any missing digits.
For adjacent K_w=K(w,w−1) and a two-digit c of digit sum10, U=c(10^(w−1)−1) is pal width w+1: high c−1, complement of c−1 padded low block, whose two tail digits reverse high. For c19,28,...,82 second-last nonzero gives k1 and f(cK_w)=f(K(w+1,w)); for c91 U=90·9^(w−3)·09 (w>=3, empty run permitted) gives k2 and f(91K_w)=f(K(w+2,w−1)). By independent-gap separated 55 relay (w>=7 so smaller rank w−3>=4), the latter is also the exact numerical f(55K(w+2,w−3)). Thus this particular adjacent multiplier has a genuine equal-output role shift of the source's two factor exponents. This does not connect it to c55K_w or K_w itself.
For c91, U/9=91 R_(w−1)=10·1^(w−3)·01 binary palindrome of same width. It has the same k2, so f((91/9)K_w)=f(91K_w). This is consistent with the broader binary-pal quotient ×9 class; no inference of general multiplication9 covariance.

Only finite component relations proved; no indefinite rank recurrence.