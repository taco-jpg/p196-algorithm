# Further analytic obstruction: minimum period of exact recurring exterior cycles

Companion to rational-ray-precision-debt-20261231-g62.md. Same notation and interior-tail assumptions. No existence claim.

Suppose an exact exterior orbit (X_t,Y_t) repeats after T clocks, with true finite-width realization and total digit growth G=sum g_i over the cycle. G>0: if G=0, both integer width and exterior would return to identical N, contradicting strict positive reverse-add increase. Let d>1 be the reduced nondecimal denominator of the initial X (equivalently Y by integrality, since powers of 10 are units modulo d). At a return of the exterior, both L and L+G have to realize it, so subtraction of compatibility congruences gives

    10^G = 1 mod d.

As d divides D=10^n+1, 10^n=-1 mod d. Here d is odd and >1, so -1 has order 2. Consequently ord_d(10) is even and divides G. In particular G is even.

## G=2 is impossible

If G=2 then d divides gcd(99,10^n+1). Since 10^n+1=2 mod 9, d must equal 11. (This is the only nontrivial divisor of 99 coprime to 9.) Both initial rays can then be represented with denominator 11 and finite decimal caps. The reflection maps preserve that class by the n=1 pure-block identity; additions and division by 10 do also.

Use D=11 and define a=11X mod 11 and b=11Y mod 11, interpreting powers of 10 in denominators via modular inverses. The reflected numerator satisfies 11J(X)=a mod 11: if X=(U+q/11)/10^h then 11J(X)=-10^h rho(q)=10^h q mod 11, and 11X=10^(-h)q=10^h q mod 11. Similarly 11J^-1(Y)=b mod 11. The exact compatibility relation at width L gives b=-(-1)^L a mod 11. At an even width, therefore, the low numerator next clock is b'=b+a=0 mod 11, and the high numerator also vanishes because a'=10^(-g)(a+b). Both rays lose their nontrivial denominator; the interior-tail hypothesis fails. Every recurring cycle with positive width growth visits an even width, since increments are 0 or 1. Hence G=2 is impossible. This argument does not exclude general non-ray or terminating-tail constructions.

## T must be at least 6

Write x_t=floor(10X_t), z_t=floor(10J^-1(Y_t)), the first real digits. Since Y'=Y+J(X), we have z_{t+1}=z_t+x_t mod 10, with representative 0,...,9. Periodicity of Y requires sum x_t=0 mod 10. Any growth clock gives X_{t+1}=(X_t+Z_t)/10 in [0.1,0.2), so x_{t+1}=1. Four consecutive growth clocks cannot occur: following the first, X<0.2; the next growth therefore needs Z>0.8, i.e. z>=8. As x=1, each subsequent low leading digit increases by 1 mod 10. After at most two additional growth clocks it wraps to 0, making the fourth growth impossible. This argument uses only exact leading digits, not a numerical head scan.

We already proved G even and G>=4. If T<=4, the only possibility is T=G=4, with every x_t=1, contradicting sum x_t=0 mod 10. If T=5, G=4; the cyclic growth pattern has four consecutive growths, also impossible. Thus T>=6.

These are necessary conditions on an exact repeating exterior, not a proof that larger periods work or fail. They complement the quantitative cancellation-debt criterion and avoid denominator/cap-grid enlargement.
