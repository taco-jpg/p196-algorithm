# Literal four-block rank retention and sharp column-mass classification

## Uniform column mass for two consecutive odd-rank factorizations
Put Q=10^p. Pad n to k blocks of p digits each, k≤9. Let V_i be the sum of all k digits at column i (units column0). If n divisible Q−1, S=Σ V_i10^i=ℓ(Q−1). Since each 0≤V_i≤9k, there are cyclic carries 0≤c_i≤k, c_p=c_0, V_i+c_i=10 c_{i+1}: take c0=ℓ and normalize to all zero digits, with final carryℓ; max carry≤k also follows from 10 max c≤9k+max c. For block reversal, T=Σ V_i10^(p−1−i). Modulo Q−1, T≡99 C, where C=Σ c_i10^(p−1−i) (cyclic shift c_{i+1} multiplies reversed coefficient polynomial by10). Padded full reversal differs from actual reversal by a power10 factor, invertible moduloQ−1. Hence n and f(n) both divisible Q−1 iff 99C≡0 modQ−1.

For odd p, gcd(99,Q−1)=9 so C is multiple R_p=(Q−1)/9. Its digits all≤k≤9, thus C=t R_p with 0≤t≤k has all digits constant t. Every column V_i=9t uniform. For even p, C multiple (Q−1)/99 (repunit in base100), bounded t≤99, so its decimal digits repeat the two-digit padded t (or all9 at t=99). Hence V_i alternate two values. This is an exact necessary and sufficient column condition for simultaneous literal rank retention (appropriate nonnegative alternating cyclic carries), not a renewal theorem.

In particular if p odd and V_i=9ℓ with ℓ odd, total digit mass 9ℓp is odd, ruling out any palindrome that is an original reverse-add output by the known even digit-sum theorem. More narrowly, any palindrome of even width divisible Q−1 and with n,rev n both rank-divisible automatically has even ℓ: reflected column index j=(L−1−i) modp has one fixed point because p odd, and digits contributing there occur in mirrored pairs, giving even V_i.

## New exact four-block family
Take integers k≥2, j=k+2t with t≥1, p=j+k+1 odd, Q=10^p,T=10^j,S=10^k. Put
N0=(9Q/10)Q³+(Q/10−1−9T)Q²+9T Q.
This is literal width4p, all four p-column digits have sum9 (one nine, other zeros). It is divisible Q−1 with block aggregate Q−1. Let R=original reversal.
The following exact states hold:
N1=N0+R(N0)=(9Q/10)Q³+(Q/10−9(T−S))Q²+(9(T−S)−10)Q+9.
N2=N1+R(N1)=Q⁴+(8Q/10)Q³+(Q/5−18T+7S)Q²+(18T−7S−20)Q+18.
N3=N2+R(N2)=9Q⁴+(9Q/10+1)Q³+(Q/10−88T−22S)Q²+(88T+22S−110)Q+99.
All displayed blocks are correctly normalized (0≤block<Q); N0,N1 width4p, N2,N3 width4p+1, so genuine FGF. All four literal sums are divisible Q−1, and displayed normalized block aggregate equals Q−1 in every case. The first F output is nonpal by odd column mass or by next factor-retention input; N0 leading9, unit0, N2 leading1/unit8. N3 is nonpal by the next rank-loss computation below. N4=N3+R(N3) width4p+2 with actual G and leading1/unit8, also safe. No all-time closure.

Derivation: R_p(9T)=9S; reversing B0 gives Q−10−9S. Adding N0 and its reversed blocks, the middle lower cap Q−10+9(T−S) carries1, giving N1. Write δ=9(T−S)=10^k·9(10^(j−k)−1). Central block digits 8·9^(j−k−1)·1 reverse to 1·9^(j−k−1)·8, so R_p(δ)=2(T−S). Borrowing 1 or10 from trailing zeros gives R_p(δ−1)=R_p(δ)+Q−11T and R_p(δ−10)=R_p(δ)+Q/10−11T. Thus R_p(Q/10−δ)=9T+2S−10, R_p(δ−10)=Q/10−9T−2S. Add N1 and reverse, high cap carries into leading1, yielding N2.

For δ2=18T−7S=10^k·(18·10^(j−k)−7), central digits 17·9^(j−k−1)·3 reverse to 3·9^(j−k−1)·71, so R_p(δ2)=4T−29S/10. Borrowing 20 gives R_p(δ2−20)=9Q/100−7T−29S/10. Also R_p(Q/5−δ2)=7T+29S/10−9 by digitwise complement against Q/5−1. N2 has leading scalar1 and four p-blocks, so reverse multiplies reversed blocks by10 and puts reversed leading scalar at units. Adding yields N3 after one carry in the Q² block; this carry is forced because k≥2,j≥k+2 gives 88T+22S<Q/10.

For δ3=88T+22S, supports disjoint since j−k≥2, hence R_p(δ3)=88S/10+22T/10. R_p(Q/10−δ3)=11T−R_p(δ3)−10; R_p(δ3−110)=R_p(δ3)+99Q/1000−11T (k=2 verified by the one extra hundreds subtraction, same formula; k>2 by borrowing through trailing zeros). Reverse leading scalar9 plus blocks of N3 gives, upon adding N3, sum of unnormalized Q-block coefficients 289Q/100+8. Thus literal N4 modQ−1 =89Q/100+10 (strictly between0 andQ−1). Since N3 divisible and N4 not, N3 cannot have been palindrome. Leading carry produces true G into width4p+2 (verified independently in checker and apparent from highest coefficient 18Q⁴ plus lower positive blocks).

Exact finite checker validates all algebraic N1..N3 and reversal identities, literal N4 residue, widths and nonpal safety across 35 independent parameter cases (k up to100, gap up to60), 175 actual numeric rows and24,125 folded columns. The identities themselves are all-param by the displayed digit arithmetic. The finite rank-retention architecture is *not* a return; rank loss at N4 exact.
