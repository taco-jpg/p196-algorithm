# Finite coalescent rank obstruction and arithmetic terminal saturation

2027-01-01; researcher #1075. Scope: mathematical paper arguments, NOT Lean-checked, NOT an existence proof. No native cap scan. Original decimal R(n)=n+rev10(n), positive canonical integers, and H(n)=first palindrome time including time 0 (as in FoldedAliasHitTime.FirstHit).

## 1. Variable-time exact alias obstruction

For positive n, rev10(n)>0 (its units digit is the nonzero leading digit of n), so R(n)>n and the orbit is injective in its clock.

Define eventual coalescence s~t iff R^a(s)=R^b(t) for some natural a,b. It is an equivalence relation: for transitivity, advance both witnessed meetings to the later of the two meeting clocks along the intermediate orbit. Any finite component C has a common future U: choose one root, choose a meeting on its orbit with each other root, and advance all meetings to the maximum clock. There are unique k_s with R^k_s(s)=U.

For ANY exact contact, including one whose time is chosen from the hypothetical first-hit or a variable stock contact,
    R^a(s)=R^b(t)
implies
    R^(a+k_t)(s)=R^b(U)=R^(b+k_s)(s),
hence a-b=k_s-k_t as signed integers. No assumptions on palindrome avoidance, width, charges, or carries were used. The theorem applies after an extra step when a folded alias only gives equality of next actual integers.

For safe-prefix common-future transfers (the existing FoldedAliasHitTime.common_future_hit lemma), the first-hit increment is exactly a-b. Therefore every positive-delay edge raises k_s. All signed edge lags telescope around every cycle to zero. In particular a finite C has a maximal clock coordinate and no positive-delay transfer to another seed of C from that maximum. More generally, if structural rank rho is required not to increase, and equal-rank transfers require a positive lag, choose the smallest rho and then the largest k in its coalescence component at that rho. No such transfer is possible there. This is an unconditional obstruction to establishing the requisite finite-class closure using common-future equations alone, not a proof that a conditional first-hit-dependent construction is impossible. A conditional argument must separately rule out the hypothetical first hit of the extremal member, or move between noncoalescent components with a genuinely new palindrome implication.

Concrete source review: commit 352877a0db3beb725a284a5b23306210fa8da839 documents one narrower GFFFG ancestry but explicitly no recursive closure. cd4045777f0d6f03dce719750cba86cab83d14e0 gives exact R^19(source)=R^9(target) and H(source)=H(target)+10 for triple/quad boundary, width -3. Those edges increase the potential by 10. aa820d6e5542f1ca219d0c151e07c80f4ccf2d1d explicitly gives finite neutral16 release, not recurrence. None supplies the necessary outgoing edge at the extremal seed.

## 2. Independent arithmetic approach: exact terminal palettes

For a canonical m-digit input, write d_i low-first, q_i=d_i+d_(m-1-i), c_0=0 and c_(i+1)=floor((q_i+c_i)/10). Let Q(X)=sum q_i X^i, C(X)=sum_(i=0)^(m-1) c_(i+1) X^i, and P(X)=Q(X)+(X-10)C(X), the output digit polynomial. Q is symmetric of formal length m, P(10)=R(n), and all output digits are 0..9. This includes the true center (when m odd, q_(m-1)/2 is twice its actual digit).

Flat palindrome: c_m=0. For m>=2 reverse C in formal length m-1 to obtain C*. Reversing P in length m gives P=Q+(1-10X)C*. Evaluate at X=10: C*(10)=0, so all carries vanish. Conversely, all q_i<=9 produce a palindrome with no carries. For m=1 the flat statement is immediate.

Growth palindrome: c_m=1. Let C* be reversal in formal length m. If P is palindrome in length m+1,
    P(X)=X Q(X)+(1-10X)C*(X).
At X=10 this implies Q(10)=11 C*(10). Multiplication by 11 on a binary-digit word needs no carries, so uniqueness of decimal digits gives P(X)=(1+X)C*(X). Reversing in length m+1 yields P(X)=(1+X)C(X); cancel to get C=C*. Consequently Q=11 C. Thus every growth palindrome has q_i in {0,11}, q_0=11. Conversely, if the symmetric q has this palette and q_0=11, then c_(i+1)=q_i/11, and the output digit polynomial is (1+X)C with C symmetric and both boundary digits 1. It is a genuine growth palindrome. This argument is a direct derivation of the terminal characterization, not a novelty claim about the known palindrome criterion.

## 3. Concrete all-width modular saturation (failed direct congruence separation)

Let M>1 be any fixed integer coprime to 10, p=ord_M(10). For EVERY sufficiently large fixed actual width m, every residue class r mod M contains an actual nonpalindromic seed with H=1 in a flat step. More strongly, a growth-step H=1 seed exists in every r for even m; for odd m it exists exactly for r divisible by gcd(M,11), once m is sufficiently large.

Flat construction: put digit 1 at position m-1 and digit 0 at position 0. Choose k in [0,M-1] congruent to r-10^(m-1) modulo M, and put 1 at positions p,2p,...,kp, others 0. For m>=2(M-1)p+2 the positions are strictly below the true center/mirror boundary, so no collision and no leading/trailing change. Every interior digit contribution is 1 mod M, giving n=r mod M. All pair sums are <=2. Leading 1 and trailing 0 prove nonpalindrome at time 0; the next actual number is a flat palindrome.

Growth construction: m>=4(M-1)p+2. Let u=10^(m-1) mod M. Set leading digit 2, trailing digit 9, contributing h=9+2u modulo M. Reserve the 2(M-1) distinct low-side positions ip, 1<=i<=2(M-1), and their true reflected positions m-1-ip (all distinct, no true center touched). Each pair may be (0,0), (2,9), or (3,8), in (low,high) order. The latter two contribute A=2+9u and B=3+8u modulo M; both have raw sum 11. The subgroup generated by A,B is precisely the multiples of
    g=gcd(M,A,B)=gcd(M,1-u,11).
Indeed B-A=1-u and A-11=9(u-1). If g divides r-h, Bezout gives signed coefficients x,y with xA+yB=r-h mod M; reducing each coefficient mod M makes 0<=x,y<=M-1. Put x pairs of type A and y of type B in the reserved positions, the rest zero. Then n=r mod M, all raw pair sums are 0 or 11, and the leading/trailing pair sums to 11. The source is not a palindrome (leading 2, trailing 9); section 2 proves the actual next integer is a palindrome of width m+1. For odd m, u=1 mod 11 if 11 divides M; for even m, u=-1 mod 11 if 11 divides M. Thus g=1 for even m, and g=gcd(M,11) for odd m. Also g divides h, giving the claimed residues. Necessity for odd m when 11 divides M: R(n)=11 C(10) from section 2, and rev10(n)=n mod 11 for odd m, so n=0 mod 11. M=1 is trivial by the same outer pairs alone.

For charge-neutral classes take M a multiple of 9, or replace M by lcm(M,9). Every residue compatible with charge neutrality is saturated by the flat construction and by the even-width growth construction. This also rules out using width modulo a fixed calendar, together with a fixed modulus coprime to 10, to exclude all first-hit predecessors of an entire such arithmetic class. The proof does NOT exclude a more selective invariant using real carry history or additional nonmodular structure, and it does NOT show that every seed hits.

## Status

The requested finite structural rank closure has NOT been obtained. Exact coalescence lags have a global potential, so the present alias-only route cannot supply unconditional closure. The independent fixed-congruence terminal-exclusion route is also blocked by explicit canonical first-hit-1 witnesses at every sufficiently large width. The missing positive result is a genuinely noncoalescent first-hit implication or an all-time invariant with more than a fixed residue and width calendar. No Lean executable is available in this runtime; these are paper proofs only, with no compilation or kernel evidence claimed. No new branch or PR.
