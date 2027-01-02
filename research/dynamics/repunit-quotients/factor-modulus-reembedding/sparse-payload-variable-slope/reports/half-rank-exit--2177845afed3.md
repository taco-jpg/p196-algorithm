# Exact half-width cap dynamics and two-clock strict-exit rank obstruction
2027-01-01. Continuation of flat-rank-doubling.md. Paper proof, exact independently executed Python regression; NOT Lean-accepted. No finite Lychrel witness or all-time closed family. Original Lychrel196.step / reverse10 definitions unchanged.

## 1. Exact arbitrary-duration cap dynamics below the two-block density threshold

Let f>=2, Q=10^f, and n>0 be divisible by Q-1 with decimal width at most 2f. Then n=(Q-1)(a+1), 0<=a<Q. The a=0 case is a palindrome, so take a>0, h=digits(a)<=f, and r=reverse_h(a) with h-digit positional reversal (leading zeroes may disappear numerically). The ordinary digits of n are the h-digit cap a above a full f-digit complement of the zero-padded a. Consequently n has width f+h, digitSum(n)=9f, and its ACTUAL reversal is (Q-1)(10^h-r). To see this, reverse the two padded f-blocks first, obtaining (Q-1)(10^f-reverse_f(a)), then remove the f-h artificial low zeroes introduced by the padded top block. This is exactly (Q-1)(10^h-r), including a with terminal zeroes.

Thus the exact physical dynamics inside this density class are conjugate to the f-independent cap map
    A(a)=a+10^h-reverse_h(a).
In particular step(n)=(Q-1)(A(a)+1). A(a)>a, A(a)<2*10^h, and A(a)=1 mod9. A palindrome in the cap class requires a+reverse_h(a)=10^h-1, hence a=0 mod9. Every interior arrival is therefore safe, and a seed with a=1 mod9 is itself safe. If A(a)<Q, the new integer is again width <=2f and has digit mass 9f. It cannot acquire any rank e>f, since width<=2e and divisibility by 10^e-1 would force mass 9e by the same two-block formula. If A(a)=Q, the next integer is exactly Q^2-1 (palindrome). If A(a)>Q, the cap must have h=f; put b=a-reverse_f(a)>0. Then the genuine first strict exit is
    E_f(b)=(Q-1)(Q+b+1)=Q^2+bQ-b-1.
Its exact decimal representation is leading 1, f-digit (b-1), f-digit complement of b. In particular its width is 2f+1. The signed difference b is a multiple of 9. If t=v10(b), the first t mirrored cap digit pairs match, so b<10^(f-t) and f>=2t+2: the first nonzero antisymmetric coefficient is at t and its reflected coefficient is at f-1-t. This follows from ordinary reduction mod10 recursively, not a formal signed cancellation assumption.

Every strict exit is nonpalindromic. If t>0, its last digit is 9 and its first is 1. If t=0, a palindrome requires b_0=8 and b_i+b_(f-i)=9 for 1<=i<f, from the stated exact blocks (subtracting 1 changes only b_0). For even f this is impossible at i=f/2. For odd f it gives digitSum(b)=8 mod9, contradicting b=0 mod9. Also digitSum(E_f(b))=9(f+t), since subtracting one from b replaces its t trailing zeroes by nines. A rank e>f would force e=f+t by the two-block mass formula (width 2f+1<=2e); thus t>0. Its two-block digit pairing at the very highest digit requires the digit at position (2f+1)-e-1=f-t to complement the leading 1. But b<10^(f-t) makes this lower digit 9, not 8. Hence the strict exit itself cannot increase rank.

This gives a constructive safe cap plateau of arbitrary duration, not just a finite scan: the seed 2(Q-1) has a=1, every interior arrival is safe and the cap width can rise at most one per clock. Every f with a strict cap crossing has an additional safe exit. Infinitely many f have strict crossings for the fixed a=1 cap trajectory: the cap grows unboundedly by strict integer increase, and a tie crossing a'=10^h is followed at the next width by a strict crossing (the reversal of 10^h is 1). The finite physical seeds grow in width with f, so this is NOT an infinite pigeonhole proof.

## 2. Exact one-clock exit response, all variable higher ranks

For any genuine strict exit E=E_f(b), let r=reverse_f(b) with f-digit padding, C=b-10r, t=v10(b). Reversal of b-1 with f-digit padding is r+Q-11*10^(f-1-t). Reversing the actual 2f+1 digits of E (including its leading 1) therefore gives
    Y=step(E)=11Q^2+(Q-1)C-11*10^(f-t).
This holds for arbitrary b from a strict cap crossing, even if E ends with zero and reversal loses leading zeroes.

Suppose a larger rank e=f+s, s>=1, divides Y. Put v=10^s, Y=(vQ-1)K. Reducing modulo Q-1 gives the exact integer equation
    (v-1)K = j(Q-1)+11(1-10^(f-t))
for some integer j. Since E has leading 1 and width 2f+1, E<2Q^2 and rev(E)<10Q^2, so Y<12Q^2 and (v-1)K<12Q. Also K>0.

### Case t>=1
As f>=2t+2, Q>=10000; the equation gives 1<=j<=13. Since C is divisible by 10^t (both b and its padded reversal have >=t trailing zeroes), Y and K are divisible by 10^t. Reducing the equation modulo 10^t forces j=11 mod10^t. If t>=2 this forces j=11; if t=1 the only extra possibility j=1 would give (v-1)K=10-Q/10<0. Thus j=11 in every case. Consequently
    K=11*10^(f-t)*(10^t-1)/(10^s-1),
    C=K-11*10^(f-t)
     =11*10^(f-t)*(10^t-10^s)/(10^s-1).
In particular 10^s-1 divides 11(10^t-1). Write g=gcd(s,t); the quotient (10^s-1)/(10^g-1) divides 11. Hence s|t or s=2 and t odd (the only nontrivial quotient at most 11 is 1+10). If s<t, C>=99*10^(f-t), impossible since b<10^(f-t) and C<=b. If s=t, C=0 would force b=10r, impossible since v10(b)=t while r has at least t trailing zeroes. If s>t, the only remaining case is s=2,t=1, which gives C=-10^(f-t+1), impossible since r<10^(f-t) and b>0. Thus no higher-rank return at this clock with t>=1.

### Case t=0
The response simplifies to Y=(Q-1)(11Q+C), and C<0 since b_0>0 implies 10r>=Q>b. The equation becomes (v-1)K=j(Q-1), with
    C=K+(j-11)Q.
Thus 1<=j<=10. Reducing mod10 gives b_0=K mod10=j mod10, excluding j=10. Since j<=9, K<Q. As (10^s-1) divides j(Q-1), the gcd identity implies s|f: any nontrivial quotient (10^s-1)/(10^gcd(s,f)-1) is at least 11. Therefore K has digit j at indices 0,s,2s,...,f-s, zero elsewhere.

Write b_i for its padded digits and b_f=0. The integer C is represented by the antisymmetric signed coefficient tape p_i=b_i-b_(f-i), 0<=i<=f, with p_0=j,p_f=-j, and every coefficient in [-9,9]. Normalize the lower f positions with ordinary signed borrow bits u_i in {0,1}, u_-1=0: k_i=p_i-u_(i-1)+10u_i is the i-th digit of K. The top signed coefficient is -j-u_(f-1)=j-11, forcing j=5 and u_(f-1)=1. For each interior i=1,...,f-1, antisymmetry gives
    k_i+k_(f-i)=10(u_i+u_(f-i))-(u_(i-1)+u_(f-i-1)).
If s>=2, the digits at i=1 and f-1 are both zero; the equation forces outgoing sum zero, contradicting u_(f-1)=1. Thus s=1, all k_i=5, and every interior pair equation has outgoing sum 1 and incoming sum 0. The latter forces u_0,...,u_(f-2)=0. If f>=4, the pair i=2 then contradicts outgoing sum 1; if f=2 the fixed pair i=1 requires 2u_1=1. Only f=3 remains. Here p_1=5, so b_1-b_2=5, b_0=5. With b divisible by9 and digits legal, b=495 uniquely.

The exceptional case is genuine: a=601, f=3, b=601-106=495. Original integer orbit
    601398 -> 1494504 -> 5549445
has nonpalindromes at all three clocks, rank3 at the first two and rank4 at the third (width7, so it enters the next cap class). This is not a recurrence: the theorem blocks immediate higher-rank re-entry after the next strict cap exit at f=4.

## 3. Exact scope and constructive consequence

For arbitrary nonlinear higher rank e>f, all positive safe two-block cap plateaux have no rank increase internally or at the first strict exit, and no larger-rank return on the following physical clock, with the SINGLE exception f=3 ->4 just exhibited. This is a uniform two-clock-after-boundary obstruction across all parameter sizes, not fixed-offset scanning. Any genuine indefinitely increasing-rank scheme using two-block cap plateaux must instead include a longer high-density transition, or a fundamentally different stock density. The earlier multiplicative rank-doubling family has width 2f+1 at acquisition; this theorem does not claim it is a cap strict-exit family (the signed difference b restriction matters). In particular the new result does not exclude rank creation from general high-density sources, earlier rank-doubling examples, or longer multi-clock returns.

Executed half-rank-exit.py: 137556 positive signed-difference cases for f=2..9 (including all half-pair delta choices), 3960 random physical cap checks f=2..100, and the explicit exceptional orbit. The cap trajectory from a=1 had 99 strict crossings and 1 tie through width100. All assertions passed. These tests corroborate but do not substitute for the paper proof. Lean/lake unavailable in current runtime; no kernel acceptance, no all-time witness, no proof of Lychrel existence. Next objective: characterize two-or-more clocks AFTER strict exit by the signed response C and changing width, with a constructive delayed reset of the cap at a genuinely increased rank.
