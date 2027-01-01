# Heterogeneous sign-stock first contact (variable cap, exact)

Finite forward relay, not a proved recurrent family or a Lychrel seed. This connects two independent scalar amplitude species through genuine overlap and preserves a complementary middle pair for one actual contact step.

Let k>=2, Y=10^(k-1), X=10Y, P=X²=100Y², p=2k. Define M=(5X²-X+5)/9, so M-1 is literal decimal 5^k4^k, B_p(M)=P-R_p(M-1)=M, and M ends5. Put C=M/5=(100Y²-2Y+1)/9. Its true p digits are 1^k 0 8^(k-2) 9. Therefore its padded reversal is (890Y²-790Y-1)/9 and B_p(C)=(100Y²+790Y+1)/9. The exponent sign pattern is S=1-P+P²+P³. The ordinary positive seed is n0=2M S=10 C S, whose trailing zero proves nonpalindromicity.

More generally on reflection-symmetric sparse exponents e_i with large gaps and a sign palindrome on all but the top (+), source M·S would itself be a palindrome by the signed cap identity. We do NOT use that palindrome as a Lychrel seed. Its doubled, shifted successor 10C S admits two coefficient species after one genuine clock: A=10C+R_p(C) for equal neighboring signs and B=10C+B_p(C) at sign changes. Here A=210Y²-90Y+1 and B=(1100Y²+770Y+11)/9. For the specified S the resulting actual integer is
n1=A-BP+BP²+AP³.
This is obtained by ordinary reversal of n0 (source shifted terms are separated at width p; resulting terms may overlap). It is not a formal extrapolation beyond a carry contact.

For k>=2, A=2P+a, a=10Y²-90Y+1; B=P+u+2, u=(200Y²+770Y-7)/9. Ordinary signed carry normalization yields
n1=2P⁴+(a+1)P³+uP²+(P-u)P+a.
The leading2 and final1 give true safety.

For n1, a has padded block word 0 9^(k-2) 1 0^(k-1) 1, u has 2^(k-2) 3 0 7^k. Hence R_p(a)=10Y²+2Y-10, R_p(a+1)=R_p(a)+P/10; R_p(u)=(700Y²-(671/10)Y-2)/9; R_p(u-1)=R_p(u)-P/10. Its ordinary width is 4p+1, so true reversal is
2+10R_p(a+1)+10R_p(u)P+10R_p(P-u)P²+10R_p(a)P³.
The exact block addition carries are 2,8,3,1 for every Y>=10, giving
n2=3P⁴+(a'+2)P³+u'P²+(P-u')P+a',
a'=10Y²-70Y-97, u'=8P+u-2-10R_p(u)=(400Y²+1441Y-5)/9.
The two central blocks remain exactly complementary. Distinct actual leading digit3 and width4p+1 are checked. For safety at n2, u' has digit word 4^(k-2) 604 5^(k-1), R_p(u')=(500Y²-(1342/10)Y-4)/9, so
u'+10R_p(u')+5=6P+11Y.
The low block reversal from n2's leading3 and high a'+2 has outgoing block carry5 (last digit of a'+2 is5). If n2 were a palindrome, the next reversed block would require u'+10R_p(u')+5=0 modP, but 0<11Y<P. Thus n2 is nonpalindromic for all k>=2.

## Conditional general contact equations

For independent P=10^p,Q=10^q consider the true positive integer
n=h P²Q²+(a+δ)P Q²+uP Q+(Q+σ-u)P+a,
with all four blocks in range and h a true ℓ-digit leading cap. Let t=R_q(u), t_-=R_q(u-σ-1) if valid, r=R_p(a), s=R_p(a+δ). Its true reversal (including leading block R(h)) has block contributions R(h)+10^ℓ s,10^ℓ t,10^ℓ(Q-1-t_-),10^ℓ r. Add to n and normalize in bases P,Q,Q,P using exact carries k0..k3. Then h'=h+k3 and
δ'=δ-R(h)+k2+10^ℓ(r-s)+(k0-k3)P,
σ'=σ-10^ℓ+k0+k1+10^ℓ(t-t_-)+(10^ℓ-k1-k2)Q.
For ℓ=1, if adding δ/subtracting σ+1 only affects the units digit without internal carry, and if k0-k3=δ and k1+k2=11+σ, then δ+σ=h-1 implies δ'+σ'=h'-1. These gates are conditional, not automatically true. The family n1->n2 is their exact special case. Subsequent literal contact can violate the unit gates and produce large opposite δ/σ defects; no renewal, growth-rank reset, or all-time invariant is established.
