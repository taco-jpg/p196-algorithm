# Actual Q16 coefficient-five continuation

Status: complete Lean source, independent source review 和 original native compilation pending.

The original actual-row hypotheses are unchanged: the canonical row at time t has prefix [1,7,15,11,6,14], future growth clock000100, 和 a palindrome at t+7. The complete Q16 attachment conclusion is retained.

Under Q5=16 和 U10=5, attachment gives Q10=9,T10=12,R10=4, reflected cuts UB11=1,TB11=RB11=0, 和 RL11=0. Actual low transitions give UL11=0,TL11=1. The Q10=9 branch supplies every actual cut required by the arbitrary-index nine-tail theorem at index11. Its full correlated Q11 cover {0,1,2,4,9} is retained.

Set x=U11,eta=UB12,theta=TB12,phi=RB12,a=T11,b=R11,q=Q11. Actual reflected transitions 和 non-growth emissions give:
1=(x+eta)/10;
a=x%10+(x+eta)%10;
0=(a+theta)/10;
b=(a+1)%10+(a+theta)%10;
0=(b+phi)/10;
q=b%10+(b+phi)%10.
The three actual carry parameters are bounded by1. No extra bound on x is assumed.

The zero quotients give a,b<=9. Thus q=2*b+phi<=9 gives b<=4. If a=9, then theta=0 和 b=9, a contradiction. Hence a<=8,b=2*a+1+theta,a<=1. The first quotient gives x>=9; x=9 forces eta=1,a=9, so x>=10. Also x+eta<20, giving a+20=2*x+eta. Consequently x=10 和 a=eta.

For eta=0: a=0,b=1+theta,q=2+2*theta+phi. The Q cover forces phi=0 和 q in{2,4}.
For eta=1: a=1,b=3+theta,q=6+2*theta+phi. The Q cover forces theta=phi=1,b=4,q=9.
Actual low transitions give UL12=1,TL12=RL12=0. All these correlations appear in the public conclusion.

For every supplied canonical predecessor triple f,a,e at times t-3,t-2,t-1, the incoming coefficient-five theorem supplies E11=F11<=9,A11=(F11+1)%10+9, 和 U11>=9 implies U11=E11+6. Substituting U11=10 yields E11=F11=4,A11=14. These are the same supplied canonical rows; no replacement predecessor or extra age hypothesis is introduced.

The revised Q16 attachment, arbitrary-index Q nine-tail step, 和 incoming five-exit modules are source dependencies with native verification still pending. The portable generator is included. Its equivalent JS rendering is exact; Python execution was unavailable because the host is offline.
