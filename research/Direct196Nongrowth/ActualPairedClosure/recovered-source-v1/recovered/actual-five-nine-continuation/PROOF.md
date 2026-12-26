# Actual coefficient-five / nine continuation

Status: complete source; independent review 和 original native verification pending.

The complete actual Q16 FiveContinuation theorem is retained. The new conclusion is conditional on Q5=16,U10=5,Q11=9. The parent gives U11=10, back cuts UB12=TB12=RB12=1, 和 low cuts UL12=1,TL12=RL12=0.

For any SAME canonical predecessor triple, E11=4,EL11=1,EB11=0. Therefore EL12=0. The exact growth identity is U12=output(E,12)+4+EB12, which gives U12<=14.

Set x=U12,eta=UB13,theta=TB13,phi=RB13,a=T12,b=R12,q=Q12. The actual equations are:
1=(x+eta)/10;
a=(x+1)%10+(x+eta)%10;
1=(a+theta)/10;
b=a%10+(a+theta)%10;
1=(b+phi)/10;
q=b%10+(b+phi)%10.
The three carry bits are at most1.

The latter two reflected equations give a,b>=9. The first gives x>=9; x=9 forces eta=1,a=0, contradiction. Hence x>=10. With x<=14, the first emission gives a+20=2*x+1+eta, so x=14,a=9+eta. If eta=1, then a=10,b<=1, contradiction. Thus eta=0,a=9; the reflected equations then force theta=phi=1,b=q=9. Actual low cuts at13 are1,0,0.

The full generic Q tail step at index12 is retained using the actual index11 nine-branch cuts 和 all-small W row.

Putting U12=14 into the incoming identity forces output(E,12)=9,EB12=1. Since EL12=0 和 E12<=18, the column equation gives E12=9,EL13=0. Reflection gives EB13=1. These conclusions quantify over every SAME supplied canonical predecessor triple.

No public premise is added. The private x<=14 bound is derived from the actual incoming growth. No orbit or inverse-row enumeration is used.
