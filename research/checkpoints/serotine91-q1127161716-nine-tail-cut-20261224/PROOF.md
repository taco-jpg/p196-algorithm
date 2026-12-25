# Q1127161716NineTailCut — mathematical source argument

Status: preliminary argument; no Lean or native acceptance. The exact direction was announced in issue481/8045185534 after fresh9/13 issue windows 和 an exact default-branch code search. Genuine Serotine8013 asks for existing ownership/API.

Let q be the SAME admissible width-L row, L>=11, with prefix
[11,2,7,16,17,16,9,9,9,9]. Put M=L+1, s=nextColumns(q,L),
z=nextColumns(s,M), w=nextColumns(z,M). Require actual terminal carries
q:1, s:0, z:0. Intended conclusion: w0=9, together with this implication:
if every in-range w coefficient is at most9, then back_q6=0,back_s7=1,
back_z7=0; those actual states propagate to cut10; q10 belongs to{0,1,2,4,9}.

The first six growth outputs are s[0..5]=[2,4,9,14,15,15].
Consequently z[0..4]=[4,9,9,9,12]. Back_z4=1 propagates through the three
earlier nines to back_z1=1, giving w0=9. The fourth numeric palindrome
must therefore use the ordinary all-small step_palindrome_iff alternative.

Write delta=back_q6. The q6..q9 nines propagate delta through back_q10.
Growth gives s6=6+delta, s7+9*delta=9, low_s7=low_s8=0. Since s6<=7,
back_s6=0 和 z5=11, hence low_z6=1.

If delta=1, then s6=7,s7=0,back_s7=0. Nongrowth gives z6=15,z7<=1.
Thus low_z7=1,back_z6=1,back_z7=0, giving w6=11, a contradiction.
Therefore delta=0.

Now s6=6 和 s7=s8=s9=9, with low_s7..low_s10=0. Put kappa=back_s7.
The s nines propagate kappa through back_s10. Nongrowth gives z6=13+kappa
和 z7+9*kappa=18. If kappa=0, z7=18,low_z7=low_z8=1,back_z7=1,
so w7>=17, impossible. Therefore kappa=1.

Thus z6=14 和 z7=z8=z9=9, with low_z7..low_z10=1. Put theta=back_z7.
The final equation gives w6=9+theta, hence theta=0. The z nines propagate
zero through back_z10. At cut10, the actual low/back states are
q:(1,0), s:(0,1), z:(1,0).

## Exact scalar exit at cut10

Write v=q10, eta=back_q11, beta=back_s11, gamma=back_z11,
c=low_q11, a=s10, d=low_s11, b=z10, e=low_z11, r=w10.
All named carries are binary. The SAME-row equations are:
0=(v+eta)/10; c=(v+1)/10; a+10*c=v+10;
1=(a+beta)/10; d=a/10; b+10*(d+1)=2*a+beta;
0=(b+gamma)/10; e=(b+1)/10; r+10*e=2*b+1+gamma; r<=9.

The first equation gives v<=9. If v=9, then eta=0,c=1,a=9,beta=1,d=0,
b=9,e=1,gamma=0,r=9. Thus the same low/back profile propagates one step.

For v<=8: c=0,a=v+10,d=1,b=2*v+beta. The zero z-back carry gives b<=9.
If b=9, binary beta forces v=4,beta=1; gamma=0. If b<=8, e=0 和
r=2*b+1+gamma<=9 imply b<=4, hence v<=2. When v=2, necessarily
beta=gamma=0. Therefore v belongs to{0,1,2,4,9}, with the correlations
v=2 => beta=gamma=0; v=4 => beta=1,gamma=0; v=9 => full profile extension.

## Proposed actual attachment

Under the previously reviewed actual Q16/U10=5 branch, Rlow10=1,
R10=2+2*Uback11+Tback11 in[2,5], Rback10=0, 和
Q10=2*R10+1+Rback11 in[5,12]. Intersection with the generic cover forces
Q10=9,R10=4,Rback11=0,Uback11=1,Tback11=0,T10=12.
This attachment remains a separate source obligation. The exact original
current rows, clocks 和 palindrome premise must be preserved.

No inverse census, orbit evaluation, accepted-proof rerun or native process
was used for this argument.
