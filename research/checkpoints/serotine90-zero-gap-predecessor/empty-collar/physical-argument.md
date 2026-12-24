# Physical empty-collar obstruction draft

Status: mathematical derivation only; not Lean verified.
All five transitions are actual folded successors:
q --growth--> g --growth--> e --nongrowth--> h --nongrowth--> k --nongrowth--> m.
q[0..5]=[9,9,10,9,9,x], 0<=x<=8. N=width(e)=L+2, W=width(g)=L+1.
Accepted second growth gives e[0..5]=[1,0,10,0,10,x].
Actual low ports c_e(5)=1,c_e(6)=0. The pending prefix integration must obtain
c_h(5)=c_k(5)=0 from the accepted connected three-product prefix API.
E=e6, F=e7. Each high carry below is the actual carry of the named row:
alpha=c_e(N-6),delta=c_e(N-7),eta=c_e(N-8);
beta=c_h(N-6),epsilon=c_h(N-7),theta=c_h(N-8);
gamma=c_k(N-6),zeta=c_k(N-7),iota=c_k(N-8). All are <=1.

alpha=(E+delta)/10; delta=(F+eta)/10.
H=2*x+1+alpha=h5.
H6=E%10+(E+delta)%10.
H7=(F+E/10)%10+(F+eta)%10.
beta=(H6+epsilon)/10; epsilon=(H7+theta)/10.
K=H%10+(H+beta)%10=k5.
K6=(H6+H/10)%10+(H6+epsilon)%10.
K7=(H7+(H6+H/10)/10)%10+(H7+theta)%10.
gamma=(K6+zeta)/10; zeta=(K7+iota)/10.
m5=K%10+(K+gamma)%10.
m6=(K6+K/10)%10+(K6+zeta)%10.
m7=(K7+(K6+K/10)/10)%10+(K7+iota)%10.

Physical two-growth restrictions: A=q6, r=c_q(L-7), u=(A+r)/10,
G=g6,V=g7,v=c_g(W-7),b=(G+v)/10,w=c_g(W-8).
G=A%10+x+u; V=(q7+A/10)%10+(A+r)%10.
v=(V+w)/10; E=(G+1)%10+x+b.
F=(V+(G+1)/10)%10+(G+v)%10.
Thus E>=x; x=6 implies E<=15.
If x=3,E=3, then G=9,b=v=0,A in {6,15},V>=5.
v=0 also gives V<=9, so F=(V+1)%10+9 is9 or>=15.

Assuming m5,m6,m7<=9:
x8 forces alpha=beta=0; quotient equations give E<=4, contradiction.
x6 forces alpha=beta=gamma=1; quotient equations give E>=17, contradiction.
x3 forces alpha=beta=0, then E=3.
If F>=15, delta=1,H7>=10,epsilon=1; m6<=9 forces epsilon=0.
If F=9, split eta:
eta0 gives delta0,H6=6,H7=18,epsilon1,K7=16+theta, and m7>=13.
eta1 gives delta1,H7=9; m6<=9 forces epsilon=zeta=0;
epsilon0 forces theta0, then K7=18 forces zeta1.

Full width-30 controls separately cover x=0,1,2,4,5,7.
No actual-196 reachability or global graph converse is claimed.
