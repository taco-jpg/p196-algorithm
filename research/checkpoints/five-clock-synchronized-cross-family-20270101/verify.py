"""Exact polynomial certificates and independent literal checks. Requires sympy.
No finite horizon is claimed as proof of all-time nonpalindromicity."""
import sys
import sympy as sp
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
Q=10**6; B=Q**2; DELTA=244558; K0=11*DELTA; K3=19209872
C=(Q-1)*(Q*K3+99*Q//10)
X=sp.symbols('X'); P=B**2*X
inner=[('2','690135309864','690135309864690137999997','309864690135','309864690135309862'),('5','379170620829','379170620829379175999994','620829379170','620829379170620824'),('9','659431340568','659431340568659440999990','340568659431','340568659431340559'),('192','098626901373','098626901373098719999807','901373098626','90137309862690128')]
caps=[('19209862','690137309862','690137309871'),('101319489','580510419489','580510419580'),('1015405474','494525505474','494525506479'),('1269350219','549780450219','549780461378'),('2537709340','090659909340','090659921757'),('4966409779','190220809779','190220844405'),('9921929558','270441729558','270441797711'),('18743958117','541882458117','541882506412'),('97283429302','970697029302','970696571631'),('183665859695','050304949695','050304133352'),('930334456644','453355546644','453345566971'),('1750668913290','006709993290','006691133932')]
def rev(n):return int(str(n)[::-1])
def F(n):return n+rev(n)
def ev(T):
    z=0
    for i,w in enumerate(T):
        z=z*X+int(w)*(X-1)/(B-1) if i%2 else z*10**len(w)+int(w or '0')
    return sp.expand(z)
def revT(T):return tuple(w[::-1] for w in T[::-1])
def zero(z):assert sp.expand(z)==0
Y=B*X; S=(Y-1)/(B-1)
W=Q*B*Y*S+(Q+1)*Y+S
zero(ev(inner[0])-(Q-1)*K0*W)
for t,u in zip(inner,inner[1:]):zero(ev(t)+ev(revT(t))-ev(u))
zero(ev(inner[-1])-(P-1)*(K3+C*S))
zero(ev(caps[0])-(K3-1+C*S))
for t,u in zip(caps,caps[1:]):zero(10**len(t[0])*B*X+ev(t)-ev(revT(t))-ev(u))
assert all(len(t[0])<=12 for t in caps[:11]) and len(caps[-1][0])==13
skew=('750668913290','006709993290','006691133932')
zero(ev(caps[-1])-P-ev(skew))
y=ev(skew); r=ev(revT(skew)); K=11*P+y-10*r
u=('357356947289','082710917289','083492473361')
zero(ev(u)-(K-9*P-1))
J=K+10*P-10*ev(revT(u))-9
D=(P-1)*(P**2+1)
N13=D*J+sp.Rational(99,10)*P*(P**2-P+1)
f=sp.Poly(sp.expand(N13*1000001/11),X)
assert all(c.q==1 for c in f.all_coeffs())
coeff=[int(c)%13 for c in f.all_coeffs()]; assert coeff==[3,3,10,3,1]
# A quartic over F_13 is irreducible iff it has no linear or quadratic factor.
fm=sp.Poly.from_list(coeff,X,modulus=13)
for a in range(13):assert fm.eval(a)%13!=0
for a in range(13):
    for b in range(13):assert not fm.rem(sp.Poly(X**2+a*X+b,X,modulus=13)).is_zero
print('All symbolic coefficients and mod-13 irreducibility passed.')
def bq(word):return sum(int(c)*Q**i for i,c in enumerate(word[::-1]))
for k in (1,2,3,4,8,16,32,64):
    w='10'*k+'11'+'01'*k; m=len(w); z=w+'00'+w
    V=bq(z); U=bq(w)*Q**(m+2); L=12*(k+1); p=10**L
    n=(Q-1)*(DELTA*U+1)
    rows=[n]
    for j in range(18):rows.append(F(rows[-1]))
    assert rows[1]==(Q-1)*(Q**len(z)+DELTA*V+1)
    assert rows[2]==(Q-1)*K0*V
    x=B**(k-1)
    for j,T in enumerate(inner,2):assert rows[j]==(p*p+1)*int(ev(T).subs(X,x))
    for t,T in enumerate(caps):assert rows[5+t]==(p-1)*(p*p+1)*(int(ev(T).subs(X,x))+1)
    assert rows[17]==int((D*K).subs(X,x));assert rows[18]==int(N13.subs(X,x))
    assert all(n!=rev(n) for n in rows)
    assert rows[18]%(p-1) and rows[18]%(p*p+1)
print('8 independent literal roots, all clocks 0 through 18 safe and exact.')
