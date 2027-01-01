"""R16 exact one-cell seam cancellation; source Git blob
0efde54ec7c852bc5624220294b606a45422a7f2. Independent arithmetic
replay. Conditional growing-cap induction ONLY; not an existence proof.
Run: python3 r16_seam_cancellation.py

For a seam x, incoming low l, protected high H, incoming growth digit d,
write lp,u=divmod(x+l,10), h,v=divmod(x+H,10).
The next protected pair a has reference boundary L,H,D.
F: require lp=L. G: require floor((a+lp)/10)=floor((a+L)/10)
and (a+lp)%10+v=(a+L)%10+D. Because the remaining protected
suffix contains a non-9 pair before the center, its high carry is
independent of the perturbed incoming low carry. These equations keep
the whole protected suffix (and true center) equal, by induction over
the actual columns. The seam updates to u+v (F) or u+d (G).

At each eight-clock rebase, absorb the seam into the cap, shift the
cut by one, and complement the reference. The body and center retain
their exact moving-frame shape. Every wall phase contains an odd pair,
which rules out a palindrome even at the initial clock. This proves
all-time safety IF an actual finite exterior cap generates accepted
port schedules indefinitely. That last obligation remains unresolved.

Independent outer genealogy: on any infinite GFFF calendar, the
outer q0 is 10,1,2,5 over the four phases. At each G, q1 belongs
to {4,5,13,14}. Write q1=4+s+9h with binary s,h; h_next=s.
The three flat incoming high bits at column 1 are
(1,s*s_next,s XOR s_next). For GFFF forever the q2 values 4 and
13 are impossible: they force s=1, seam-after-G v=9, next w=9.
If s_next=1 then q2_next is 0 or 1, which cannot reach the next
required high port. If s_next=0 then q2_next=9 with h_next=1,
again too small after G. Thus a shifted complement q2(k+2)=18-q1(k)
forces s=0 indefinitely; then q2=14 indefinitely but the macro
14 -> 18 contradicts it. Likewise q1(k+2)=18-q0(k)=8 is impossible.
This excludes anti-complement insertion at either of the first two
pair boundaries, not arbitrary growing exterior caps.

No Lean kernel check was performed. No complete Lychrel claim.
"""
from itertools import product
from collections import Counter

B = [[14,14,10,1,2,9,9,0,0],[18,10,1,3,7,16,13,8,17],[1,3,7,14,9,18,18,18,16],[2,3,7,14,9,16,13,8,17],[1,10,1,3,7,9,9,0,0],[18,14,10,1,2,4,10,2,4]]
W = [[18,14,10,1,2,4,10,2,4],[10,10,1,3,7,9,9,0,0],[11,3,7,14,8,15,11,4,8],[9,1,3,7,16,15,11,3,7],[8,18,17,15,11,9,9,9,9],[9,17,16,14,10,3,7,15,10],[7,16,14,10,1,2,4,9,9],[8,15,12,6,14,6,12,5,11],[9,18,17,15,10,6,12,5,10],[9,9,9,9,9,0,1,4,9]]
V = [[35,30,30,0,2,20,30,0,4],[39,30,10,0,7,20,30,0,0],[12,10,0,20,9,30,30,20,17],[2,0,0,30,9,30,30,10,16],[1,20,0,10,7,10,30,0,17],[28,30,20,0,2,10,30,0,0]]
C = [[0,18,[8,7]],[1,-1,[0,3,2]],[1,-1,[1,6,4]],[1,-1,[3,12,8]],[1,-1,[8,4,17]],[0,2,[0,6,6]],[0,4,[1,12,12]],[0,10,[4,5,5]]]

def ref(t,i):
    k,r=divmod(t,8); j=i-k
    x=B[(-j-1)%6][r] if j<0 else W[j][r] if j<len(W) else 9
    return 18-x if k%2 else x

def port(t,i):
    k,r=divmod(t,8); j=i-k
    assert j<=0
    x=V[(-j)%6][r]; l,h,d=x//20,x//10%2,x%10
    if k%2: l,h,d=1-l,1-h,9-d if r%4==0 else 0
    return l,h,d

def core(t):
    s,z,q=C[t%8]; s^=(t//8)%2
    return [x if s else 18-x for x in q], -1 if z<0 else z if s else 18-z

def suffix(t,i):
    q,z=core(t)
    return [ref(t,j) for j in range(i,len(W)+20+t//8)]+q,z

def exact_step(q,z,l,d,g=None):
    u=[]; v=[0]*len(q)
    for x in q:
        l,y=divmod(x+l,10); u.append(y)
    if z<0: h,e=l,-1
    else: h,e=divmod(z+l,10)
    for i in reversed(range(len(q))):
        h,v[i]=divmod(q[i]+h,10)
    if g is None: g=h
    out=[u[i]+(d if i==0 else v[i-1]) if g else u[i]+v[i] for i in range(len(q))]
    if g and z<0: cz=2*v[-1]
    elif g: out.append(e+v[-1]); cz=-1
    else: cz=2*e if z>=0 else -1
    return out,cz,h

def guard(j,t0=0):
    out=[]
    def walk(t,x,p):
        if t==8: out.append((p,x)); return
        r=t0+t; g=r%4==0; L,H,D=port(r,j+1); a=ref(r,j+1)
        for l,d in product(range(2),range(10) if g else [0]):
            lp,u=divmod(x+l,10); h,v=divmod(x+H,10)
            if not g:
                if lp!=L: continue
            elif (a+lp)//10!=(a+L)//10 or (a+lp)%10+v!=(a+L)%10+D:
                continue
            walk(t+1,u+(d if g else v),p+((l,h,d),))
    walk(0,ref(t0,j),())
    return out

def fold(n):
    a=list(map(int,str(n))); m=len(a)//2
    return [a[i]+a[-i-1] for i in range(m)],2*a[m] if len(a)%2 else -1

def audit():
    for n in range(10,10000):
        q,z=fold(n); q1,z1,h=exact_step(q,z,0,1)
        nn=n+int(str(n)[::-1]); assert (q1,z1)==fold(nn)
        assert h==int(len(str(nn))>len(str(n)))
    for t in range(48):
        q,z=suffix(t,-18); l,h,d=port(t,-18)
        r,rz,rh=exact_step(q,z,l,d,t%4==0)
        assert (r,rz)==suffix(t+1,-18) and rh==h
        assert any(ref(t,j+t//8)%2 for j in range(len(W)))
    expected=[168,8,38,57,146,4]
    for j,count in zip(range(-6,0),expected):
        E=guard(j); assert len(E)==count
        assert len(guard(j+1,8))==count
        for p,x in E:
            q,z=suffix(0,j)
            for t,(l,h,d) in enumerate(p):
                q,z,hh=exact_step(q,z,l,d,t%4==0)
                assert hh==h
                target,cz=suffix(t+1,j+1)
                assert q[1:]==target and z==cz
            assert q[0]==x
        print(j,count,'outputs',sorted({x for p,x in E}),
              'high traces',dict(sorted(Counter(''.join(str(h) for l,h,d in p) for p,x in E).items())))
    assert {x for p,x in guard(-6)}==set(range(19))
    print('PASS: true-center replay and one-cell guarded seam. No actual head induction established.')

if __name__=='__main__': audit()
