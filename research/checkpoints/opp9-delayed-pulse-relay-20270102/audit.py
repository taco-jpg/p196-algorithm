"""Literal reverse-add replay. Finite family identity, not existence."""
W='GFFFGFGFFFGFGFGFFGFGFGFGFFGFGFGFGFFGFFGFGFGFF'
TAILS=[([1,2,2],21),([3,0,0,0,1,2,2],28),([3,3,0,0,0,1,2,2],45)]

def seed(L,M,tail):
    q=[10,17,18]+[0]*L+tail+[9]*M
    hi=[max(0,z-9) for z in q]
    lo=[z-h for z,h in zip(q,hi)]
    return int(''.join(map(str,hi))+'8438'+''.join(map(str,lo[::-1])))

def audit(L,M,tail,end):
    n=seed(L,M,tail); x0=L+len(tail)+2; y0=x0+1+M; mid=x0+1+M//2
    for t in range(end+1):
        s=str(n); a=list(map(int,s)); q=[u+v for u,v in zip(a,a[::-1])][:len(a)//2]
        assert s!=s[::-1]
        x=max(i for i in range(mid) if q[i]!=9)
        y=next(i for i in range(mid,len(q)) if q[i]!=9)
        assert (q[x]<9)!=(q[y]<9) if t<end else (q[x]<9)==(q[y]<9)
        if tail==TAILS[-1][0] and t in (12,21,28,44,45):
            assert (q[0],q[x],q[y],x-x0,y-y0,len(s)-2*y)=={
                12:(15,4,16,2,2,4),21:(15,18,0,5,3,6),
                28:(16,14,4,8,3,9),44:(8,2,13,14,3,16),45:(17,5,7,14,3,16)}[t]
        # For the guard-insertion argument, verify a persistent zero core
        # at the reference cuts and a persistent 9 core in the tracked gap.
        assert all(z==0 for z in q[50:L-45])
        assert all(z==9 for z in q[mid-5:mid+6])
        if t==end: break
        nn=n+int(s[::-1]); assert ('G' if len(str(nn))>len(s) else 'F')==W[t];n=nn

def heads(w):
    S={(15,)}
    for c in w:
        S={p+((p[-1]%10+1) if c=='G' else 2*p[-1]+b,)
           for p in S for b in (0,1) if (p[-1]+b>=10)==(c=='G')}
    return S

def check_gate():
    count=0
    for q in range(19):
        for r in (0,1):
            if (q+r)//10!=1: continue
            a=q%10+(q+r)%10;assert a<=17
            for s in (0,1):
                if (a+s)//10!=1:continue
                b=a%10
                for t in (0,1):
                    c=(b+1)%10+(b+t)//10
                    assert c<=8
                    for u in (0,1):
                        assert 2+(c+u)//10==2
                        count+=1
    for w,k in [('GFGFGGFFFGFGFFGFGFFFGFFFGF',17),('GFGFGGFFFGFGFFGFGFFGGFFFGGF',2)]:
        S=heads(w);assert len(S)==k and all(p[:8]==(15,6,13,4,9,10,1,3) for p in S)
    return count
if __name__=='__main__':
    for L in range(120,129):
        for M in range(120,129):
            for tail,end in TAILS:audit(L,M,tail,end)
    print('PASS', 243, 'seeds',81*(21+28+45),'steps',81*(22+29+46),'rows',check_gate(),'gate assignments')
