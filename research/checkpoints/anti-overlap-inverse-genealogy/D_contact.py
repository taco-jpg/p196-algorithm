#!/usr/bin/env python3
"""One verified D(N45) representative to A then exact inherited18 contact+12.
Full D-language membership of actual folded row and center, not exemplar matching.
Usage python3 D_contact.py anti_inverse_wire.py C_recursive_inverse.py
Same 128 absolute A-age cap as prior C contact; no N/horizon grid.
"""
import importlib.util,sys,json
sp=importlib.util.spec_from_file_location('Dgraph',sys.argv[2])
D=importlib.util.module_from_spec(sp);sp.loader.exec_module(D);C=D.C
P=[15,9,6,2,2,8,3,7,8,9,9,10,6,7,9,9,0,0,7,9,14,2,7]
R=[3,9,8,8,9,9,11,2,9,14,8,3,6,2,5,3,0,0,18,18,6,5,3,1,9]
N=45
def member(q,c):
    if c is None or not q or q[0]!=15:return False
    n=len(q)-3
    if n<5 or n%4!=1:return False
    W=(4,1,3)+(6,3,6,3)*((n-5)//4)+(6,8,6,3,1,3)
    assert len(W)==len(q)+1
    S={((0,0,0,0,1,0),(0,),0,0,1,0)}
    for i,(w,r) in enumerate(zip(W,q)):
        S={t for s in S for t,rec,_ in D.transitions(s,w,head=i==0) if rec[0]==r}
        if not S:return False
    return any(cc==c for s in S for _,rec,cc in D.transitions(s,W[-1],last=True))
def check(n,q,c):
    z=str(n)
    assert tuple(int(z[i])+int(z[-1-i]) for i in range(len(z)//2))==q
    assert (None if len(z)%2==0 else 2*int(z[len(z)//2]))==c
    return z!=z[::-1]
def extend(q,a,b,x):
    while a and q[a-1]==x:a-=1
    while b<len(q) and q[b]==x:b+=1
    return a,b
def main():
    q=tuple(P+R);c=12
    assert len(q)==N+3 and member(q,c),'exact D language representative'
    h=[min(9,x) for x in q];l=[x-y for x,y in zip(q,h)]
    n=int(''.join(map(str,h+[c//2]+l[::-1])));seed=n
    for t,g in enumerate((1,0,1,0,0,1,0,0,1)):
        assert check(n,q,c),('source safety',t)
        q,c,gg=C.phys(q,c);assert gg==g
        n+=int(str(n)[::-1])
    assert q==tuple([8,8,10]+[9]*N+[8,10]) and c==2 and check(n,q,c)
    # A release fixed age9, then follow the actual same-position18 interior.
    gcount=0
    for t in range(9):
        assert check(n,q,c)
        q,c,g=C.phys(q,c);gcount+=g;n+=int(str(n)[::-1])
    A=[4,12,7,15,11,11,14];B=[17,14,14,12]
    assert q==tuple(A+[18]*(N-4)+B) and c==8
    a=len(A);b=a+N-4;age=9;contact=None;log=[]
    while age<=128:
        if not check(n,q,c):
            print(json.dumps({'status':'actual palindrome','seed':str(seed),'A_age':age,'contact':contact,'log':log}));return
        if member(q,c):
            np=len(q)-3;assert np>N
            print(json.dumps({'status':'actual D reentry, symbolic recurrence NOT proved','seed':str(seed),'A_age':age,'Nprime':np,'gcount':gcount,'contact':contact,'q':q,'c':c,'log':log}));return
        if contact is None and b-a<=2:contact=age
        log.append({'age':age,'head':q[:6],'m':len(q),'c':c,'stock':None if contact is not None else [a,b]})
        if contact is not None and age>=contact+12:
            print(json.dumps({'status':'no D reentry through actual first contact+12','seed':str(seed),'N':N,'contact':contact,'A_age':age,'log':log,'work':D.work}));return
        Y,cc,g=C.phys(q,c);gcount+=g
        if contact is None:
            aa=a+1;bb=b-1;assert all(Y[i]==18 for i in range(aa,bb))
            a,b=extend(Y,aa,bb,18)
        q,c=Y,cc;age+=1;n+=int(str(n)[::-1])
    print(json.dumps({'status':'UNKNOWN fixed 128 A-age cap','contact':contact,'log':log,'work':D.work}))
if __name__=='__main__':
    try:main()
    except D.Capped as e:print(json.dumps({'status':'UNKNOWN '+str(e),'work':D.work}))
