from itertools import product

def reverse(n): return int(str(n)[::-1])
def step(n): return n+reverse(n)
def folded(n):
    d=list(map(int,str(n))); m=len(d)//2
    return [d[i]+d[-1-i] for i in range(m)], d[m] if len(d)%2 else None

def realize(q,c):
    return int(''.join(str(min(v,9)) for v in q)+str(c)+''.join(str(max(v-9,0)) for v in q[::-1]))

F={}; G={}
for l,h,q,b in product(range(2),range(2),range(19),range(2)):
    if (q+b)//10!=h: continue
    low=(q+l)%10; high=(q+b)%10; u=(q+l)//10
    F.setdefault(((l,h),low+high),[]).append(((u,b),q))
    for z in range(10):
        G.setdefault(((l,h,z),low+z),[]).append(((u,b,high),q))

def walk(T,s,word):
    paths=[(s,())]
    for w in word:
        paths=[(t,old+(q,)) for s,old in paths for t,q in T.get((s,w),[])]
    return paths

assert walk(F,(0,0),[17,11])==[((1,1),(8,15))]
assert walk(F,(1,1),[9,18,9,18])==[((1,1),(14,8,14,18))]
assert set(walk(F,(1,1),[9,18,9]))=={((0,1),(14,8,9)),((1,1),(14,8,14))}
assert walk(F,(0,0),[8,15])==[((0,1),(4,7))]
assert walk(F,(0,1),[14,8,14,18])==[((0,1),(17,3,17,8))]
assert walk(F,(0,1),[14,8,14])==[((1,0),(17,3,17))]
assert walk(F,(0,0),[4,7,17,3,17])==[((0,0),(2,3,18,11,8))]
assert walk(F,(0,0),[8,17,3,17])==[((1,0),(4,8,11,18))]
assert walk(F,(1,0),[8,17,3,17])==[((0,0),(3,18,11,8))]
assert not walk(F,(0,0),[2,3,18])
for word in ([8,15,14,8,14],[4,7,17],[2,3,18]):
    assert not walk(G,(0,1,1),word)

# Direct literal corroboration; arbitrary-rank conclusion uses the block equations.
count=0
for k in range(81):
    n=[17,11]+[9,18]*(2*k+1)+[9]
    p=[8,15]+[14,8,14,18]*k+[14,8,14]
    q=[4,7]+[17,3,17,8]*k+[17,3,17]
    x=realize(q,4)
    if k%2==0:
        u=k//2
        r=[2,3,18,11,8]+[4,8,11,18,3,18,11,8]*u
        x=realize(r,2)
        assert x!=reverse(x)
        assert x%11==(12+23*u)%11
        x=step(x);count+=1
    assert folded(x)==(q,4) and x!=reverse(x)
    for target,c in [(p,9),(n,9),([8,10,2]+[9]*(4*k+3),None)]:
        x=step(x);count+=1
        assert folded(x)==(target,c) and x!=reverse(x)
    x=step(x);count+=1
    assert str(x)=='902'+'9'*(8*k+6)+'308' and x!=reverse(x)
print('PASS 13 unrestricted local block/prefix certificates;',count,'literal transitions')
