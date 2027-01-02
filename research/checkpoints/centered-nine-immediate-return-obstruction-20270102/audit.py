from itertools import product
E={(0,1,8),(1,1,9),(0,0,9)}
O={(0,0,0),(1,0,1),(1,1,0)}
ALL=list(product(range(2),range(2),range(10)))
def edge(s,w):
    l,h,z=s
    for q,a in product(range(19),range(2)):
        if (q+a)//10==l and z+(q+h)%10==w:
            yield (a,(q+h)//10,(q+a)%10),q

def prev(T,w):
    return {(s,q,t) for s in ALL for t,q in edge(s,w) if t in T}
assert {t for s in E for t,_ in edge(s,9)}==O
assert {t for s in O for t,_ in edge(s,9)}==E
B10=prev({(0,1,7)},10)
assert B10=={((1,0,3),17,(0,1,7)),((1,1,2),17,(0,1,7))}
B4=prev({s for s,_,_ in B10},4)
assert B4=={((0,0,2),2,(1,0,3)),((0,1,1),2,(1,0,3)),((1,0,3),11,(1,1,2)),((1,1,2),11,(1,1,2))}
assert {s for s,_,_ in B4}.isdisjoint(E|O)
print('Exact all-state boundary certificate:',len(ALL),len(B10),len(B4),'disjoint')

def step(n): return n+int(str(n)[::-1])
def fold(n):
    d=list(map(int,str(n)))
    return [a+b for a,b in zip(d[:len(d)//2],d[::-1])]
count=0
for i,j in product(range(1,8),range(9)):
    if i+j<9: continue
    k=i+j-9
    for r in range(1,80,2):
        qs=[10+i,j]+[0,9]*(r//2)+[0]
        n=int(''.join(str(min(q,9)) for q in qs)+'9'+''.join(str(max(q-9,0)) for q in qs[::-1]))
        W=step(n)
        Y=int(f'{i+2}{k}{j}'+'9'*(2*r)+f'{j+1}{k}{i+1}')
        assert len(str(W))==len(str(n))+1
        assert fold(W)==[i+1,i+j+1,j]+[9]*r
        assert step(W)==Y and len(str(Y))==len(str(W))
        assert all(str(x)!=str(x)[::-1] for x in (n,W,Y))
        count+=1
print('Independent literal two-clock alternative-birth controls:',count)
