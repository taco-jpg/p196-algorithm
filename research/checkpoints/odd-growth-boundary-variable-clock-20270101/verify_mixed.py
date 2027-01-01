"""Mixed parity exact prefix and literal integer checks."""
from verify import prefix, rank_graph

A=[((1,5),4)]
B=[((1,4),4),((1,10),4),((3,10),4),((5,6),3),((1,5),2)]
C=[((1,4),4),((1,10),4),((3,10),4),((5,7),3),((1,6),2),((1,5),4)]
D=[((1,6),4),((1,5),4)]
P=(1,5,8,4,9,9,10,11,7,4,17,13,13,6,7,14,14,6,15,6)

def macro(S,head,t):
    for i in range(t):
        S={v for w in S for b in (0,1) for v,g in [prefix(w,b)]
           if g==(i==t-1) and (i<t-1 or v[:2]==head)}
    return S

def relation(path):
    E={}
    for q in range(19):
        S={(1,5,q)}
        for hd,t in path:S=macro(S,hd,t)
        E[q]={v[2] for v in S}
    return E

def robust(w):
    a,g=prefix(w,0);b,h=prefix(w,1)
    assert g==h
    k=next((i for i in range(len(a)) if a[i]!=b[i]),len(a))
    return a[:k],g

def fold(n):
    d=list(map(int,str(n)))
    return tuple(d[i]+d[-1-i] for i in range(len(d)//2))
def rev(n):return int(str(n)[::-1])
def literal(n,path):
    assert n!=rev(n) and fold(n)[:2]==(1,5)
    L=len(str(n))
    for hd,t in path:
        for i in range(t):
            n+=rev(n)
            assert n!=rev(n)
            assert len(str(n))==L+int(i==t-1)
        L+=1
        assert fold(n)[:2]==hd
    return n

def run():
    EA,EB,EC,ED=map(relation,(A,B,C,D))
    nonempty=lambda E:{q:sorted(v) for q,v in E.items() if v}
    assert nonempty(EA)=={9:[13],10:list(range(6,15)),11:list(range(5,13)),12:[13],14:[13]}
    assert nonempty(EB)=={8:list(range(3,8)),9:list(range(3,8))}
    assert nonempty(EC)=={8:list(range(3,13)),9:list(range(3,13))}
    assert nonempty(ED)=={9:[3,4,9,10,11,12],12:[3,4,9,10,11,12],13:list(range(3,13)),14:list(range(3,13))}
    assert rank_graph({q:EA[q]|EB[q] for q in EA})[0]=={10,11}
    assert rank_graph({q:EA[q]|EC[q]|ED[q] for q in EA})[0]==set(range(8,15))
    w=P;lengths=[len(w)];growth=[];heads=[]
    assert any(q%2 for q in w)
    for t in range(1,22):
        w,g=robust(w);lengths.append(len(w))
        assert any(q%2 for q in w)
        if g:growth.append(t);heads.append(w[:2])
    assert lengths==[20,19,18,17,17,16,15,14,14,13,12,11,11,10,9,9,8,8,7,6,5,5]
    assert growth==[4,8,12,15,17,21]
    assert heads==[x for x,t in C]
    assert w==(1,5,8,7,4)
    S=macro({w},(1,4),4);assert len(S)==9
    assert not macro(S,(1,10),4)
    for n,path,z in [
      (15630260230973663768856301739238570099400,A,104728421433659931666955713006632322481750),
      (113440370540,B,11330090001009340),
      (1360824981928870220,C,1143022620399983017211440),
      (11701933864413002418902605782715157640,D,1139625314400928028545930719015314417040),
      (102168091944037791942913750,C+A*5,10459547281262148654578412611828558450)]:
        assert literal(n,path)==z
    print("PASS scalar relations, universal 21-clock prefix certificate, exact failed reentry and five literal paths")

if __name__=="__main__":run()
