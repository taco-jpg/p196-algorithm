from collections import Counter,defaultdict
from itertools import combinations
def step(n):return n+int(str(n)[::-1])
def fold(n):
    s=str(n)
    return ''.join(chr(97+int(s[i])+int(s[-i-1])) for i in range(len(s)//2))+('A' if len(s)%2==0 else chr(66+int(s[len(s)//2])))
def value(w):
    p=[ord(c)-97 for c in w[:-1]]
    n=0
    for x in p+([] if w[-1]=='A' else [2*(ord(w[-1])-66)])+p[::-1]:n=n*10+x
    return n
def badchain(w,h):
    for d in range(h+1):
        n=value(w);s=str(n)
        if s==s[::-1]:return d
        w=fold(n)
    return None
def orbit(T):
    v=196
    for t in range(T):
        yield t,fold(v)
        v=step(v)
if __name__=='__main__':
    winners={}
    for t,u in orbit(200):
        w=u[:-1]
        for r in range(5):
            groups=defaultdict(list)
            for i in range(len(w)-r+1):groups[w[i:i+r]].append(i)
            for pts in groups.values():
                for i,j,k in combinations(pts,3):
                    z=w[:i]+w[j:k]+w[i:j]+w[k:]+u[-1]
                    if z==u or z[0]=='a':continue
                    d=badchain(z,20)
                    if d is not None:
                        cost=len(w)+d
                        if r not in winners or cost<winners[r][0]:
                            winners[r]=(cost,t,d,u,z,i,j,k)
                            print(r,winners[r],flush=True)
