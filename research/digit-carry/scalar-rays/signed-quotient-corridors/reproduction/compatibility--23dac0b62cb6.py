from collections import defaultdict,deque
from pathlib import Path
import json

def load(m):
    A=defaultdict(lambda:defaultdict(set)); I=defaultdict(set); T=defaultdict(set)
    for line in Path(f'live{m}.txt').read_text().splitlines():
        typ,*vals=line.split(); v=list(map(int,vals))
        if typ=='start':a,b,i=v;I[a,b].add(i)
        elif typ=='term':i,a,b=v;T[i].add((a,b))
        elif typ=='arc':i,j,x,y=v;A[i][x].add(j)
    return A,I,T
D={m:load(m) for m in range(7)}
def sig(m,x):
    if m==2:return 9 if x==9 else x+10 if x<9 else x-10
    if m==5:return 18 if x==18 else 9*(x//9)+2*(x%9)%9
    raise ValueError(m)
results=[]
for a,b,c in [(2342,2620,2895),(3937,4347,1587)]:
    for m in [2,5]:
        for n in [0,1,2,3,4,6]:
            A,I,T=D[m];B,J,U=D[n]
            Q=deque((i,j) for i in I[a,b] for j in J[b,c]); seen=set(Q); prev={z:None for z in Q}; nedge=0;terms=set(); word=None
            while Q:
                i,j=Q.popleft()
                for z,w in T.get(i,()):
                    for v,t in U.get(j,()):
                        if w==v:
                            terms.add((z,w,t))
                            if word is None:
                                word=[];p=(i,j)
                                while prev[p] is not None:p,x=prev[p];word.append(x)
                                word.reverse()
                for x,ls in A.get(i,{}).items():
                    rs=B.get(j,{}).get(sig(m,x),())
                    for p in ls:
                        for q in rs:
                            nedge+=1; z=(p,q)
                            if z not in seen:seen.add(z);Q.append(z);prev[z]=((i,j),x)
            rec={'path':[a,b,c],'modes':[m,n],'states':len(seen),'arcs':nedge,'terminal_triples':len(terms),'shortest_word':word}
            print(rec,flush=True);results.append(rec)
Path('compatibility.json').write_text(json.dumps(results,indent=2)+'\n')
