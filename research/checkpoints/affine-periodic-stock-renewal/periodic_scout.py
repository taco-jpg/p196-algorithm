"""Search the exact affine multi-period quotient, NOT ordinary finite trajectories.
A repeated normalized marked state is passed to the complete infinite-counter
feasibility decision. Unfound cycles and width/horizon exits are inconclusive.
"""
from periodic_stock import *
from collections import Counter
import sys,json
A=(1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2)
C=lambda x:tuple(18-v for v in x)
B=C(A)[::-1];X=B+(18,)+C(A);Y=C(X)

def scout(mode,trial_count,H,maxw,birth,newperiod=0):
    import periodic_stock
    periodic_stock.NEW_PERIOD=newperiod
    rng=Random(1962027+mode);counts=Counter();why=Counter();best=0;memo=set()
    def run(s,desc):
        nonlocal best
        seen={};edges=[];path=[];G=0;counts['seeds']+=1
        for t in range(H+1):
            if bad(s.q,s.c):counts['bad']+=1;break
            if len(s.q)>maxw:counts['width exit']+=1;break
            if s in seen:
                k=seen[s];counts['quotient cycles']+=1
                cert,err=decide_cycle(s,edges[k:]);why[str(err)]+=1
                print('CYCLE',desc,'period',t-k,'width',len(s.q),'markers',s.marks,'result',cert,'failure',err,flush=True)
                if cert is not None:
                    packet={'q':s.q,'center':s.c,'markers':s.marks,'padding':cert,'period':t-k,'birth':birth}
                    with open('WITNESS.json','w') as f:json.dump(packet,f)
                    print('CANDIDATE ALL-TIME WITNESS',packet,flush=True);return True
                break
            if s in memo:counts['memo exit']+=1;break
            if t==H:counts['horizon exit']+=1;break
            seen[s]=t;path.append(s);counts['edges']+=1
            e=edge(s,birth);edges.append(e);G+=e.growth
            counts['merges']+=len(e.dest)-len(set(e.dest));counts['births']+=len(e.delta)-len(set(e.dest))
            counts['period reductions']+=sum(s.marks[i][2]>e.state.marks[j][2] for i,j in enumerate(e.dest))
            counts['negative offsets']+=sum(v<0 for v in e.delta)
            s=e.state
        counts['maximum G along one path']=max(counts['maximum G along one path'],G)
        best=max(best,len(path))
        # Memoization only for exact small states, including actual centers and mark intervals.
        if len(memo)<200000:memo.update(x for x in path if len(x.q)<=70)
        return False
    for tr in range(trial_count):
        if mode==0:
            # Short complementary-reflected interior, independently varying both periods.
            def motif():
                if rng.randrange(3):
                    v=tuple(rng.randrange(19) for _ in range(rng.randrange(1,5)));a,b=rng.choice([(0,1),(1,0),(1,2),(2,1),(0,3),(3,0)])
                    w=v+(9,)*a+C(v)[::-1]+(9,)*b
                else:w=tuple(rng.randrange(19) for _ in range(rng.randrange(1,9)))
                return w[:primitive(w)]
            hd=(rng.randrange(1,19),)+tuple(rng.randrange(19) for _ in range(rng.randrange(5)))
            tl=tuple(rng.randrange(19) for _ in range(rng.randrange(6)))
            p1=motif();p2=motif();guard=tuple(rng.randrange(19) for _ in range(rng.randrange(5)))
            s,_=make([hd,(p1,3),guard,(p2,3),tl],rng.choice([-1]+list(range(0,19,2))),birth)
            desc=(tr,p1,p2)
        else:
            # Exact A/B exterior and two independently pumped alternating island words.
            a,b=rng.choice([(0,1),(1,0),(1,2),(2,1),(3,0),(0,3),(2,3),(3,2)])
            c,d=rng.choice([(0,1),(1,0),(1,2),(2,1),(3,0),(0,3),(2,3),(3,2)])
            p1=X+(9,)*a+Y+(9,)*b;p2=X+(9,)*c+Y+(9,)*d
            u,z,k,gap=(rng.choice([1,2,4,7,15,40]) for _ in range(4))
            # Some intervening stocks are finite and some automatically marked.
            parts=[A,(9,)*u,(p1,3),(9,)*gap,(p2,3),X+(9,)*a+Y,(9,)*z,B,(18,)*k]
            s,_=make(parts,18,birth);desc=(tr,a,b,c,d,u,z,k,gap)
        if run(s,desc):break
        if (tr+1)%max(1,trial_count//5)==0:print('progress',mode,tr+1,dict(counts),'maxpath',best,'memo',len(memo),flush=True)
    print('FINAL',mode,dict(counts),'cycle_failures',dict(why),'maxpath',best,'memo',len(memo),flush=True)

if __name__=='__main__':scout(*map(int,sys.argv[1:]))
