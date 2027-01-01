"""Exact paired-digit transfer counts for two genuine width crossings.

Paper soundness argument: full physical digit/carry equations, outer leading
condition, all safety flags, and exact terminal middle strings. The count is
over raw inputs (not carry traces or quotient aliases), because the complete
actual carry trace and calendar are unique for each accepted input.

Not a Lean kernel proof. No existence witness.
"""
from collections import defaultdict
from functools import lru_cache

def split_count(q, first):
    return max(0,min(9,q)-max(1 if first else 0,q-9)+1)

def count_calendar(L, calendar, stats=False):
    """Count L-digit n safe at time 0 and all clocks, exact actual calendar."""
    assert L>=2 and all(g in (0,1) for g in calendar)
    calendar=tuple(calendar)
    T=len(calendar)
    m=L//2
    # Low incoming, high outgoing, delayed high output on G, safety bits.
    init=((0,)*T,calendar,calendar,0)

    @lru_cache(None)
    def edges(state,first):
        A,B,H,flags=state
        out=defaultdict(int)
        for q in range(1 if first else 0,19):
            count=split_count(q,first)
            eq=int(q%2==0 and (not first or q>0))
            if count==0:
                continue
            opts=[(flags|1,count-eq),(flags,eq)] if not flags&1 else [(flags,count)]
            # Orientation affects only phase-zero safety; output depends on q.
            def traverse(t,q,na,nb,nh,f):
                if t==T:
                    yield (tuple(na),tuple(nb),tuple(nh),f)
                    return
                z=q+A[t]
                l,a=z%10,z//10
                for b in (0,1):
                    z2=q+b
                    if z2//10!=B[t]:
                        continue
                    h=z2%10
                    r=H[t] if calendar[t] else h
                    if first and r==0:
                        continue
                    yield from traverse(t+1,l+r,na+[a],nb+[b],
                        nh+[h if calendar[t] else 0],
                        f|((1<<(t+1)) if l!=r else 0))
            for f,weight in opts:
                if weight:
                    for target in traverse(0,q,[],[],[],f):
                        out[target]+=weight
        return tuple(out.items())

    def terminal(state):
        A,B,H,flags=state
        total=0
        # Exact centre of the original input, not a free virtual end.
        for mid0 in (((),) if L%2==0 else tuple((d,) for d in range(10))):
            mid=mid0
            if not(flags&1) and mid==mid[::-1]:
                continue
            for t,g in enumerate(calendar):
                c=A[t]
                digits=[]
                for i,d in enumerate(mid):
                    v=d+mid[-1-i]+c
                    digits.append(v%10)
                    c=v//10
                if c!=B[t]:
                    break
                if g:
                    digits.append(H[t])
                mid=tuple(digits)
                if not(flags&(1<<(t+1))) and mid==mid[::-1]:
                    break
            else:
                total+=1
        return total

    states={init:1}
    for i in range(m):
        new=defaultdict(int)
        for state,w in states.items():
            for target,v in edges(state,i==0):
                new[target]+=w*v
        states=new
        if stats:
            print('pair',i+1,len(states),flush=True)
    return sum(w*terminal(s) for s,w in states.items())

def brute(L,cal):
    total=0
    for n in range(10**(L-1),10**L):
        s=str(n)
        if s==s[::-1]:
            continue
        for g in cal:
            y=n+int(s[::-1])
            t=str(y)
            if len(t)!=len(s)+g or t==t[::-1]:
                break
            n,s=y,t
        else:
            total+=1
    return total

def incoming_count(L):
    """Raw input count for safe G F^j G, 0<=j<=4; calendars disjoint."""
    return sum(count_calendar(L,(1,)+(0,)*j+(1,)) for j in range(5))

if __name__=='__main__':
    for L in range(2,6):
        for j in range(5):
            cal=(1,)+(0,)*j+(1,)
            x=count_calendar(L,cal)
            y=brute(L,cal)
            print(L,j,x,y,flush=True)
            assert x==y
    expected={
        6:[53380,111412,94558,46522,7452],
        8:[5386560,12028552,11846220,6710632,1255952],
        10:[539143150,1279158388,1348947332,804927668,177045282],
    }
    for L,expect in expected.items():
        vals=[count_calendar(L,(1,)+(0,)*j+(1,)) for j in range(5)]
        assert vals==expect
        print('symbolic',L,vals,sum(vals),flush=True)
