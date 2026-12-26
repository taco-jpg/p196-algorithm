#!/usr/bin/env python3
"""Portable verifier for the independently audited four-step pump certificates.
Adapted from the separate reviewer arithmetic audit, without the search graph.
The all-width conclusion uses finite carry-cycle closure, not sampled widths."""
import json
from pathlib import Path

D=Path(__file__).resolve().parent
CERT=json.loads(((Path(__file__).resolve().parent / 'four_step_bridges.json')).read_text())
PS={int(k):v for k,v in CERT['product_states'].items()}
TS={int(k):v for k,v in CERT['transducer_states'].items()}

def require(ok,detail):
    if not ok:raise RuntimeError(detail)

for key, state in TS.items():
    require(len(state)==4,('physical state arity',key))
    require(all(isinstance(x,int) for x in state),('physical state types',key))
    require(0<=state[0]<16 and 0<=state[1]<16 and 0<=state[2]<=9 and 0<=state[3]<=9,('physical state bounds',key,state))
for key, state in PS.items():
    require(len(state)==10,('product state arity',key))
    require(state[0] in TS and state[1] in TS,('product physical references',key))
    require(all(0<=x<=9 for x in state[2:6]) and 0<=state[6]<8 and isinstance(state[7],bool) and 0<=state[8]<9 and 0<=state[9]<9,('product state bounds',key,state))

def column(st,p,high_inner):
    require(isinstance(p,int) and 0<=p<=18 and 0<=high_inner<16,('column input bounds',p,high_inner))
    lows=[(st[0]>>t)&1 for t in range(4)]
    highs=[(st[1]>>t)&1 for t in range(4)]
    inward=[(high_inner>>t)&1 for t in range(4)]
    previous_high=[st[2],None,st[3],None]
    value=p;outs=[];pairs=[];lags=[]
    for t in range(4):
        lo=value+lows[t];hi=value+inward[t]
        require(hi//10==highs[t],('high carry',st,p,high_inner,t))
        outs.append(lo//10)
        pair=(lo%10,previous_high[t] if t%2==0 else hi%10)
        pairs.append(pair);value=sum(pair)
        if t%2==0:lags.append(hi%10)
    return (sum(v<<i for i,v in enumerate(outs)),high_inner,*lags),(p,tuple(pairs))

def verify_column(a,b,label):
    st,got=column(TS[a],label[0],TS[b][1])
    require(tuple(st)==tuple(TS[b]) and got==label,('column',a,b,label,st,got))

def normalize(values,carry):
    out=[]
    for v in values:
        carry,d=divmod(v+carry,10);out.append(d)
    return out,carry

def cap(j):
    L,H,lag0,lag2=TS[j]
    require((L&1)==(H&1),('source empty midpoint',j))
    one,c=normalize([2*lag0],(L>>1)&1)
    require(c==((H>>1)&1),('age1 midpoint',j))
    two,c=normalize([2*one[0]],(L>>2)&1)
    require(c==((H>>2)&1),('age2 midpoint',j))
    pair=[two[0],lag2]
    final,c=normalize([sum(pair),sum(pair)],(L>>3)&1)
    require(c==((H>>3)&1),('age3 midpoint',j))
    return tuple(pair+final)

def verify_initial(s):
    a,b,u3,v3,u4,v4,pal,bad,r3,r4=s
    require(a==0 and tuple(TS[0])==(0,5,1,1),('root',s))
    require(cap(b)==(u3,v3,u4,v4),('cap',s))
    require((pal,bad,r3,r4)==(4*int(u3!=v3),False,v3%9,v4%9),('init memory',s))

def verify_product(e):
    i,j,ll,rr=e;ll=(ll[0],tuple(map(tuple,ll[1])));rr=(rr[0],tuple(map(tuple,rr[1])))
    s,t=PS[i],PS[j]
    a,b,u3,v3,u4,v4,pal,bad,r3,r4=s
    aa,bb,*_=t
    verify_column(a,aa,ll);verify_column(bb,b,rr)
    require(ll[0]+rr[0]==18,('source anti',e))
    require(ll[1][3]==(9-v4,9-u4),('endpoint anti',e))
    mismatch=pal
    for age in range(3):
        if ll[1][age][0]!=ll[1][age][1] or rr[1][age][0]!=rr[1][age][1]:mismatch|=1<<age
    want=(aa,bb,*rr[1][2],*rr[1][3],mismatch,bad or ll[1][2]!=(9-v3,9-u3),(r3+ll[1][2][1]+rr[1][2][1])%9,(r4+ll[1][3][1]+rr[1][3][1])%9)
    require(tuple(t)==want,('product memory',e,t,want))

def finish(s):
    a,b,u3,v3,u4,v4,pal,bad,r3,r4=s
    try:st,label=column(TS[a],9,TS[b][1])
    except RuntimeError:return None
    if tuple(st)!=tuple(TS[b]):return None
    pairs=label[1]
    if pairs[3]!=(9-v4,9-u4):return None
    for age in range(3):pal|=int(pairs[age][0]!=pairs[age][1])<<age
    if pal!=7 or not (bad or pairs[2]!=(9-v3,9-u3) or (r3+pairs[2][1])%9!=1):return None
    if (r4+pairs[3][1])%9!=1:return None
    return label

def output_head(path,mid,initial):
    labels=[e[2] for e in path]+[mid]+[e[3] for e in path[::-1]]
    return ''.join(str(label[1][3][1]) for label in labels)+str(initial[5])

def direct(path,mid):
    labels=[e[2] for e in path]+[mid]+[e[3] for e in path[::-1]]
    r=[label[0]-9 for label in labels];h=len(r)
    require(all(r[i]==-r[-1-i] for i in range(h)),('r anti',h))
    a=[max(x,0) for x in r];a[h//2]=(8-sum(a))%9
    q=10**h-sum(x*10**i for i,x in enumerate(a))
    require(0<q<10**h and len(str(q))==h and q%9==2,('guard',h,q))
    n=(10**h-1)*q;orbit=[n];clock=[]
    for _ in range(4):
        oldlen=len(str(n));n+=int(str(n)[::-1]);clock.append(len(str(n))-oldlen);orbit.append(n)
    require(clock==[1,0,1,0] and all(str(n)!=str(n)[::-1] for n in orbit),('physical orbit',h))
    Q,rem=divmod(n,10**(h+1)-1)
    require(rem==0 and 0<Q<10**(h+1) and Q%9==2,('target guard',h))
    return h,q,Q

results=[]
for d in CERT['families']:
    name='family_h'+str(d['base_h']);prefix=d['prefix'];cycle=d['cycle'];tail=d['tail']
    verify_initial(d['initial_state'])
    for edge in prefix+cycle+tail:verify_product(edge)
    for seq in [prefix,cycle,tail]:
        require(all(seq[k][1]==seq[k+1][0] for k in range(len(seq)-1)),('path order',name))
    require(prefix[-1][1]==cycle[0][0]==cycle[-1][1],('cycle closes',name))
    require(tuple(PS[prefix[0][0]])==tuple(d['initial_state']),('prefix initial',name))
    require(all(e[2][1][3][1]==9 and e[3][1][3][1]==9 for e in cycle),('uniform output-nine pump',name))
    accepted=[]
    for j in range(len(cycle)):
        node=cycle[j][0];mid=finish(PS[node])
        if mid is None:continue
        path=prefix+cycle[:j]
        h=2*len(path)+1;head=output_head(path,mid,d['initial_state'])
        expected='70'+'9'*(h-2)+'3' if d['base_h']==9 else '220'+'9'*(h-4)+'87'
        require(head==expected,('base output language',name,j,h,head,expected))
        # Both places where a full cycle inserts new high-half digits lie
        # inside the displayed run of nines, including its endpoints.
        fixed_prefix=2 if d['base_h']==9 else 3
        fixed_suffix=1 if d['base_h']==9 else 2
        insertion_cuts=(len(prefix),len(head)-len(prefix)-1)
        require(all(fixed_prefix<=cut<=len(head)-fixed_suffix for cut in insertion_cuts),
                ('output insertion positions',name,j,insertion_cuts))
        # Fresh pumped ordinary integers, independent of graph transducer implementation.
        h2,q,Q=direct(prefix+cycle*2+cycle[:j],mid)
        target=71*10**(h2-1)-6 if d['base_h']==9 else 221*10**(h2-2)-12
        require(Q==target,('numeric formula',name,j,h2,Q,target))
        accepted.append({'offset_edges':j,'h':h,'product_node':node,'head':head,'checked_pumped_h':h2})
    require(len(accepted)==2 and accepted[1]['offset_edges']*2==len(cycle),('half-cycle acceptance',name,accepted))
    results.append({'certificate':name,'base_h':d['base_h'],'period_h':len(cycle),'edge_checks':len(prefix+cycle+tail),'accepted_positions':accepted,'all_cycle_high_digits':9})

# Finite proof checks above imply arbitrary pumping; numeric cases are controls only.
print(json.dumps(results,indent=2))
