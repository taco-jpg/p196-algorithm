#!/usr/bin/env python3
"""Exact U5 F2 finite certificate data; no F1 re-enumeration or orbit claim."""
import argparse,hashlib,json
from pathlib import Path
HERE=Path(__file__).resolve().parent
U5=HERE.parent/'u5_candidate'
def members(mask):return [x for x in range(19) if mask>>x&1]
def transition(first,clock,t,x,d2):
    T=len(first);u=first[t];g=clock[t];d1=(x+d2)//10
    if (u+d1)//10!=g:return None
    if first[(t+1)%T]!=u%10+(1 if g else (u+d1)%10):return None
    y=(x+u//10)%10+((u+d1)%10 if g else (x+d2)%10)
    assert 0<=y<=18
    return y
def replay(first,second,inner,clock):
    for t in range(len(first)):
        source=[first[t],second[t]];lo=[];c=0
        for x in source:lo.append((x+c)%10);c=(x+c)//10
        hi=[];c=inner[t]
        for x in source[::-1]:hi.append((x+c)%10);c=(x+c)//10
        assert c==clock[t]
        hi=hi[::-1];partner=[1,hi[0]] if clock[t] else hi
        assert [lo[i]+partner[i] for i in range(2)]==[first[(t+1)%len(first)],second[(t+1)%len(first)]]
    return True
def compute(first,clock):
    T=len(first);assert len(clock)==T and all(1<=u<=18 for u in first)
    edges=[];choices=[]
    for t in range(T):
        row=[];options=[]
        for x in range(19):
            local=[]
            for d2 in (0,1):
                y=transition(first,clock,t,x,d2)
                if y is not None:local.append([y,d2])
            row.append(sum(1<<y for y in {entry[0] for entry in local}));options.append(local)
        edges.append(row);choices.append(options)
    forward=[];backward=[];closed=[];domains=[0]*T
    for seed in range(19):
        f=[1<<seed]
        for t in range(T):
            mask=0
            for x in members(f[-1]):mask|=edges[t][x]
            f.append(mask)
        b=[0]*(T+1);b[T]=1<<seed
        for t in reversed(range(T)):b[t]=sum(1<<x for x in range(19) if edges[t][x]&b[t+1])
        forward.append(f);backward.append(b)
        if f[T]>>seed&1:
            closed.append(seed)
            for t in range(T):domains[t]|=f[t]&b[t]
    witnesses=[]
    for seed in closed:
        x=seed;values=[];inner=[]
        for t in range(T):
            values.append(x);viable=[e for e in choices[t][x] if backward[seed][t+1]>>e[0]&1]
            assert viable
            x,d2=min(viable);inner.append(d2)
        assert x==seed and replay(first,values,inner,clock)
        witnesses.append(dict(seed=seed,second=values,inner_high=inner,integer_replay=True))
    return dict(period=T,first=first,clock=clock,edges=edges,carry_choices=choices,forward=forward,backward=backward,closed_seeds=closed,domains=domains,domain_values=[members(m) for m in domains],witnesses=witnesses,status='FINITE_DP_COMPUTED_NOT_LEAN_CERTIFIED',scope='Exact second-column cycles after the fixed first stream; no bulk target or infinite orbit asserted.')
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--target',type=Path,default=U5/'target.json');ap.add_argument('--first',type=Path,default=U5/'root_first_column.json');ap.add_argument('--out',type=Path,default=HERE/'u5_f2_dp.json');a=ap.parse_args()
    target=json.loads(a.target.read_text());first=json.loads(a.first.read_text())['coefficients'];out=compute(first,list(map(int,target['clock'])))
    out.update(target_sha256=hashlib.sha256(a.target.read_bytes()).hexdigest(),first_input_sha256=hashlib.sha256(a.first.read_bytes()).hexdigest(),source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    a.out.write_text(json.dumps(out,indent=2)+'\n');sizes=[len(v) for v in out['domain_values']]
    print(json.dumps(dict(status=out['status'],closed_seeds=out['closed_seeds'],min_domain_size=min(sizes),max_domain_size=max(sizes),singleton_phases=[t for t,n in enumerate(sizes) if n==1],all_singleton=all(n==1 for n in sizes),witnesses=len(out['witnesses']))))
if __name__=='__main__':main()
