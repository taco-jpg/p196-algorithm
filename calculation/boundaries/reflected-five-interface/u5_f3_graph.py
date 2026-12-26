#!/usr/bin/env python3
"""One exact U5 third-column graph and complete width-three target check.

The fixed F1 stream and F2 phase domains are input certificates, not recomputed.
Dead-end pruning supplies only a necessary cyclic core. Every deletion retains
a direction and strict rank certificate over the full original edge relation.
Exact width-three checks fix one global bulk cut and close after 124 phases.
No mathematical exclusion is claimed until the companion Lean proof passes.
"""
import argparse
from collections import deque
import hashlib
import json
from pathlib import Path

from u5_cut_interfaces import derive

HERE=Path(__file__).resolve().parent
U5=HERE if (HERE/'target.json').exists() else HERE.parent/'u5_candidate'
EXPECTED_F2='81301d9cfd3d927d3bd5db6b16eb3d36fc42900087924300d9278dcd4c905fdd'


def local(first,clock,t,second,third,inner_high):
    """Ordinary three-coefficient low/high carry arithmetic."""
    u=first[t];growth=clock[t]
    c1=u//10;c2=(second+c1)//10;c3=(third+c2)//10
    d3=inner_high;d2=(third+d3)//10;d1=(second+d2)//10
    if (u+d1)//10!=growth:
        return None
    lo=[u%10,(second+c1)%10,(third+c2)%10]
    hi=[(u+d1)%10,(second+d2)%10,(third+d3)%10]
    partner=[1,hi[0],hi[1]] if growth else hi
    daughter=[a+b for a,b in zip(lo,partner)]
    if daughter[0]!=first[(t+1)%len(first)]:
        return None
    assert all(0<=v<=18 for v in daughter)
    return dict(daughter=daughter[1:],low=[0,c1,c2,c3],
                high=[growth,d1,d2,d3],high_digits=hi)


def prune(edges):
    """Delete in/out dead ends; rank zero is reserved for survivors."""
    n=len(edges)
    outgoing=[sorted({entry[0] for entry in row}) for row in edges]
    incoming=[[] for _ in range(n)]
    for source,row in enumerate(outgoing):
        for target in row:incoming[target].append(source)
    in_degree=list(map(len,incoming));out_degree=list(map(len,outgoing))
    alive=[True]*n;queued=[False]*n;queue=deque()
    rank=[0]*n;direction=['survivor']*n;order=[]
    def enqueue(node):
        if alive[node] and not queued[node] and (not in_degree[node] or not out_degree[node]):
            queued[node]=True;queue.append(node)
    for node in range(n):enqueue(node)
    while queue:
        node=queue.popleft()
        assert alive[node] and (not in_degree[node] or not out_degree[node])
        direction[node]='out' if not out_degree[node] else 'in'
        order.append(node);rank[node]=len(order);alive[node]=False
        for target in outgoing[node]:
            if alive[target]:in_degree[target]-=1;enqueue(target)
        for source in incoming[node]:
            if alive[source]:out_degree[source]-=1;enqueue(source)
    for source,row in enumerate(outgoing):
        for target in row:
            if direction[source]=='out':assert 0<rank[target]<rank[source]
            if direction[target]=='in':assert 0<rank[source]<rank[target]
    assert all((rank[node]==0)==alive[node] for node in range(n))
    return dict(rank=rank,direction=direction,removal_order=order,
                survivors=[node for node in range(n) if alive[node]],
                removed=len(order),survivor_count=sum(alive),
                rank_certificate_replayed=True)


def exact_width_three(target,cuts,first,clock,nodes,edges):
    T=len(first);guards=set(target['exterior_guard_phases'])
    starts=[i for i,node in enumerate(nodes) if node[0]==0]
    checks=[];candidates=[]
    for cut,port in enumerate(cuts['interfaces']):
        restricted=[]
        for source,(t,second,third) in enumerate(nodes):
            admissible=[]
            for destination,d3 in edges[source]:
                carry=local(first,clock,t,second,third,d3)
                assert carry is not None
                if d3!=port['high'][t] or carry['low'][-1]!=port['low'][t]:continue
                if clock[t] and carry['high_digits'][-1]!=port['lag'][t]:continue
                if t in guards and max(first[t],second,third)<10:continue
                admissible.append([destination,d3])
            assert len(admissible)<=1
            restricted.append(admissible)
        core=prune(restricted);returns=[];closed=[]
        for seed in starts:
            node=seed;path=[];incoming=[];blocked=None
            for phase in range(T):
                assert nodes[node][0]==phase
                if not restricted[node]:blocked=phase;break
                path.append(node);node,d3=restricted[node][0];incoming.append(d3)
            is_closed=blocked is None and node==seed
            returns.append(dict(seed=seed,blocked_phase=blocked,
                                final_node=node if blocked is None else None,
                                closed=is_closed))
            if is_closed:
                closed.append(seed)
                rows=[];low=[];high=[]
                for phase,(source,d3) in enumerate(zip(path,incoming)):
                    t,second,third=nodes[source];assert t==phase
                    carry=local(first,clock,t,second,third,d3)
                    rows.append([first[t],second,third]);low.append(carry['low']);high.append(carry['high'])
                model=dict(status='sat',period=T,width=3,clock=target['clock'],
                           selected_cut=cut,rows=rows,low=low,high=high,
                           required_exterior_guards=sorted(guards),
                           origin='Exact deterministic width-three graph; full replay and Lean compilation still required.')
                candidates.append(model)
        checks.append(dict(cut=cut,edges=restricted,pruning=core,
                           phase_zero_returns=returns,closed_seeds=closed,
                           candidate_count=len(closed)))
    return checks,candidates


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--target',type=Path,default=U5/'target.json')
    ap.add_argument('--f2',type=Path,default=HERE/'u5_f2_dp.json')
    ap.add_argument('--out',type=Path,default=HERE/'u5_f3_graph.json')
    args=ap.parse_args()
    raw=args.f2.read_bytes();assert hashlib.sha256(raw).hexdigest()==EXPECTED_F2
    f2=json.loads(raw);target=json.loads(args.target.read_text())
    assert hashlib.sha256(args.target.read_bytes()).hexdigest()==f2['target_sha256']
    first=f2['first'];clock=f2['clock'];T=f2['period']
    assert T==124 and clock==list(map(int,target['clock']))
    nodes=[[t,second,third] for t in range(T)
           for second in f2['domain_values'][t] for third in range(19)]
    assert len(nodes)==6916
    lookup={tuple(node):i for i,node in enumerate(nodes)}
    edges=[]
    for t,second,third in nodes:
        row=[]
        for d3 in (0,1):
            carry=local(first,clock,t,second,third,d3)
            if carry is None:continue
            daughter=tuple([(t+1)%T]+carry['daughter'])
            if daughter in lookup:row.append([lookup[daughter],d3])
        edges.append(row)
    core=prune(edges)
    survivors_by_phase=[[] for _ in range(T)]
    for node in core['survivors']:
        t,second,third=nodes[node];survivors_by_phase[t].append([second,third])
    cuts=derive(target)
    checks,candidates=exact_width_three(target,cuts,first,clock,nodes,edges)
    out=dict(status='FINITE_GRAPH_COMPUTED_NOT_LEAN_CERTIFIED',period=T,
             first=first,clock=clock,f2_domains=f2['domains'],nodes=nodes,edges=edges,
             pruning=core,survivors_by_phase=survivors_by_phase,
             width_three_checks=checks,complete_candidate_count=len(candidates),
             f2_sha256=EXPECTED_F2,target_sha256=f2['target_sha256'],
             source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             interfaces_sha256=hashlib.sha256(json.dumps(cuts,sort_keys=True).encode()).hexdigest(),
             scope='Necessary third-column core for the exact 124-period/F2 premises and exact width-three tests for five global cuts. Pruning survivors need not lie on a 124-step cycle. No exclusion theorem before Lean.')
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    candidate_records=[]
    if candidates:
        from u5_multicut_sat import pad_to_original
        from extract_u5 import emit
        for index,model in enumerate(candidates):
            prefix=args.out.with_name(args.out.stem+f'.candidate{index}')
            raw_path=Path(str(prefix)+'.raw.json')
            raw_path.write_text(json.dumps(model,indent=2)+'\n')
            padded=pad_to_original(model,target,cuts['interfaces'])
            lean,certificate=emit(padded,target,f'DecimalU5WidthThreeCandidate{index}')
            lean_path=Path(str(prefix)+'.lean');lean_path.write_text(lean)
            padded['lean_status']=certificate;padded['lean_source']=str(lean_path)
            model_path=Path(str(prefix)+'.json');model_path.write_text(json.dumps(padded,indent=2)+'\n')
            candidate_records.append(dict(cut=model['selected_cut'],raw=str(raw_path),
                                          model=str(model_path),lean=str(lean_path)))
    out['candidate_artifacts']=candidate_records
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status=out['status'],nodes=len(nodes),
                          edge_choices=sum(map(len,edges)),removed=core['removed'],
                          survivors=core['survivor_count'],
                          minimum_phase_survivors=min(map(len,survivors_by_phase)),
                          maximum_phase_survivors=max(map(len,survivors_by_phase)),
                          width_three=[dict(cut=c['cut'],survivors=c['pruning']['survivor_count'],
                                            closed_seeds=c['closed_seeds']) for c in checks],
                          candidates=candidate_records)),flush=True)


if __name__=='__main__':main()
