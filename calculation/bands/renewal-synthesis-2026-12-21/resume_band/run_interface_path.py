#!/usr/bin/env python3
"""Build exact interface inputs, run bounded C++ sampling, validate any path.

The seeded path sampler is incomplete even when its frontier becomes empty.
Only its literal finite paths are constructive outputs. No Lychrel conclusion.
"""
from __future__ import annotations
import argparse,json,subprocess,time
from pathlib import Path
import interface_extend as I

HERE=Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--cases',default='69,1961,3824,9669,12874,14772')
    ap.add_argument('--beam',type=int,default=300)
    ap.add_argument('--depth',type=int,default=120)
    ap.add_argument('--per-node',type=int,default=128)
    ap.add_argument('--seconds',type=float,default=90)
    ap.add_argument('--seed',type=int,default=1961221)
    ap.add_argument('--control',action='store_true')
    ap.add_argument('--lookahead',action='store_true',help='Retain only states with at least one exact next column')
    ap.add_argument('--output',type=Path,required=True)
    a=ap.parse_args()
    if a.control:
        known=json.loads((I.DEPS/'control_w9.json').read_text())['exterior_rows']
        sources=[{'id':-1,'rows':[row[:30] for row in known]}]
        clock=[int(t%4==0) for t in range(12)]
        V=[5,18,4,8,1,15,4,0,5]
        ts=[{'base_V':V,'base_C':None,'tau':0,'V':V,'rotation':0,'background':I.bandsat.background(V,clock,10)}]
    else:
        ids=set(map(int,a.cases.split(',')))
        sources=[x for x in json.loads((I.DEPS/'birth_prefixes.json').read_text()) if x['id'] in ids]
        assert len(sources)==len(ids)
        clock=[int(t%4==0) for t in range(48)]
        ts=I.targets(clock,True)
    N=len(clock);lines=[f'{N} {len(sources)} {len(ts)}',' '.join(map(str,clock))]
    for source in sources:
        c,A,x=I.prefix_interface(source['rows'],clock)
        lines.append(str(source['id']))
        lines.extend(' '.join(map(str,v)) for v in [c,x,A])
    for target in ts:
        _,As,Bs,_,Hs=target['background'];r=target['rotation'];s=len(target['V'])
        c=[As[t][r] for t in range(N)];b=[Bs[t][r] for t in range(N)]
        h=[Hs[t][(r-1)%s] for t in range(N)]
        lines.extend(' '.join(map(str,v)) for v in [c,b,h])
    a.output.parent.mkdir(parents=True,exist_ok=True)
    inp=a.output.with_suffix('.input.txt');inp.write_text('\n'.join(lines)+'\n')
    binary=a.output.with_suffix('.bin').resolve()
    subprocess.run(['g++','-O3','-std=c++17',str(HERE/'interface_path.cpp'),'-o',str(binary)],check=True)
    cmd=[str(binary),str(inp),str(a.beam),str(a.depth),str(a.per_node),str(a.seconds),str(a.seed),str(int(a.lookahead))]
    start=time.monotonic()
    with a.output.with_suffix('.jsonl').open('w') as log:
        proc=subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True)
        last=None;events=0;finite_prefix=None
        assert proc.stdout is not None
        for line in proc.stdout:
            log.write(line);log.flush();print(line.strip(),flush=True)
            last=json.loads(line);events+=1
            if last.get('status')=='FINITE_TEMPORAL_PREFIX':finite_prefix=last
        code=proc.wait()
    assert code==0,code
    result={'control':a.control,'lookahead':a.lookahead,'method':'exact_temporal_column_path_sampler',
            'seed':a.seed,'beam':a.beam,'depth_limit':a.depth,'per_node_samples':a.per_node,
            'seconds_budget':a.seconds,'cases':[x['id'] for x in sources],
            'period':N,'event_count':events,'result':last,'elapsed_seconds':time.monotonic()-start,
            'scope':'Incomplete positive-only path sample; a failed search makes no exclusion claim.'}
    if last and last.get('status')=='CANDIDATE_INTERFACE_PATH':
        source=next(x for x in sources if x['id']==last['source'])
        rows=[source['rows'][t]+[col[t] for col in last['columns']] for t in range(N)]
        target=ts[last['target']]
        root=I.validate(rows,target,clock)
        result['candidate']={k:v for k,v in target.items() if k!='background'}
        result['candidate'].update({'root_rows':root,'clock':clock,'independent_literal_check':'PASS'})
        if a.control:assert root==known
    if finite_prefix is not None:
        source=next(x for x in sources if x['id']==finite_prefix['source'])
        rows=[source['rows'][t]+[col[t] for col in finite_prefix['columns']] for t in range(N)]
        c,A,x=I.prefix_interface(rows,clock)
        result['finite_prefix']={'id':finite_prefix['source'],'rows':rows,
                                'added_width':finite_prefix['depth'],
                                'literal_validation':'PASS at every temporal phase',
                                'terminal_interface':{'c':c,'A':A,'x':x}}
    a.output.write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':main()
