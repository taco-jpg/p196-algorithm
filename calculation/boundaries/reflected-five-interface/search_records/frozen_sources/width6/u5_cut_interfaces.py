#!/usr/bin/env python3
"""Derive all five cuts of the already supplied periodic U5 bulk table.

This is finite data preparation. The companion Lean finite check and any
complete candidate's existing MEdge certificate remain the proof gates.
"""
import argparse
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
DEFAULT_TARGET=(HERE/'target.json') if (HERE/'target.json').exists() else (HERE.parent/'u5_candidate'/'target.json')


def derive(target):
    T=target['period'];frames=target['rows'];w=target['spatial_period']
    assert w==5 and len(frames)==T
    interfaces=[]
    for cut in range(w):
        low=[];high=[];lag=[]
        for row in frames:
            k=(row['axis']+1-cut)%w
            low.append(row['carries'][cut])
            high.append(row['carries'][k])
            lag.append(row['normalized'][k] if row['gamma'] else None)
        interfaces.append(dict(cut=cut,low=low,high=high,lag=lag,
                               padding_columns=list(range(cut,w)) if cut else []))
    for key in ('low','high','lag'):
        assert interfaces[0][key]==target[key]
    edge_checks=0
    for t,row in enumerate(frames):
        for cut in range(w):
            source=interfaces[cut];dest=interfaces[(cut+1)%w]
            coefficient=row['bulk'][cut]
            low_sum=coefficient+source['low'][t]
            high_sum=coefficient+dest['high'][t]
            assert low_sum//10==dest['low'][t]
            assert high_sum//10==source['high'][t]
            partner=source['lag'][t] if row['gamma'] else high_sum%10
            assert frames[(t+1)%T]['bulk'][cut]==low_sum%10+partner
            if row['gamma']:assert dest['lag'][t]==high_sum%10
            edge_checks+=1
    return dict(status='FINITE_INTERFACE_DATA',period=T,spatial_period=w,
                clock=target['clock'],interfaces=interfaces,
                checked_column_edges=edge_checks,
                required_exterior_guards=target['exterior_guard_phases'],
                scope='Five cuts of the existing conditional U5 bulk; no rooted orbit asserted.')


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--target',type=Path,default=DEFAULT_TARGET)
    parser.add_argument('--out',default='u5_cut_interfaces.json')
    args=parser.parse_args()
    out=derive(json.loads(Path(args.target).read_text()))
    Path(args.out).write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:out[k] for k in ('status','period','spatial_period','checked_column_edges')}))


if __name__=='__main__':main()
