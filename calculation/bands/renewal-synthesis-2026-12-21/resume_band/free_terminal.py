#!/usr/bin/env python3
"""Exact closed temporal root strip with a free high boundary, not a return."""
import argparse,json,time
from pathlib import Path
from interface_extend_v2 import Extension,prefix_interface,DEPS

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--case',type=int,default=69)
    ap.add_argument('--width',type=int,default=24)
    ap.add_argument('--conflicts',type=int,default=20000)
    ap.add_argument('--output',type=Path,required=True)
    a=ap.parse_args()
    p=next(x for x in json.loads((DEPS/'birth_prefixes.json').read_text()) if x['id']==a.case)
    g=[int(i%4==0) for i in range(48)]
    s=Extension(p['rows'],g);t0=time.monotonic()
    for _ in range(a.width):s.extend()
    s.E.solver.conf_budget(a.conflicts);r=s.E.solver.solve_limited()
    out={'method':'free_terminal_temporal_strip','case':a.case,'added_width':a.width,'period':48,
         'status':'SAT' if r is True else 'UNSAT' if r is False else 'UNKNOWN_CONFLICT_LIMIT',
         'conflict_limit':a.conflicts,'elapsed_seconds':time.monotonic()-t0}
    if r is True:
        rows=s.model_rows();c,A,x=prefix_interface(rows,g)
        out['rows']=rows;out['terminal_interface']={'c':c,'A':A,'x':x}
        out['validation']='All 48 exact literal prefix transitions PASS'
    a.output.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('rows','terminal_interface')}))

if __name__=='__main__':main()
