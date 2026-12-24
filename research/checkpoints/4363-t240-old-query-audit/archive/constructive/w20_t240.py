"""P196-specific T240 constant-reserve return synthesis.

Uses the existing repository decimal moving-junction equations unchanged.
A SAT model is only a candidate until full arithmetic and Lean verification.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

REPO = Path('/workspace/scratch/e912646a08eb/p196-algorithm')
SOURCE = REPO / 'calculation/renewal_synthesis_20261221/resume_certificate'
sys.path.insert(0, str(SOURCE))
from moving_scalar_seam import build, charge_gate, check_local, check_rooted_model
import z3

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--width', type=int, default=24)
    ap.add_argument('--seconds', type=int, default=240)
    ap.add_argument('--offset', type=int, default=0)
    ap.add_argument('--scalar', type=int, default=8)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    fixture = json.loads((SOURCE/'w20_scalar_fixture.json').read_text())
    base, left, right, clock, period = 10, fixture['left_rows'][0], [a.scalar], [1,0], 240
    mask = [int((j-a.offset)%4 == 0) for j in range(4)]
    started = time.monotonic()
    S,X,C,H,LB,RB,q = build(base,left,right,clock,mask,period,a.width,a.seconds)
    outpath = Path(a.out)
    smtpath = outpath.with_suffix('.smt2')
    smtbytes = S.to_smt2().encode()
    smtpath.write_bytes(smtbytes)
    built = time.monotonic()
    print(json.dumps({'stage':'built','width':a.width,'period':period,'scalar':a.scalar,'mask':mask,'build_seconds':built-started}),flush=True)
    answer = S.check()
    elapsed = time.monotonic()-built
    shift, low, off = 0, 0, 0
    for t in range(period):
        off += clock[t%2] - 2*mask[t%4]
        low = min(low,off)
    data = dict(base=10,period=period,width=a.width,clock=clock,mask=mask,left_word=left,
                right_word=right,left_shift=q[-1],left_tile_gain=q[-1]//20,scalar_gain=off,
                minimum_scalar_length=1-low,status=str(answer),seconds=elapsed,build_seconds=built-started,
                charge_gate=charge_gate(base,left,right,clock,mask,period),
                formula_sha256=hashlib.sha256(smtbytes).hexdigest(),
                source_sha256=hashlib.sha256((SOURCE/'moving_scalar_seam.py').read_bytes()).hexdigest(),
                scope='T240 constant scalar reserve, fixed width, prescribed mask; no outcome implies decimal existence without complete Lean proof.')
    if answer == z3.sat:
        M=S.model()
        data['junction']=[[M.eval(v).as_long() for v in row] for row in X]
        data['low_carries']=[[int(z3.is_true(M.eval(v))) for v in row] for row in C]
        data['high_carries']=[[int(z3.is_true(M.eval(v))) for v in row] for row in H]
        data['local_verified']=check_local(data)
        data['rooted_arithmetic_checks']=check_rooted_model(data,fixture)
    elif answer == z3.unknown:
        data['reason']=S.reason_unknown()
    outpath.write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({k:v for k,v in data.items() if k not in ('junction','low_carries','high_carries')}),flush=True)

if __name__=='__main__':main()
