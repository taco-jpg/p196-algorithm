#!/usr/bin/env python3
"""Specialize prior length/mod9 gates to the rooted W20/scalar family."""
import json
from pathlib import Path

from moving_scalar_seam import balanced_mask, charge_gate

HERE=Path(__file__).resolve().parent


def ledger():
    f=json.loads((HERE/'w20_scalar_fixture.json').read_text())
    assert sum(f['left_rows'][0])==180
    candidates=[]
    for r in range(1,14):
        for e in range(1,12*r//40+1):
            growth=12*r-40*e
            if growth>0 and growth%9==0:
                candidates.append(dict(r=r,period=24*r,left_tile_gain=e,scalar_gain=growth))
    assert candidates==[dict(r=13,period=312,left_tile_gain=3,scalar_gain=36)]
    gates=[]
    for T,Q in ((96,20),(240,60),(312,60),(792,180)):
        mask=[(t+1)*Q//T-t*Q//T for t in range(T)]
        gate=charge_gate(10,f['left_rows'][0],[8],[1,0],mask,T)
        gates.append(dict(period=T,left_shift=Q,scalar_gain=T//2-2*Q,**gate))
    fixed=charge_gate(10,f['left_rows'][0],[8],[1,0],balanced_mask(),312)
    assert fixed['necessary_pass']
    return dict(baseline=f['baseline'],prior_art=['reports/digit-carry/modular-charges/two-counter-slow-cycle-charge-condition.md','reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md','reports/digit-carry/modular-charges/period-three-kink-crystal-mod-nine-obstruction.md'],
                scope='Necessary arithmetic only; specialization of prior charge and length bookkeeping.',
                period_equation='T=24*r',length_equation='40*e+delta_L=12*r',
                charge_equation='delta_L=0 mod9; equivalently e=3*r mod9',
                first_both_positive=candidates[0],checks=gates,prescribed_mask_gate=fixed)


if __name__=='__main__':
    out=ledger()
    (HERE/'ledger.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))
