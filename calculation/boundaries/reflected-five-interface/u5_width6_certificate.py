#!/usr/bin/env python3
"""Extract a finite certificate for the existing U5 width-six solver verdict.

This is not a new SAT or exterior search. The already proved phase-80 prefix
is fixed to [9,9,9]. All 19^3 suffixes at each of the five fixed bulk cuts are
followed deterministically for at most one 124-phase period. Only the original
physical endpoint equations, positivity, and nongrowth guards reject a seed.
Failure ranks and original-seed survivor masks are retained for Lean checking.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

HERE=Path(__file__).resolve().parent
U5=HERE if (HERE/'u5_table.py').exists() else HERE.parent/'u5_candidate'
sys.path.insert(0,str(U5))
from u5_table import normalize
from u5_cut_interfaces import derive

START_PHASE=80
SEEDS=19**3
MAX_PHASES=124
EXPECTED_F3='44f2852c3e839fa35f1293fb8345b7fbc8e66f9a24f23323ea19678c6c3cdf2c'


def initial(seed):
    assert 0<=seed<SEEDS
    return [9,9,9,seed%19,(seed//19)%19,seed//(19*19)]


def physical_step(row,phase,target,port):
    assert len(row)==6 and all(0<=v<=18 for v in row)
    if not row[0]>0:return None,'root_positivity'
    low,lc=normalize(row,0)
    reverse_high,hc=normalize(row[::-1],port['high'][phase])
    high=reverse_high[::-1]
    growth=int(target['clock'][phase])
    if lc[-1]!=port['low'][phase]:return None,'low_endpoint'
    if hc[-1]!=growth:return None,'true_overflow'
    if growth and high[-1]!=port['lag'][phase]:return None,'growth_lag'
    if target['rows'][phase]['needs_exterior_guard'] and max(row)<10:
        return None,'nongrowth_guard'
    partner=[1]+high[:-1] if growth else high
    daughter=[a+b for a,b in zip(low,partner)]
    assert all(0<=v<=18 for v in daughter)
    return daughter,None


def mask_hex(seeds):
    mask=0
    for seed in seeds:mask|=1<<seed
    return hex(mask)


def extract(target,cuts):
    records=[]
    for cut,port in enumerate(cuts['interfaces']):
        live={seed:initial(seed) for seed in range(SEEDS)}
        failure_rank=[0]*SEEDS;failure_reason=[None]*SEEDS
        masks=[mask_hex(live)];counts=[len(live)];phase_records=[]
        for offset in range(MAX_PHASES):
            phase=(START_PHASE+offset)%target['period']
            following={};reasons={}
            for seed,row in live.items():
                daughter,reason=physical_step(row,phase,target,port)
                if reason is None:following[seed]=daughter
                else:
                    failure_rank[seed]=offset+1;failure_reason[seed]=reason
                    reasons[reason]=reasons.get(reason,0)+1
            phase_records.append(dict(phase=phase,horizon=offset+1,
                                      entrants=len(live),survivors=len(following),
                                      rejection_reasons=reasons))
            live=following;masks.append(mask_hex(live));counts.append(len(live))
            if not live:break
        returned=[];return_mismatch=[]
        if live:
            assert len(phase_records)==MAX_PHASES
            for seed,row in live.items():
                if row==initial(seed):returned.append(seed)
                else:return_mismatch.append(seed)
        records.append(dict(cut=cut,seeds=SEEDS,seed_encoding='a+19*b+361*c; initial row [9,9,9,a,b,c]',
                            start_phase=START_PHASE,steps_checked=len(phase_records),
                            all_physically_rejected=not live,
                            shortest_rejection_horizon=len(phase_records) if not live else None,
                            counts=counts,survivor_masks_hex=masks,
                            failure_rank=failure_rank,failure_reason=failure_reason,
                            phases=phase_records,
                            surviving_terminal_rows=[[seed,row] for seed,row in live.items()],
                            cyclic_return_seeds=returned,cyclic_return_mismatch=return_mismatch))
    return records


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--target',type=Path,default=U5/'target.json')
    ap.add_argument('--f3',type=Path,default=HERE/'u5_f3_graph.json')
    ap.add_argument('--out',type=Path,default=HERE/'u5_width6_certificate.json')
    args=ap.parse_args()
    f3raw=args.f3.read_bytes();assert hashlib.sha256(f3raw).hexdigest()==EXPECTED_F3
    f3=json.loads(f3raw);target=json.loads(args.target.read_text())
    assert target['period']==MAX_PHASES and len(target['clock'])==MAX_PHASES
    assert hashlib.sha256(args.target.read_bytes()).hexdigest()==f3['target_sha256']
    assert f3['first'][START_PHASE]==9 and f3['survivors_by_phase'][START_PHASE]==[[9,9]]
    cuts=derive(target);start=time.monotonic();records=extract(target,cuts)
    elapsed=time.monotonic()-start
    all_rejected=all(r['all_physically_rejected'] for r in records)
    out=dict(status='FINITE_VERDICT_CERTIFICATE_EXTRACTED_NOT_LEAN_CHECKED',
             scope='Exact width6 and exact124-phase U5 table, five fixed global cuts. Initial phase80 prefix follows the F3 theorem. No broader-width or lifted-period claim.',
             start_phase=START_PHASE,max_phases=MAX_PHASES,total_seeds=5*SEEDS,
             all_physically_rejected=all_rejected,
             shortest_common_horizon=max(r['shortest_rejection_horizon'] for r in records) if all_rejected else None,
             records=records,seconds=elapsed,f3_sha256=EXPECTED_F3,
             target_sha256=f3['target_sha256'],
             source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             normalization_source_sha256=hashlib.sha256((U5/'u5_table.py').read_bytes()).hexdigest(),
             interfaces_sha256=hashlib.sha256(json.dumps(cuts,sort_keys=True).encode()).hexdigest())
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(dict(status=out['status'],seconds=elapsed,total_seeds=out['total_seeds'],
                          shortest_common_horizon=out['shortest_common_horizon'],
                          cuts=[dict(cut=r['cut'],horizon=r['shortest_rejection_horizon'],
                                     counts=r['counts'],remaining=len(r['surviving_terminal_rows']),
                                     cyclic_returns=r['cyclic_return_seeds']) for r in records])),flush=True)


if __name__=='__main__':main()
