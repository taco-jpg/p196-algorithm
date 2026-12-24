#!/usr/bin/env python3
"""Independent whole-integer audit of the saved seven-phase width6 certificate.

Does not import the certificate generator, its normalization helper, or the
cut-derivation helper. No SAT, graph search, or additional exterior width is run.
"""
import argparse
import hashlib
import json
from pathlib import Path

POWERS=[10**i for i in range(7)]


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def initial(seed):
    quotient,a=divmod(seed,19);c,b=divmod(quotient,19)
    assert 0<=a<19 and 0<=b<19 and 0<=c<19
    return [9,9,9,a,b,c]


def ports_from_bulk(target):
    ports=[{'low':[],'high':[],'lag':[]} for _ in range(5)]
    for frame in target['rows']:
        bulk=frame['bulk'];value=sum(x*POWERS[i] for i,x in enumerate(bulk))
        incoming=[c for c in (0,1) if (value+c)//POWERS[5]==c]
        assert len(incoming)==1
        carry=incoming[0]
        carries=[(sum(bulk[i]*POWERS[i] for i in range(k))+carry)//POWERS[k]
                 for k in range(6)]
        assert carries==frame['carries']
        for cut in range(5):
            reflected=(frame['axis']+1-cut)%5
            ports[cut]['low'].append(carries[cut])
            ports[cut]['high'].append(carries[reflected])
            ports[cut]['lag'].append(((value+carry)//POWERS[reflected])%10 if frame['gamma'] else None)
    return ports


def step(row,phase,target,port,guards=True):
    assert len(row)==6 and all(type(x)is int and 0<=x<=18 for x in row)
    low_value=sum(row[i]*POWERS[i] for i in range(6))
    high_value=sum(row[i]*POWERS[5-i] for i in range(6))+port['high'][phase]
    growth=int(target['clock'][phase])
    problems=[]
    if row[0]==0:problems.append('root_positivity')
    if low_value//POWERS[6]!=port['low'][phase]:problems.append('low_endpoint')
    if high_value//POWERS[6]!=growth:problems.append('true_overflow')
    if growth and high_value%10!=port['lag'][phase]:problems.append('growth_lag')
    if guards and phase in target['exterior_guard_phases'] and max(row)<10:
        problems.append('nongrowth_guard')
    if problems:return None,problems[0]
    low_digits=[(low_value//POWERS[i])%10 for i in range(6)]
    high_digits=[(high_value//POWERS[5-i])%10 for i in range(6)]
    partner=[1]+high_digits[:5] if growth else high_digits
    daughter=[low_digits[i]+partner[i] for i in range(6)]
    assert all(0<=x<=18 for x in daughter)
    return daughter,None


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--frontier-dir',type=Path,default=Path(__file__).resolve().parents[1])
    ap.add_argument('--out-dir',type=Path)
    args=ap.parse_args();frontier=args.frontier_dir.resolve();outdir=args.out_dir or Path(__file__).resolve().parent
    target_dir=frontier if (frontier/'target.json').exists() else frontier.parent/'u5_candidate'
    target_path=target_dir/'target.json';data_path=frontier/'u5_width6_certificate.json'
    source_path=frontier/'u5_width6_certificate.py';f3_path=frontier/'u5_f3_graph.json'
    cut_path=frontier/'u5_cut_interfaces.json'
    target=json.loads(target_path.read_text());data=json.loads(data_path.read_text())
    f3=json.loads(f3_path.read_text());saved_cuts=json.loads(cut_path.read_text())
    assert data['target_sha256']==digest(target_path)
    assert data['source_sha256']==digest(source_path)
    assert data['f3_sha256']==digest(f3_path)
    assert data['normalization_source_sha256']==digest(target_dir/'u5_table.py')
    assert data['interfaces_sha256']==hashlib.sha256(json.dumps(saved_cuts,sort_keys=True).encode()).hexdigest()
    assert data['start_phase']==80 and data['max_phases']==124 and data['total_seeds']==34295
    assert f3['first'][80]==9 and f3['survivors_by_phase'][80]==[[9,9]]
    assert target['exterior_guard_phases']==[r['phase'] for r in target['rows'] if r['needs_exterior_guard']]
    ports=ports_from_bulk(target)
    for cut,port in enumerate(ports):
        for key in ('low','high','lag'):assert port[key]==saved_cuts['interfaces'][cut][key]
    for key in ('low','high','lag'):assert ports[0][key]==target[key]

    results=[];compact=[];seed_checks=0;physical_steps=0;rank_checks=0
    for cut,record in enumerate(data['records']):
        assert record['cut']==cut and record['seeds']==6859 and record['start_phase']==80
        horizon=record['steps_checked'];assert 1<=horizon<=7
        masks=[0]*(horizon+1);reason_counts=[{} for _ in range(horizon)]
        first=[];max_rank=0
        for seed in range(6859):
            row=initial(seed);masks[0]|=1<<seed;rank=0;reason=None
            for offset in range(horizon):
                phase=(80+offset)%124;following,reason=step(row,phase,target,ports[cut]);physical_steps+=1
                if reason is not None:
                    rank=offset+1;reason_counts[offset][reason]=reason_counts[offset].get(reason,0)+1;break
                row=following;masks[offset+1]|=1<<seed
                if offset==0:first.append({'seed':seed,'row_phase81':row})
            assert rank>0,(cut,seed,'survived saved horizon')
            assert record['failure_rank'][seed]==rank and record['failure_reason'][seed]==reason
            max_rank=max(max_rank,rank);rank_checks+=1;seed_checks+=1
        assert masks==[int(x,16) for x in record['survivor_masks_hex']]
        assert [m.bit_count() for m in masks]==record['counts']
        assert max_rank==record['shortest_rejection_horizon']==horizon
        for offset,phase_record in enumerate(record['phases']):
            assert phase_record['phase']==80+offset and phase_record['horizon']==offset+1
            assert phase_record['entrants']==masks[offset].bit_count()
            assert phase_record['survivors']==masks[offset+1].bit_count()
            assert phase_record['rejection_reasons']==reason_counts[offset]
        assert not record['surviving_terminal_rows'] and not record['cyclic_return_seeds']
        assert len(first)<=181

        no_guard_counts=[6859]+[0]*7;no_guard_survivors=[];witness=None
        for item in first:
            seed=item['seed'];row=initial(seed);history=[row]
            for offset in range(7):
                following,reason=step(row,80+offset,target,ports[cut],guards=False)
                if reason is not None:break
                no_guard_counts[offset+1]+=1;row=following;history.append(row)
            else:
                no_guard_survivors.append(seed)
                assert max(history[3])<10,'Saved rejection could not depend on guard83.'
                if witness is None:witness={'seed':seed,'rows_phase80_through87':history,'row83_max':max(history[3])}
        compact.append({'cut':cut,'phase':80,'initial_prefix':[9,9,9],
                        'seed_encoding':'a+19*b+361*c','survivors_after_first_step':first})
        results.append({'cut':cut,'horizon':horizon,'counts':record['counts'],
                        'first_step_survivors':len(first),'without_guard_counts_through7':no_guard_counts,
                        'without_guard_surviving_seeds_after7':no_guard_survivors,
                        'guard83_dependence_witness':witness})
    assert seed_checks==rank_checks==34295
    assert data['shortest_common_horizon']==max(x['horizon'] for x in results)==7
    compact_path=outdir/'width6_first_survivors.json'
    compact_path.write_text(json.dumps({'status':'AUDITED_FINITE_SEED_FILTER_NOT_YET_LEAN_CHECKED',
                                      'data_sha256':digest(data_path),'cuts':compact},indent=2)+'\n')
    receipt={'result':'PASS','scope':'Independent whole-integer replay of the saved literal seven-phase width6 certificate; no SAT, graph, or wider exterior query. Lean gate remains separate.',
             'sources':{'generator_sha256':digest(source_path),'data_sha256':digest(data_path),
                        'f3_sha256':digest(f3_path),'target_sha256':digest(target_path),
                        'audit_script_sha256':digest(Path(__file__))},
             'seed_ranks_checked':rank_checks,'physical_steps_checked':physical_steps,
             'bulk_phase_port_checks':124*5,'compact_survivors_sha256':digest(compact_path),
             'all_guards_in_literal_horizon':[83],
             'guard_free_all_rejected_through7':all(not r['without_guard_surviving_seeds_after7'] for r in results),
             'cuts':results,'raw_status_preserved':data['status'],'official_lean_gate':'Pending; not replaced by this audit.'}
    (outdir/'width6_audit_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'result':'PASS','seed_ranks_checked':rank_checks,'physical_steps_checked':physical_steps,
                      'compact_survivors':str(compact_path),'guard_free_all_rejected_through7':receipt['guard_free_all_rejected_through7'],
                      'cuts':[{'cut':r['cut'],'horizon':r['horizon'],'first_survivors':r['first_step_survivors'],
                               'without_guard_after7':len(r['without_guard_surviving_seeds_after7']),
                               'witness_seed':None if r['guard83_dependence_witness'] is None else r['guard83_dependence_witness']['seed']} for r in results]}),flush=True)


if __name__=='__main__':main()
