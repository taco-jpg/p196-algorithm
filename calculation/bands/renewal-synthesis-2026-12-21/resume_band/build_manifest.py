#!/usr/bin/env python3
"""Summarize completed records without converting unknown to unsatisfiable."""
import collections,hashlib,json
from pathlib import Path
import pysat

HERE=Path(__file__).resolve().parent

def main():
    runs=[];total=collections.Counter()
    specs=[('case69','interface_extend.py',69,300),('case1961','interface_extend.py',1961,300),
           ('case3824_v2','interface_extend_v2.py',3824,120),('case9669_v2','interface_extend_v2.py',9669,120)]
    for name,script,case,seconds in specs:
        d=json.loads((HERE/(name+'.json')).read_text())
        events=[json.loads(s) for s in (HERE/(name+'.jsonl')).read_text().splitlines()]
        counts=collections.Counter(e['status'] for e in events)
        assert all(counts[k]==v for k,v in d['counts'].items())
        widths=collections.Counter(e['width'] for e in events);total.update(counts)
        runs.append({'name':name,'kind':'incremental_band_closure','command':f'python3 {script} --case {case} --max-width 60 --conflicts 1000 --seconds {seconds} --all-phases --output {name}.json',
                     'status':d['status'],'case':case,'prefix_width':d['prefix_width'],'period':48,'query_count':len(events),
                     'counts':dict(counts),'width_query_counts':dict(sorted(widths.items())),
                     'conflicts_per_query':1000,'wall_budget_seconds':seconds,'elapsed_seconds':d['elapsed_seconds'],
                     'max_variables':max(e['variables'] for e in events),'max_clauses':max(e['clauses'] for e in events),
                     'result_file':name+'.json','raw_cells':name+'.jsonl'})
    for name in ['path_birth48','path_birth48_lookahead','path_birth48_checkpoint','path_positive_control','path_positive_control_lookahead']:
        path=HERE/(name+'.json')
        if not path.exists():continue
        d=json.loads(path.read_text())
        command=f"python3 run_interface_path.py --beam {d['beam']} --depth {d['depth_limit']} --per-node {d['per_node_samples']} --seconds {d['seconds_budget']} --seed {d['seed']}"
        if d['control']:command+=' --control'
        if d.get('lookahead'):command+=' --lookahead'
        command+=f' --output {name}.json'
        run={'name':name,'kind':'temporal_interface_path_sample','command':command,
             'control':d['control'],'status':d['result']['status'],'period':d['period'],
             'budget':{'beam':d['beam'],'depth':d['depth_limit'],'per_node_samples':d['per_node_samples'],'seconds':d['seconds_budget']},
             'result':{k:v for k,v in d['result'].items() if k!='columns'},'result_file':path.name,'raw_events':name+'.jsonl'}
        if 'finite_prefix' in d:
            p=d['finite_prefix'];run['finite_prefix']={'case':p['id'],'added_width':p['added_width'],'width':len(p['rows'][0]),'phases':len(p['rows']),'validation':p['literal_validation']}
        runs.append(run)
    for name,script in [('positive_control','interface_extend.py'),('positive_control_v2','interface_extend_v2.py')]:
        d=json.loads((HERE/(name+'.json')).read_text());assert d['control']
        runs.append({'name':name,'kind':'known_B34_reconstruction_control','command':f'python3 {script} --control --max-width 4 --conflicts 10000 --seconds 60 --output {name}.json','status':d['status'],'counts':d['counts'],'elapsed_seconds':d['elapsed_seconds'],'result_file':name+'.json','raw_cells':name+'.jsonl'})
    free=json.loads((HERE/'free_terminal_case69_w24.json').read_text())
    runs.append({'name':'free_terminal_case69_w24','kind':'free_terminal_strip','command':'python3 free_terminal.py --case 69 --width 24 --conflicts 20000 --output free_terminal_case69_w24.json','result':free,'result_file':'free_terminal_case69_w24.json'})
    total['SAT']+=0
    source_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(HERE.iterdir()) if p.suffix in ['.py','.cpp']}
    retained=[p.name for p in sorted(HERE.iterdir()) if p.suffix in ['.py','.cpp','.md','.json','.jsonl','.txt'] and p.name!='completed_runs.json']
    out={'date':'2026-12-21','source_commit':'9959500fc224934d808725feff52f5175b6bdf1d','pysat_version':pysat.__version__,
         'status':'NO_COMPLETE_DECIMAL_WITNESS','novel_band_target_cell_total':dict(total),
         'additional_free_terminal_unknowns':int(free['status'].startswith('UNKNOWN')),
         'controls_excluded_from_target_totals':True,'runs':runs,'publication_source_sha256':source_hashes,
         'retained_artifacts':retained,'omit_from_publication':['*.console.log','*.bin','interface_path','__pycache__/'],
         'scope':'All UNSAT outcomes are finite fixed-prefix solver cells. Unknowns and failed samples imply no nonexistence theorem. The saved temporal prefix is not a complete physical decimal orbit.'}
    (HERE/'completed_runs.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'target_counts':dict(total),'runs':len(runs),'retained_artifacts':len(retained)}))

if __name__=='__main__':main()
