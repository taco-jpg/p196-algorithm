"""Once-only residual5 prefix discovery from the checked fifth<=2 restriction."""
from pathlib import Path
import argparse,ast,hashlib,json,os,re,resource,time
W=Path('/workspace/scratch/d64b00a14a2d')
R=Path('/workspace/scratch/p196_d64b_recovery_20261223')
HERE=Path(__file__).resolve().parent
HELPER=W/'carry_invariant/prefix_certificate_search.py'
FRAMES=Path('/workspace/scratch/3bf3583add39/p196_work/P196/N76WidthFourExclusion/WidthFourFrames.lean')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save_new(p,value):
    with p.open('xb') as f:
        f.write((json.dumps(value,indent=2,sort_keys=True)+'\n').encode());f.flush();os.fsync(f.fileno())
    d=os.open(p.parent,os.O_RDONLY);os.fsync(d);os.close(d)
def log(f,value):
    f.write((json.dumps(value,sort_keys=True)+'\n').encode());f.flush();os.fsync(f.fileno())
def run(source_sha,config_sha):
    assert sha(__file__)==source_sha and sha(HERE/'config.json')==config_sha
    assert not (HERE/'intent.json').exists() and not (HERE/'result.json').exists(),'No replay of an earlier attempt'
    cfg=json.loads((HERE/'config.json').read_bytes())
    assert cfg['status']=='PREPARED_NOT_EXECUTED'
    for b in cfg['bindings']:assert sha(b['path'])==b['sha256'],b['path']
    audit=json.loads((HERE/'dedup.json').read_bytes())
    assert audit['status']=='NO_PRIOR_EXACT_SEED_FOUND' and not audit['matches'] and not audit['unreadable']
    assert audit['seeds']==[[17,4,13,5,w] for w in range(3)]
    known=json.loads(Path(cfg['known_families']).read_bytes())
    for b in known['bindings']:assert sha(b['path'])==b['sha256']
    families={n:{int(t):[tuple(p) for p in rows] for t,rows in table.items()} for n,table in known['families'].items()}
    prior_rows={t:set() for t in range(77)}
    for tables in families.values():
        for t,rows in tables.items():prior_rows[t].update(rows)
    for rec in cfg['unfinished_families']:
        d=json.loads(Path(rec['path']).read_bytes())
        for t,rows in enumerate(d['states']):prior_rows[t].update(map(tuple,rows))
    cache={};cache_sources={}
    for rec in cfg['journals']:
        pending={};completed=0
        for line in Path(rec['path']).read_text().splitlines():
            row=json.loads(line);status=row['status']
            if status not in ('INTENT','COMPLETED','FRESH_FOUR_CELL_INTENT','FRESH_FOUR_CELL_COMPLETED'):continue
            key=(row['key'][0],tuple(row['key'][1]),row['key'][2])
            if status in ('INTENT','FRESH_FOUR_CELL_INTENT'):
                assert key not in pending;pending[key]=row
            else:
                assert key in pending and pending.pop(key)['sequence']==row['sequence']
                completed+=1
                if key in cache:assert cache[key]['result']==row['result']
                else:cache[key]=row;cache_sources[key]=rec['sha256']
        assert not pending and completed==rec['completed'],rec['path']
    parsed=ast.parse(HELPER.read_text())
    funcs=[n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name in ('norm','step')]
    assert [n.name for n in funcs]==['norm','step']
    env={};exec(compile(ast.Module(body=funcs,type_ignores=[]),str(HELPER),'exec'),env)
    step=env['step']
    frames=[{k:json.loads(v) for k,v in re.findall(r'(\w+) := (\[[^\]]*\]|true|false|\d+)',line)} for line in FRAMES.read_text().splitlines() if line.strip().startswith('{ lowIn :=')]
    assert len(frames)==76
    resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    resource.setrlimit(resource.RLIMIT_CPU,(120,120))
    intent={'schema':'p196-residual174135-once-prefix-intent-v1','status':'STARTED_ONCE','initials':audit['seeds'],'source_sha256':source_sha,'config_sha256':config_sha,'dedup_sha256':sha(HERE/'dedup.json'),'completed_transition_cache_size':len(cache),'original_queries':0,'CSP_constructors':0,'Lean_launches':0,'live_cut_enabled':False,'new_transition_intent_fsynced_before_evaluation':True,'wall_limit_seconds':45,'state_limit':4096}
    save_new(HERE/'intent.json',intent)
    current=set(map(tuple,audit['seeds']));states=[audit['seeds']];phase_records=[];joins=[]
    fresh=0;reused=0;status='REQUESTED_EDGES_SURVIVE';started=time.monotonic()
    with (HERE/'transition_journal.jsonl').open('xb') as out:
        for phase in range(76):
            incoming=[list(p) for p in sorted(current)];remaining=set();local_joins=[]
            for p in sorted(current):
                hit=None
                for name,tables in families.items():
                    for q in tables.get(phase,[]):
                        if p[:len(q)]==q:
                            hit={'status':'SAVED_CHECKED_FAMILY_JOIN_REQUIRES_LEAN_COMPOSITION','phase':phase,'prefix':list(p),'name':name,'saved_prefix':list(q)};break
                    if hit:break
                if hit:log(out,hit);joins.append(hit);local_joins.append(hit)
                else:remaining.add(p)
            phase_records.append({'phase':phase,'incoming':incoming,'remaining':[list(p) for p in sorted(remaining)],'saved_family_joins':local_joins})
            if not remaining:status='EMPTY_RESIDUAL_AFTER_SAVED_FAMILY_JOINS';break
            if time.monotonic()-started>45:status='WALL_LIMIT_NO_EXCLUSION';break
            missing=[list(p) for p in remaining if p in prior_rows[phase] and any((phase,p,b) not in cache for b in (0,1))]
            if missing:
                status='PRIOR_PARTIAL_ROW_REUSE_REQUIRED';log(out,{'status':status,'phase':phase,'rows':missing});break
            following=set();short=False
            for p in sorted(remaining):
                for carry in (0,1):
                    key=(phase,p,carry)
                    if key in cache:
                        row=cache[key];encoded=row['result'];reused+=1
                        log(out,{'status':'REUSED_KNOWN_COMPLETED_TRANSITION','key':[phase,list(p),carry],'old_sequence':row['sequence'],'old_journal_sha256':cache_sources[key],'result':encoded})
                    else:
                        log(out,{'status':'INTENT','sequence':fresh+1,'key':[phase,list(p),carry]})
                        value=step(frames[phase],p,carry);fresh+=1
                        encoded={'kind':'TOO_SHORT'} if value is None else ({'kind':'REJECTED'} if value is False else {'kind':'PREFIX','prefix':list(value)})
                        row={'status':'COMPLETED','sequence':fresh,'key':[phase,list(p),carry],'result':encoded}
                        log(out,row);cache[key]=row;cache_sources[key]='CURRENT_JOURNAL'
                    if encoded['kind']=='TOO_SHORT':short=True
                    elif encoded['kind']=='PREFIX':following.add(tuple(encoded['prefix']))
                    else:assert encoded['kind']=='REJECTED'
            if short:status='PREFIX_TOO_SHORT';break
            current=following;states.append([list(p) for p in sorted(current)])
            save_new(HERE/('phase_%02d.json'%(phase+1)),{'completed_edges':phase+1,'family':states[-1],'new_transition_evaluations':fresh,'reused_completed_transitions':reused,'saved_join_count':len(joins),'formal_exclusion':False})
            if not current:status='EMPTY_NECESSARY_PREFIX_FAMILY';break
            if len(current)>4096:status='STATE_LIMIT_NO_EXCLUSION';break
    result={**intent,'status':status,'states':states,'counts':list(map(len,states)),'phase_records':phase_records,'saved_family_joins':joins,'completed_edges':len(states)-1,'new_transition_evaluations':fresh,'reused_completed_transitions':reused,'elapsed_seconds':time.monotonic()-started,'transition_journal_sha256':sha(HERE/'transition_journal.jsonl'),'formal_status':'DISCOVERY_ONLY_ACTUAL_TAIL_LEAN_CHAIN_AND_OFFICIAL_REPLAY_REQUIRED'}
    save_new(HERE/'result.json',result)
    print(json.dumps({k:v for k,v in result.items() if k not in ('states','phase_records','saved_family_joins')},indent=2))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--source-sha',required=True);p.add_argument('--config-sha',required=True);a=p.parse_args();run(a.source_sha,a.config_sha)
