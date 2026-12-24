"""Once-only journaled whole1741318 necessary-prefix discovery.
Prepared only until explicitly invoked. No original CSP import or query.
"""
from pathlib import Path
import argparse, ast, hashlib, json, os, re, resource, time
ROOT=Path('/workspace/scratch/d64b00a14a2d')
HERE=Path(__file__).resolve().parent
HELPER=ROOT/'carry_invariant/prefix_certificate_search.py'
FRAMES=Path('/workspace/scratch/3bf3583add39/p196_work/P196/N76WidthFourExclusion/WidthFourFrames.lean')
OLD_JOURNAL=ROOT/'carry_invariant/prefix1741314_remaining/transition_journal.jsonl'
OLD_TRIPLE=ROOT/'carry_invariant/pair174_cursor2541_prefix_probe/prefix3.json'
INITIAL=[17,4,13,18]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def new_json(p,v):
    b=(json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    fd=os.open(p.parent,os.O_RDONLY);os.fsync(fd);os.close(fd)
def log(f,v):
    f.write((json.dumps(v,sort_keys=True)+'\n').encode());f.flush();os.fsync(f.fileno())
def run(expected_source):
    assert sha(__file__)==expected_source
    assert sha(HERE/'dedup.json')=='3594016cd83c8a3616617d523d7dee82c285fab1156a08e7493cb4d09ed5186e'
    assert sha(HERE/'known_families.json')=='ae03da3b9969b654f0b561ea9647d0f84b6c04171e04a082bcc3060908228a53'
    assert sha(HELPER)=='4322623131fb180c80dc0257c05491ac91ff0b3a2b7566d77e7a6c886c60c7a0'
    assert sha(FRAMES)=='99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911'
    assert sha(OLD_JOURNAL)=='80c0aece42eaff59e01145ca92216b933f1c398be98ce9350a4f6c3a92dcf102'
    assert sha(OLD_TRIPLE)=='564d4de062e72330f97026adeb94630c61616a70a33e285f238893cfc3b8c9eb'
    assert not (HERE/'intent.json').exists() and not (HERE/'result.json').exists(),'Prior attempt must be reconciled, never repeated.'
    audit=json.loads((HERE/'dedup.json').read_bytes())
    assert audit['status']=='NO_PRIOR_EXACT_SEED_FOUND' and not audit['matches']
    assert not audit['unreadable'] and not audit['oversized_not_parsed'] and not audit['phase1_literal_cover']
    known=json.loads((HERE/'known_families.json').read_bytes())
    for b in known['bindings']:assert sha(b['path'])==b['sha256']
    old=json.loads(OLD_TRIPLE.read_bytes());assert old['status']=='PREFIX_TOO_SHORT'
    families={n:{int(t):[tuple(x) for x in rows] for t,rows in a.items()} for n,a in known['families'].items()}
    duplicate_rows={t:set() for t in range(77)}
    for a in families.values():
        for t,rs in a.items():duplicate_rows[t].update(rs)
    for t,rs in enumerate(old['states']):duplicate_rows[t].update(tuple(x) for x in rs)
    cache={};pending={}
    for line in OLD_JOURNAL.read_text().splitlines():
        r=json.loads(line);key=(r['key'][0],tuple(r['key'][1]),r['key'][2])
        if r['status']=='INTENT':
            assert key not in pending and key not in cache;pending[key]=r
        else:
            assert r['status']=='COMPLETED' and key in pending
            q=pending.pop(key);assert q['sequence']==r['sequence'];cache[key]=r
    assert not pending and len(cache)==914
    parsed=ast.parse(HELPER.read_text())
    funcs=[x for x in parsed.body if isinstance(x,ast.FunctionDef) and x.name in ('norm','step')]
    assert [x.name for x in funcs]==['norm','step']
    env={};exec(compile(ast.Module(body=funcs,type_ignores=[]),str(HELPER),'exec'),env)
    step=env['step']
    frames=[{k:json.loads(v) for k,v in re.findall(r'(\w+) := (\[[^\]]*\]|true|false|\d+)',line)}
            for line in FRAMES.read_text().splitlines() if line.strip().startswith('{ lowIn :=')]
    assert len(frames)==76
    resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    resource.setrlimit(resource.RLIMIT_CPU,(120,120))
    if 4 in os.sched_getaffinity(0):os.sched_setaffinity(0,{4})
    intent={'schema':'p196-whole1741318-once-prefix-intent-v1','status':'STARTED_ONCE',
      'initial':INITIAL,'source_sha256':expected_source,'dedup_sha256':sha(HERE/'dedup.json'),
      'known_sha256':sha(HERE/'known_families.json'),'helper_sha256':sha(HELPER),'frames_sha256':sha(FRAMES),
      'old_journal_sha256':sha(OLD_JOURNAL),'old_triple_sha256':sha(OLD_TRIPLE),
      'state_limit':4096,'edge_limit':76,'wall_limit_seconds':30,'per_new_transition_intent_completion':True,
      'original_queries':0,'CSP_constructors':0,'Lean_launches':0,'live_cut_enabled':False}
    new_json(HERE/'intent.json',intent)
    current={tuple(INITIAL)};states=[[INITIAL]];new_evals=0;reused=0;join=None;status='REQUESTED_EDGES_SURVIVE'
    started=time.monotonic()
    with (HERE/'transition_journal.jsonl').open('xb') as out:
        for phase in range(76):
            for name,tables in families.items():
                rows=tables.get(phase,[])
                if rows and current and all(any(p[:len(q)]==q for q in rows) for p in current):
                    join={'name':name,'phase':phase,'kind':'SAVED_FAMILY_COVER_REQUIRES_ACTUAL_TAIL_LEAN_CHAIN'}
                    status='JOINS_SAVED_FAMILY';break
            if join:break
            if time.monotonic()-started>30:status='WALL_LIMIT_NO_EXCLUSION';break
            unrecorded=[list(p) for p in current if p in duplicate_rows[phase] and any((phase,p,b) not in cache for b in (0,1))]
            if unrecorded:
                status='PRIOR_PARTIAL_ROW_REUSE_REQUIRED';join={'phase':phase,'rows':unrecorded};break
            next_rows=set();too_short=False
            for prefix in sorted(current):
                for b in (0,1):
                    key=(phase,prefix,b)
                    if key in cache:
                        r=cache[key];encoded=r['result'];reused+=1
                        log(out,{'status':'REUSED_KNOWN_COMPLETED_TRANSITION','key':[phase,list(prefix),b],
                                 'old_sequence':r['sequence'],'old_journal_sha256':sha(OLD_JOURNAL),'result':encoded})
                    else:
                        log(out,{'status':'INTENT','sequence':new_evals+1,'key':[phase,list(prefix),b]})
                        value=step(frames[phase],prefix,b);new_evals+=1
                        encoded={'kind':'TOO_SHORT'} if value is None else ({'kind':'REJECTED'} if value is False else {'kind':'PREFIX','prefix':list(value)})
                        log(out,{'status':'COMPLETED','sequence':new_evals,'key':[phase,list(prefix),b],'result':encoded})
                    if encoded['kind']=='TOO_SHORT':too_short=True
                    elif encoded['kind']=='PREFIX':next_rows.add(tuple(encoded['prefix']))
                    else:assert encoded['kind']=='REJECTED'
            if too_short:status='PREFIX_TOO_SHORT';break
            current=next_rows;states.append([list(p) for p in sorted(current)])
            new_json(HERE/('phase_%02d.json'%(phase+1)),{'completed_edges':phase+1,'family':states[-1],
                     'new_transition_evaluations':new_evals,'reused_completed_transitions':reused,'formal_exclusion':False})
            if not current:status='EMPTY_NECESSARY_PREFIX_FAMILY';break
            if len(current)>4096:status='STATE_LIMIT_NO_EXCLUSION';break
    result={**intent,'status':status,'states':states,'counts':[len(s) for s in states],
      'completed_edges':len(states)-1,'new_transition_evaluations':new_evals,'reused_completed_transitions':reused,
      'join':join,'elapsed_seconds':time.monotonic()-started,'transition_journal_sha256':sha(HERE/'transition_journal.jsonl'),
      'formal_status':'DISCOVERY_ONLY_COMPILED_ACTUAL_TAIL_LEAN_AND_OFFICIAL_REPLAY_REQUIRED'}
    new_json(HERE/'result.json',result)
    print(json.dumps({k:v for k,v in result.items() if k!='states'}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--source-sha',required=True);a=p.parse_args();run(a.source_sha)
