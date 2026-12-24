"""One journaled four-cell refinement of [17,4,14].
Uses saved three-cell transitions; never evaluates a <=3-cell transition.
Moving 4->3 steps use the cached unrestricted fourth-cell relation, explicitly
an overapproximation. Later shorter steps project cache rows padded with9.
No CSP constructor, solver, original search, or Lean process is used.
"""
from pathlib import Path
import ast,gzip,hashlib,json,os,pickle,re,time

HERE=Path(__file__).resolve().parent
CENTRAL=Path('/workspace/scratch/p196_d64b_recovery_20261223')
OLD=CENTRAL/'restored/working'
CACHE=OLD/'prefix_cycle/three_cells/transition_cursor.pkl.gz'
HELPER=OLD/'carry_invariant/prefix_certificate_search.py'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
enc=lambda o:json.dumps(o,separators=(',',':'),sort_keys=True)+'\n'
def emit_new(p,o):
    with p.open('x') as f:f.write(enc(o));f.flush();os.fsync(f.fileno())
def atomic(p,o):
    t=p.with_suffix('.tmp')
    with t.open('w') as f:f.write(enc(o));f.flush();os.fsync(f.fileno())
    os.replace(t,p)
class Safe(pickle.Unpickler):
    def find_class(self,*a):raise ValueError('Only built-in data is permitted.')
assert sha(CACHE)=='7f64b1935ea3eb48cdcf4014d18201f94160d28f1208dc2e4558d2fc36754334'
assert sha(HELPER)=='4322623131fb180c80dc0257c05491ac91ff0b3a2b7566d77e7a6c886c60c7a0'
assert sha(HERE/'frames.lean.txt')=='7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc'
with gzip.open(CACHE,'rb') as f:cache=Safe(f).load()
assert len(cache['adj'])==76 and all(len(rows)==6859 for rows in cache['adj'])
text=(HERE/'frames.lean.txt').read_text()
start=text.index('def frames : List Frame := [');end=text.index('\n]',start)
frames=[{k:json.loads(v) for k,v in re.findall(r'(\w+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)',b)}
        for b in re.findall(r'\{([^{}]+)\}',text[start:end])]
assert len(frames)==76 and all(len(f['targetLeft']) in (0,1) for f in frames)
helper=HELPER.read_text()
parts=[ast.get_source_segment(helper,n) for n in ast.parse(helper).body
       if isinstance(n,ast.FunctionDef) and n.name in ('norm','step')]
assert len(parts)==2
ns={};exec(compile('\n\n'.join(parts),str(HELPER),'exec'),ns);step=ns['step']
dedup=json.loads((HERE/'dedup.json').read_text())
assert dedup['status']=='NO_EXISTING_EXACT_FOUR_CELL_17414_REFINEMENT_FOUND'
known={}
for name in ['1741315','1741316','174132','1741359']:
    p=HERE/('known'+name+'.lean.txt')
    if not p.exists():continue
    known[name]={int(t):[tuple(v) for v in json.loads(s)] for t,s in
                 re.findall(r'^def prefixes(\d+) : List \(List Nat\) := (.*)$',p.read_text(),re.M)}
assert not (HERE/'intent.json').exists() and not (HERE/'result.json').exists()
aff=os.sched_getaffinity(0);cpu=2 if 2 in aff else min(aff);os.sched_setaffinity(0,{cpu})
intent={'schema':'p196-four-cell17414-cached-refinement-v1','status':'STARTED',
        'initials':[[17,4,14,a] for a in range(19)],'producer_sha256':sha(__file__),
        'helper_sha256':sha(HELPER),'frames_sha256':sha(HERE/'frames.lean.txt'),
        'cached_three_cell_sha256':sha(CACHE),'dedup_sha256':sha(HERE/'dedup.json'),
        'state_limit':4096,'edge_limit':76,'wall_limit_seconds':30,'cpu':cpu,
        'original_queries':0,'CSP_constructors':0,'Lean_launches':0,
        'old_three_cell_transition_evaluations':0,
        'moving_four_to_three_relation':'saved row with fourth coefficient unrestricted',
        'shorter_relation':'saved row of prefix padded by9; output projected to old length minus moving drop',
        'formal_status':'DISCOVERY_ONLY_ACTUAL_LEAN_CERTIFICATE_REQUIRED'}
emit_new(HERE/'intent.json',intent)
journal=(HERE/'transition_journal.jsonl').open('x')
sequence=0;fresh=0;lookups=0;family_reuses=0;memo={}
def log(o):journal.write(enc(o));journal.flush();os.fsync(journal.fileno())
def decode(i):return (i//361,(i//19)%19,i%19)
def index(p):assert len(p)==3;return 361*p[0]+19*p[1]+p[2]
def relation(t,P):
    global sequence,fresh,lookups,family_reuses
    key=(t,P)
    if key in memo:return memo[key]
    drop=len(frames[t]['targetLeft'])
    assert len(P)>=drop
    sequence+=1
    if len(P)<=3 or drop:
        q=P[:3] if len(P)==4 else P+(9,)*(3-len(P))
        width=len(P)-drop
        ids=cache['adj'][t][index(q)]
        target=tuple(sorted(set(decode(j)[:width] for j in ids)))
        log({'status':'CACHED_RELATION_LOOKUP','sequence':sequence,'phase':t,
             'source':P,'cache_source':q,'cache_index':index(q),'cache_target_ids':ids,
             'projected_width':width,'targets':target,
             'fixed_fourth_relaxed':len(P)==4})
        lookups+=1
    else:
        assert len(P)==4 and drop==0
        matches=[(len(rows[t+1]),name,rows[t+1]) for name,rows in known.items()
                 if t in rows and t+1 in rows and P in rows[t]]
        if matches:
            _,name,Z=min(matches,key=lambda r:(r[0],r[1]))
            target=tuple(sorted(set(Z)))
            log({'status':'SAVED_FAMILY_SUPERSET_REUSE','sequence':sequence,
                 'phase':t,'source':P,'family':name,'targets':target})
            family_reuses+=1
        else:
            z=set()
            for b in (0,1):
                log({'status':'FRESH_FOUR_CELL_INTENT','sequence':sequence,
                     'key':[t,P,b]})
                out=step(frames[t],P,b);fresh+=1
                assert out is not None
                r={'kind':'REJECTED'} if out is False else {'kind':'PREFIX','prefix':out}
                log({'status':'FRESH_FOUR_CELL_COMPLETED','sequence':sequence,
                     'key':[t,P,b],'result':r})
                if out is not False:
                    assert len(out)==4 and all(0<=x<=18 for x in out)
                    assert index(out[:3]) in cache['adj'][t][index(P[:3])]
                    z.add(out)
            target=tuple(sorted(z))
    memo[key]=target
    return target
current={(17,4,14,a):1<<a for a in range(19)}
layers=[[[list(P),mask] for P,mask in sorted(current.items())]]
first_empty={};joins={};completed=0;start_time=time.monotonic();status='BOUND_REACHED'
def record():
    return {**intent,'status':status,'layers':layers,'completed_edges':completed,
            'fresh_four_cell_evaluations':fresh,'cached_relation_lookups':lookups,
            'saved_family_reuses':family_reuses,
            'first_empty_by_fourth':first_empty,'saved_family_joins_by_fourth':joins,
            'counts':[len(x) for x in layers],
            'elapsed_seconds':time.monotonic()-start_time}
atomic(HERE/'progress.json',record())
for t in range(76):
    if not current:status='ALL_ORIGINS_EMPTY';break
    if time.monotonic()-start_time>30:status='WALL_LIMIT_NO_COMPLETE_CLASSIFICATION';break
    if any(len(P)<len(frames[t]['targetLeft']) for P in current):
        status='PREFIX_TOO_SHORT_FOR_FURTHER_CACHED_PROJECTION';break
    nxt={}
    for P,mask in sorted(current.items()):
        for Z in relation(t,P):nxt[Z]=nxt.get(Z,0)|mask
    current=nxt;completed=t+1
    layers.append([[list(P),mask] for P,mask in sorted(current.items())])
    union=0
    for mask in current.values():union|=mask
    for a in range(19):
        if not (union>>a&1) and str(a) not in first_empty:
            first_empty[str(a)]=completed
        rows={P for P,mask in current.items() if mask>>a&1}
        if rows and str(a) not in joins:
            for name,families in known.items():
                if completed in families and rows<=set(families[completed]):
                    joins[str(a)]={'phase':completed,'family':name,'rows':len(rows)}
                    break
    atomic(HERE/'progress.json',record())
    if len(current)>4096:status='STATE_LIMIT_NO_COMPLETE_CLASSIFICATION';break
else:status='REQUESTED_76_EDGES_COMPLETED'
journal.close()
out=record();out['transition_journal_sha256']=sha(HERE/'transition_journal.jsonl')
emit_new(HERE/'result.json',out)
print(json.dumps({k:v for k,v in out.items() if k not in ('layers','initials')}),flush=True)
