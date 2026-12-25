"""Exact finite-domain construction; all228 original guards and return retained."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
if hasattr(os,'sched_getaffinity'):
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
from pathlib import Path
from collections import deque,Counter
import gzip,hashlib,json,pickle,resource,sys,time
ROOT=Path(__file__).resolve().parent;BASE=ROOT.parent
sys.path.insert(0,str(BASE/'p196_suffix19'))
from boundary_core import FRAMES,TABLE
from return_provenance import check_table_geometry
from exact_model import validate_words

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def values(mask):
    while mask:
        bit=mask&-mask;yield bit.bit_length()-1;mask-=bit
class LimitReached(Exception):pass

class CSP:
    def __init__(self,width):
        self.width=width;self.dom=[];self.adj=[];self.cons=[];self.rels=[]
        self.alive=[];self.trail=[];self.cache={};self.relation_ids={}
        self.stats=Counter();self.failure=None
        def var(domain):
            i=len(self.dom);self.dom.append(sum(1<<x for x in set(domain)));self.adj.append([]);return i
        self.q=[[var(range(19)) for _ in range(width)] for t in range(228)]
        self.L=[[var(range(2)) for _ in range(width+1)] for t in range(228)]
        self.H=[[var(range(2)) for _ in range(width+1)] for t in range(228)]
        def relation(name,rows):
            if name in self.relation_ids:return self.relation_ids[name]
            masks=[]
            for k in range(len(rows[0])):
                m=[0]*19
                for i,row in enumerate(rows):m[row[k]]|=1<<i
                masks.append(m)
            rid=len(self.rels);self.relation_ids[name]=rid
            self.rels.append({'name':name,'rows':rows,'masks':masks,'full':(1<<len(rows))-1})
            return rid
        normid=relation('norm',[(q,c,(q+c)%10,(q+c)//10) for q in range(19) for c in range(2)])
        sumid=relation('sum',[(a,b,a+b) for a in range(10) for b in range(10)])
        def add(rid,vs,phase,kind):
            ci=len(self.cons);self.cons.append((rid,tuple(vs),phase,kind));self.alive.append(self.rels[rid]['full'])
            for v in set(vs):self.adj[v].append(ci)
        def fix(v,x):self.dom[v]&=1<<x
        for t in range(228):
            f=FRAMES[t%76];fix(self.L[t][0],f['lowIn']);fix(self.H[t][width],f['highIn'])
            for x in (0,1):
                if not f['prefix'+str(x)]:self.dom[self.H[t][0]]&=~(1<<x)
                if not f['suffix'+str(x)]:self.dom[self.L[t][width]]&=~(1<<x)
            dl=[];dh=[]
            for j in range(width):
                a=var(range(10));b=var(range(10));dl.append(a);dh.append(b)
                add(normid,[self.q[t][j],self.L[t][j],a,self.L[t][j+1]],t,'low_norm')
                add(normid,[self.q[t][j],self.H[t][j+1],b,self.H[t][j]],t,'high_norm')
            def pad(name,carry):
                a,b=f[name+'0'],f[name+'1'];assert len(a)==len(b)
                ps=[]
                for x,y in zip(a,b):
                    p=var([x,y]);ps.append(p)
                    add(relation(f'pad_{x}_{y}',[(0,x),(1,y)]),[carry,p],t,name)
                return ps
            low=dl+pad('lowHead',self.L[t][width])
            high=pad('highLeft',self.H[t][0])+dh+pad('highRight',self.L[t][width])
            target=[var([x]) for x in f['targetLeft']]+self.q[(t+1)%228]+[var([x]) for x in f['targetRight']]
            assert len(low)==len(high)==len(target)==width+1
            for a,b,c in zip(low,high,target):add(sumid,[a,b,c],t,'whole_window')
    def union(self,rid,k,domain):
        key=(rid,k,domain)
        if key not in self.cache:
            out=0;m=self.rels[rid]['masks'][k]
            for v in values(domain):out|=m[v]
            self.cache[key]=out
        return self.cache[key]
    def propagate(self,initial):
        queue=deque(initial);queued=set(initial)
        while queue:
            ci=queue.popleft();queued.remove(ci);rid,vs,t,kind=self.cons[ci];rel=self.rels[rid]
            active=self.alive[ci];self.stats['constraint_visits']+=1
            for k,v in enumerate(vs):active&=self.union(rid,k,self.dom[v])
            if not active:
                self.stats['conflicts']+=1;self.failure={'constraint':ci,'phase':t,'kind':kind,'variables':vs,'domains':[self.dom[v] for v in vs]};return False
            if active!=self.alive[ci]:
                self.trail.append(('a',ci,self.alive[ci]));self.alive[ci]=active
            for k,v in enumerate(vs):
                d=self.dom[v];allowed=0
                for x in values(d):
                    if rel['masks'][k][x]&active:allowed|=1<<x
                if allowed!=d:
                    assert allowed
                    self.stats['domain_reductions']+=1
                    self.trail.append(('d',v,d));self.dom[v]=allowed
                    for cj in self.adj[v]:
                        if cj!=ci and cj not in queued:queue.append(cj);queued.add(cj)
        return True
    def undo(self,mark):
        while len(self.trail)>mark:
            kind,i,value=self.trail.pop()
            if kind=='a':self.alive[i]=value
            else:self.dom[i]=value
    def singleton_words(self):
        assert all(self.dom[v].bit_count()==1 for row in self.q for v in row)
        return [[self.dom[v].bit_length()-1 for v in row] for row in self.q]

def main():
    width=int(sys.argv[1]);seconds=int(sys.argv[2]) if len(sys.argv)>2 else 90
    assert width==64,'This invocation is reserved to the new width64 domain.'
    out=ROOT/'domains_w64';out.mkdir(exist_ok=False)
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(seconds+30,seconds+30))
    check_table_geometry(FRAMES)
    manifest={'width':width,'period':228,'max_seconds':seconds,'max_decisions':2000,
        'method':'Exact finite-domain support propagation and Q0-only backtracking.',
        'root_restrictions':'Only0..18; unrestricted mass and initial/terminal construction.',
        'all_original_guards':True,'closure':'Q228=Q0; independent intermediate laps.',
        'sources':{str(p):sha(p) for p in [Path(__file__).resolve(),ROOT/'exact_model.py',TABLE,BASE/'p196_suffix19/boundary_core.py']}}
    (out/'input_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    (out/'producer_snapshot.py').write_bytes(Path(__file__).read_bytes())
    start=time.monotonic();c=CSP(width);stack=[];best=None
    print(json.dumps({'event':'model_built','variables':len(c.dom),'constraints':len(c.cons)}),flush=True)
    events=(out/'branch_events.jsonl').open('w')
    def dfs():
        nonlocal best
        if time.monotonic()-start>=seconds or c.stats['decisions']>=manifest['max_decisions']:
            raise LimitReached()
        choices=[(c.dom[v].bit_count(),min(j,width-1-j),j,v) for j,v in enumerate(c.q[0]) if c.dom[v].bit_count()>1]
        if not choices:
            words=c.singleton_words();checked=validate_words(words)
            assert checked['accepted'],'Independent original checker rejected purported CSP solution.'
            best=(words,checked);return True
        _,_,j,v=min(choices);opts=list(values(c.dom[v]));frame={'variable':v,'root_column':j,'values':opts,'next_index':0,'trail_start':len(c.trail)};stack.append(frame)
        for i,x in enumerate(opts):
            frame['next_index']=i+1;frame['assigned_value']=x
            mark=len(c.trail);c.trail.append(('d',v,c.dom[v]));c.dom[v]=1<<x;c.stats['decisions']+=1
            ok=c.propagate(c.adj[v])
            events.write(json.dumps({'decision':c.stats['decisions'],'depth':len(stack),'column':j,'value':x,'propagation_ok':ok,'failure':None if ok else c.failure})+'\n');events.flush()
            if ok and dfs():return True
            c.undo(mark)
        stack.pop();return False
    ok=c.propagate(range(len(c.cons)))
    initial={'accepted_by_propagation':ok,'root_domains':[list(values(c.dom[v])) for v in c.q[0]],'stats':dict(c.stats),'failure':None if ok else c.failure}
    (out/'initial_propagation.json').write_text(json.dumps(initial,indent=2)+'\n');c.trail.clear()
    print(json.dumps({'event':'initial_propagation','ok':ok,'root_domain_sizes':[len(x) for x in initial['root_domains']],'seconds':time.monotonic()-start}),flush=True)
    try:
        found=dfs() if ok else False
        status='EXACT_CANDIDATE' if found else 'EXHAUSTED_THIS_WIDTH_ONLY_NOT_LEAN_VERIFIED'
    except LimitReached:
        status='UNKNOWN_BOUNDED_LIMIT';found=False
        with gzip.open(out/'resume_state.pkl.gz','wb',compresslevel=5) as f:
            pickle.dump({'dom':c.dom,'alive':c.alive,'trail':c.trail,'stack':stack,'stats':dict(c.stats),'model_input':manifest},f,protocol=5)
    events.close()
    if found:
        (out/'candidate_words.json').write_text(json.dumps(best[0])+'\n')
        (out/'whole_word_validation.json').write_text(json.dumps(best[1],indent=2)+'\n')
    summary={'status':status,'width':width,'stats':dict(c.stats),'seconds':time.monotonic()-start,
        'accepted_full228_return':found,'lean_witness_supplied':False,'global_exclusion_claim':False,
        'remaining_stack':stack if not found else [],'last_failure':c.failure,
        'branch_events_sha256':sha(out/'branch_events.jsonl')}
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary),flush=True)

if __name__=='__main__':main()
