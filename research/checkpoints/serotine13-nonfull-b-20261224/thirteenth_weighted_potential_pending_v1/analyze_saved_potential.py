from pathlib import Path
import collections,hashlib,json,resource,sqlite3,time
OUT=Path(__file__).resolve().parent
DB=Path('/tmp/p196-r137-window10-immutable/backward_zero.sqlite3')
EXPECTED='7f509b6416324f027a56d7efdee3473e511515ab4924d46ca7f1ab8728e42a73'
resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(30,30))
start=time.monotonic()
def digest_file(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()
def decode(b):return [b&1,(b>>1)&1,(b>>2)&1,(b>>4)-1,bool(b&8)]
def potentials(ports):
    states=[decode(b) for b in ports]
    assert len(states)==13 and [s[0] for s in states]==[0,1,0,0,1,0,0,0,1,1,0,0,0]
    left=right=carry=0
    for j,(o,lo,hi,d,started) in enumerate(states):
        assert started and lo in [0,1] and hi in [0,1]
        w=2**(12-j);term=o*max(d,0)
        left+=w*(lo-10*hi+term);right+=w*(10*lo-hi+term);carry+=w*(lo+hi)
    assert right-left==9*carry
    return left,right,carry,states
assert DB.stat().st_size==185593856 and digest_file(DB)==EXPECTED
counts=collections.Counter();inputs=collections.Counter();witnesses={};component_branches=0
con=sqlite3.connect('file:'+str(DB)+'?mode=ro&immutable=1',uri=True)
con.execute('PRAGMA query_only=ON')
primitive_count=0
for (text,) in con.execute('SELECT answer FROM components ORDER BY id'):
    row=json.loads(text);s=row['state'];a=row['input'];o,lo,hi,d,_=s
    primitive_count+=1
    for y,t in row['outputs']:
        assert 2*a+lo+t[2]+o*max(d,0)==y+10*t[1]+10*hi+o*max(t[3],0)
        component_branches+=1
assert primitive_count==836
query='SELECT e.id,e.previous,e.current,e.input,p.ports,t.ports FROM edges e JOIN nodes p ON p.id=e.previous JOIN nodes t ON t.id=e.current ORDER BY e.id'
for edge,previous,current,a,s,t in con.execute(query):
    ls,rs,cs,ss=potentials(s);lt,rt,ct,ts=potentials(t)
    assert rt==8192*a+ls and rt-rs==8192*a-9*cs
    delta=rt-rs;sign='positive' if delta>0 else 'negative' if delta<0 else 'zero'
    counts[sign]+=1;inputs[a]+=1
    if sign not in witnesses:
        witnesses[sign]={'edge_id':edge,'previous':previous,'current':current,'input':a,'previous_ports_hex':s.hex(),'current_ports_hex':t.hex(),'previous_states':ss,'current_states':ts,'R_previous':rs,'R_current':rt,'C_previous':cs,'delta_R':delta}
    if time.monotonic()-start>20:raise RuntimeError('20-second DATA analysis bound')
con.close()
assert sum(counts.values())==38624 and digest_file(DB)==EXPECTED
(OUT/'witnesses.json').write_text(json.dumps(witnesses,indent=2)+'\n')
result={'status':'SAVED_EDGE_POTENTIAL_DATA_CHECK_COMPLETE','input_window':10,'database_sha256':EXPECTED,'primitive_queries_reused':primitive_count,'primitive_output_rows_checked':component_branches,'stored_edges_checked':sum(counts.values()),'drift_counts':dict(counts),'input_counts':dict(sorted(inputs.items())),'identities':'R(t)=8192*a+L(s); R(s)-L(s)=9*C(s); output=0','physical_queries':0,'native_processes':0,'ordinary_orbit_evaluations':0,'source_snapshot_unchanged':True,'seconds':time.monotonic()-start,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'global_rank_proved':False,'P196_verdict':'UNRESOLVED'}
(OUT/'data_receipt.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
