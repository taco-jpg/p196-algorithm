"""Parameterized SAME-history filter over saved edges only. No enumeration."""
from pathlib import Path
from datetime import datetime, timezone
from collections import defaultdict, deque
import gzip, hashlib, json, sys, time

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def recorded_emissions(nodes, edge):
    ss=nodes[edge['from']][0]; ts=nodes[edge['to']][0]
    assert len(ss)==len(ts)==13
    a=edge['input']; values=[a]
    for s,t in zip(ss,ts):
        h,lo,hi,delay,started=s; b=t[2]
        assert 0<=a<=18 and b in (0,1) and (a+b)//10==hi
        assert tuple(t)==(h,(a+lo)//10,b,-1 if h==0 else (a+b)%10,True)
        a=(a+lo)%10+((a+b)%10 if h==0 else max(delay,0))
        values.append(a)
    assert a==edge['output']
    return values

def run(config, config_path):
    saved=Path(config['saved_result']); out=Path(config['output'])
    out.mkdir(parents=True,exist_ok=True)
    assert not (out/'started.json').exists(),'No repeated saved-edge query'
    for filename,digest in config['input_sha256'].items():
        assert sha(saved/filename)==digest,filename
    def read(name):
        return json.loads(gzip.decompress((saved/(name+'.json.gz')).read_bytes()))
    def write(name,value):
        b=(json.dumps(value,separators=(',',':'))+'\n').encode()
        (out/(name+'.json.gz')).write_bytes(gzip.compress(b,mtime=0))
    targets={int(j):tuple(tuple(p) for p in ps) for j,ps in config['targets'].items()}
    clock=tuple(config['clock']); nodes=read('nodes'); edges=read('edges')
    completed=set(read('completed')); closing=read('closing_digits')
    assert all(read('closure_complete'))
    assert len(nodes)==config['expected_physical_states']
    assert tuple(p[0] for p in nodes[0][0])==clock
    adjacency=defaultdict(list)
    for ei,e in enumerate(edges): adjacency[e['from']].append(ei)
    started=time.monotonic(); deadline=started+config.get('max_seconds',30)
    max_states=config.get('max_residue_states',500000)
    (out/'started.json').write_text(json.dumps({'started_at_utc':datetime.now(timezone.utc).isoformat(),
        'script_sha256':sha(Path(__file__)),'config_sha256':sha(Path(config_path)),
        'input_commit':config['input_commit'],'native_processes':0},indent=2)+'\n')
    paths=[([],0)]; layers=[paths]
    for depth in range(3):
        following=[]
        for ids,node in paths:
            assert nodes[node][1]==depth and node in completed
            for ei in adjacency[node]:
                e=edges[ei]; assert nodes[e['to']][1]==depth+1
                following.append((ids+[ei],e['to']))
        paths=following; layers.append(paths)
    records=[]; seed_members=defaultdict(list)
    states=[]; index={}; parents=[]; seed_paths=[]
    for ids,node in paths:
        columns=[recorded_emissions(nodes,edges[ei]) for ei in ids]
        prefixes=[[col[j] for col in columns] for j in range(14)]
        tests={j:tuple(prefixes[j]) in targets[j] for j in sorted(targets)}
        residue=0
        for ei in ids: residue=(-residue-edges[ei]['input'])%11
        record={'path_edge_ids':ids,'node':node,'source_prefix':prefixes[0],
            'all_fourteen_prefixes':prefixes,'intermediate_tests':tests,
            'all_history_tests_pass':all(tests.values()),'exact_residue':residue}
        rid=len(records); records.append(record)
        if all(tests.values()):
            key=(node,residue,3)
            if key not in index:
                index[key]=len(states); states.append(key); parents.append(None); seed_paths.append(ids)
            seed_members[index[key]].append(rid)
    seed_count=len(states); queue=deque(range(seed_count)); cursors=[0]*len(states)
    transitions=[]; status='RUNNING'; interrupted=None; qualifying=[]
    current=None; processed=0
    while queue and status=='RUNNING':
        if time.monotonic()>=deadline:
            status='WALL_BOUND_SAVED_EDGE_TRAVERSAL'; break
        aid=queue.popleft(); current=aid; node,residue,depth=states[aid]
        while cursors[aid]<len(adjacency[node]):
            off=cursors[aid]; ei=adjacency[node][off]; e=edges[ei]
            key=(e['to'],(-residue-e['input'])%11,min(14,depth+1)); created=key not in index
            if created:
                if len(states)>=max_states:
                    status='RESIDUE_STATE_BOUND'
                    interrupted={'state':aid,'adjacency_cursor':off,'saved_edge':ei}; break
                nid=len(states); index[key]=nid; states.append(key); parents.append([aid,ei])
                seed_paths.append(None); cursors.append(0); queue.append(nid)
            else: nid=index[key]
            transitions.append([aid,nid,ei]); cursors[aid]+=1
            if created and key[2]==14:
                for digit in closing[key[0]]:
                    if (key[1]+digit)%11==0:
                        qualifying.append({'state':nid,'node':key[0],'residue':key[1],'digit':digit})
                if qualifying:
                    status='QUALIFYING_SAVED_PATH_FOUND'
                    interrupted={'state':aid,'adjacency_cursor':cursors[aid]}; break
            if time.monotonic()>=deadline:
                status='WALL_BOUND_SAVED_EDGE_TRAVERSAL'
                interrupted={'state':aid,'adjacency_cursor':cursors[aid]}; break
        if status!='RUNNING': break
        processed+=1; current=None
    if status=='RUNNING': status='ALL_REACHABLE_SAVED_EDGES_TRAVERSED'
    reached_nodes=sorted({s[0] for s in states})
    open_nodes=[n for n in reached_nodes if n not in completed]
    closing_profiles=[]
    for node,digits in enumerate(closing):
        if digits:
            group=[{'state':i,'residue':s[1],'depth_cap':s[2]} for i,s in enumerate(states) if s[0]==node]
            closing_profiles.append({'node':node,'digits':digits,'reached_states':group})
    controls=[]
    for q in qualifying:
        aid=q['state']; ids=[]
        while parents[aid] is not None:
            previous,ei=parents[aid]; ids.append(ei); aid=previous
        ids=list(seed_paths[aid])+list(reversed(ids))
        controls.append({**q,'seed_state':aid,'seed_prefix_record_ids':seed_members[aid],
            'path_edge_ids':ids,'source_half':[edges[i]['input'] for i in ids],
            'm':len(ids)-2,'source_center':2*q['digit']})
    report={'status':status,'verification':'SAVED_DATA_FILTER_ONLY_PENDING_LEAN',
        'algorithm_seconds':time.monotonic()-started,'finished_at_utc':datetime.now(timezone.utc).isoformat(),
        'clock':clock,'required_intermediate_prefixes':targets,
        'prefix_layer_path_counts':[len(x) for x in layers],
        'three_column_paths':len(records),
        'retained_three_column_paths':sum(r['all_history_tests_pass'] for r in records),
        'retained_distinct_residue_seeds':seed_count,'residue_states':len(states),
        'saved_edge_transitions':len(transitions),'processed_residue_states':processed,
        'queued_residue_states':len(queue),'current_residue_state':current,'interrupted':interrupted,
        'reachable_physical_nodes':len(reached_nodes),'reachable_open_physical_nodes':len(open_nodes),
        'closing_profiles':closing_profiles,'qualifying_controls':controls,
        'saved_edge_traversal_complete':status=='ALL_REACHABLE_SAVED_EDGES_TRAVERSED',
        'global_graph_closed':False,'global_exclusion_claimed':False,
        'physical_transition_enumerator_calls':0,'new_physical_edges':0,'old_W3_queries':0,
        'native_processes':0,'input_commit':config['input_commit'],
        'script_sha256':sha(Path(__file__)),'config_sha256':sha(Path(config_path))}
    data={'prefix_path_layers':layers,'prefix_records':records,'seed_members':dict(seed_members),
        'states':states,'parents':parents,'seed_paths':seed_paths,'transitions':transitions,
        'cursors':cursors,'frontier':list(queue),'interrupted':interrupted,
        'reachable_physical_nodes':reached_nodes,'reachable_open_physical_nodes':open_nodes,
        'qualifying_controls':controls}
    for name,value in data.items(): write(name,value)
    (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':
    path=Path(sys.argv[1]); run(json.loads(path.read_text()),path)
