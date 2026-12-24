"""One bounded discovery for the distinct original clock 1000100011000.

The original 18 source triples are coupled through a remembered second
coefficient. This file never expands another saved graph or invokes Lean.
All finite data are exploratory until their Lean certificates pass a gate.
"""
from pathlib import Path
from datetime import datetime, timezone
from collections import defaultdict, deque
import gzip, hashlib, importlib.util, json, time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'result'
FROZEN = ROOT / 'frozen_inputs'
MAX_PHYSICAL = 50000
MAX_AUGMENTED = 500000
MAX_SECONDS = 30
MIN_PAIRS = 14
CLOCK = (1,0,0,0,1,0,0,0,1,1,0,0,0)
SOURCES = ((10,4,3),(10,4,12),(10,13,3),(10,13,12),
           (10,4,4),(10,4,13),(10,13,4),(10,13,13),
           (10,5,7),(10,5,16),(10,14,7),(10,14,16),
           (10,5,4),(10,5,13),(10,14,4),(10,14,13),
           (10,5,9),(10,14,18))
SECOND = (4,5,13,14)
THIRD = {b:tuple(c for _,q,c in SOURCES if q == b) for b in SECOND}
TWELFTH_TARGETS = ((1,5,7),(1,5,8),(1,6,12),(1,6,9),(1,6,14))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write_gz(name, value):
    data = (json.dumps(value,separators=(',',':'))+'\n').encode()
    (OUT/(name+'.json.gz')).write_bytes(gzip.compress(data,mtime=0))

def inputs(g, second):
    if g == 0: return (10,)
    if g == 1: return SECOND
    if g == 2: return THIRD.get(second,())
    return range(19)

def remember(g, second, a):
    return a if g == 1 else 0 if g == 2 else second

def parent_path(aid, parents, edges):
    result = []
    while parents[aid] is not None:
        previous, edge_id = parents[aid]
        result.append({'edge_id':edge_id,**edges[edge_id]})
        aid = previous
    return list(reversed(result))

def reconstruct_control(state, digit, path):
    half = [edge['input'] for edge in path]
    low = [min(a,9) for a in half]
    if half[0]-low[0] == 0: low[0] -= 1
    high = [a-b for a,b in zip(half,low)]
    digits = low+[digit]+list(reversed(high))
    seed = sum(a*10**i for i,a in enumerate(digits))
    values = [seed]
    for _ in range(14): values.append(values[-1]+int(str(values[-1])[::-1]))
    widths = [len(str(n)) for n in values]
    carries = [widths[i+1]-widths[i] for i in range(14)]
    columns = [[int(a)+int(b) for a,b in zip(str(n)[::-1],str(n))] for n in values]
    m = len(half)-2
    target_half = [11,11]+[0]*m+[11,11]
    residue = 0
    for a in half: residue = (-residue-a)%11
    normalization_carries = []
    normalized_output_columns = []
    for row in columns[:-1]:
        cs = [0]; out_digits = []
        for a in row:
            out_digits.append((a+cs[-1])%10)
            cs.append((a+cs[-1])//10)
        if cs[-1]: out_digits.append(cs[-1])
        normalization_carries.append(cs)
        normalized_output_columns.append([a+b for a,b in zip(out_digits,reversed(out_digits))])
    pals = [i for i,n in enumerate(values) if str(n) == str(n)[::-1]]
    actual196 = [196]
    for _ in range(18): actual196.append(actual196[-1]+int(str(actual196[-1])[::-1]))
    checks = {
        'm_at_least_twelve':m>=12,
        'exact_coupled_source_prefix':tuple(half[:3]) in SOURCES,
        'positive_canonical_source':0<digits[-1]<=9 and widths[0]==2*m+5,
        'source_word_exact':columns[0]==half+[2*digit]+list(reversed(half)),
        'every_numeric_reverse_add_join':all(values[i+1]==values[i]+int(str(values[i])[::-1]) for i in range(14)),
        'all_full_coefficient_joins':normalized_output_columns==columns[1:],
        'all_original_carry_values':all(normalization_carries[i][-1]==carries[i] for i in range(14)),
        'original_clock_exact':carries==list(CLOCK)+[1],
        'source_residue_exact':residue==state[1] and (residue+digit)%11==0,
        'all_rows_mod11_zero':all(n%11==0 for n in values),
        'full_final_B_word':columns[13]==target_half+[0]+list(reversed(target_half)),
        'final_width':widths[13]==2*m+9,
        'first_palindrome_is_fourteen':pals and pals[0]==14,
    }
    history_checks = {
        'same_twelfth_row_in_five_targets':tuple(columns[1][:3]) in TWELFTH_TARGETS,
        'shifted_mod9':all(n%9==actual196[k+4]%9 for k,n in enumerate(values)),
    }
    return {
        'status':'ORIGINAL_13_CLOCK_ORDINARY_CONTROL_PENDING_LEAN',
        'node':state[0],'normalized_residue':state[1],'depth_cap':state[2],
        'seed':str(seed),'m':m,'source_half':half,'source_center':2*digit,
        'source_digits_little_endian':digits,'orbit':[str(n) for n in values],
        'widths':widths,'carries':carries,'coefficient_rows':columns,
        'normalization_carries':normalization_carries,
        'normalized_output_columns':normalized_output_columns,
        'residues_mod11':[n%11 for n in values],'residues_mod9':[n%9 for n in values],
        'source_prefixes':[row[:3] for row in columns],
        'palindrome_indices':pals,'first_palindrome_index':pals[0] if pals else None,
        'path':path,'checks':checks,'all_recorded_checks_pass':all(checks.values()),
        'additional_history_checks':history_checks,
        'all_additional_history_checks_pass':all(history_checks.values()),
        'actual196_membership_claimed':False,
    }

def main():
    OUT.mkdir(parents=True,exist_ok=True)
    assert not (OUT/'started.json').exists(), 'This one-run query already started'
    assert sha(FROZEN/'explore_twelfth_odd_center.py')=='f2c714cb32c42457e7db73a6dc2bc60bd87a9a017c7223a459e0d90e808c2053'
    assert sha(FROZEN/'explore_twelfth_prefix_four.py')=='c9050442009f8a1512d393f3615263957d4c5a7b659a27de824e51d9e7dfea1a'
    assert sha(FROZEN/'BDeltaOneThirteenthNongrowthProfiles.lean.txt')=='0a3c3ada973fe27c45accb22e3b4b9381a21450eab996245e31d7a048e16cc7e'
    assert len(SOURCES)==18 and set(SOURCES)=={(10,b,c) for b in SECOND for c in THIRD[b]}
    spec = importlib.util.spec_from_file_location('original_physical_primitives',FROZEN/'explore_twelfth_odd_center.py')
    physical = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(physical)
    start_utc = datetime.now(timezone.utc).isoformat()
    started = time.monotonic(); deadline = started+MAX_SECONDS
    (OUT/'started.json').write_text(json.dumps({
        'started_at_utc':start_utc,'script_sha256':sha(Path(__file__)),
        'limits':{'physical':MAX_PHYSICAL,'augmented':MAX_AUGMENTED,'algorithm_wall_seconds':MAX_SECONDS},
        'clock':list(CLOCK),'native_processes':0},indent=2)+'\n')
    def children_of(state):
        ports,g,second = state
        result = []
        for a in inputs(g,second):
            for y,ts in physical.physical.feed(ports,a):
                ng = physical.physical.next_g(g,y)
                if ng is not None and ng <= 6:
                    result.append(((ts,ng,remember(g,second,a)),a,y))
        return result
    initial = (tuple(physical.physical.initial(h) for h in CLOCK),0,0)
    nodes = [initial]; index = {initial:0}; depths = [0]; parents = [None]
    edges = []; adjacency = defaultdict(list)
    completed = set(); physical_queue = deque([0])
    states = [(0,0,0)]; aindex = {states[0]:0}; aparents = [None]
    transitions = []; cursors = [0]; at_node = defaultdict(list); at_node[0].append(0)
    aq = deque(); aq_set = set()
    closures = [[]]; closure_complete = [True]
    status = 'RUNNING'; witness = None
    physical_interrupted = None; augmented_interrupted = None; centre_interrupted = None
    pending_children = None; current_physical = None; current_augmented = None
    centre_checks = 0; expansions = 0

    def schedule(aid):
        if cursors[aid]<len(adjacency[states[aid][0]]) and aid not in aq_set:
            aq.append(aid); aq_set.add(aid)

    def test_control(aid):
        nonlocal witness,status
        node,r,depthcap = states[aid]
        if depthcap!=MIN_PAIRS: return False
        assert closure_complete[node]
        for digit in closures[node]:
            if (r+digit)%11==0:
                witness = reconstruct_control(states[aid],digit,parent_path(aid,aparents,edges))
                witness['augmented_state_id'] = aid
                status = ('QUALIFYING_ORDINARY_CONTROL_FOUND' if witness['all_recorded_checks_pass']
                          else 'QUALIFYING_PHYSICAL_PATH_CONTROL_CHECK_FAILED')
                return True
        return False

    def drain_augmented():
        nonlocal status,augmented_interrupted,current_augmented
        while aq:
            if time.monotonic()>=deadline:
                status='WALL_BOUND_DURING_AUGMENTED_PROPAGATION'; return
            aid=aq.popleft(); aq_set.remove(aid); current_augmented=aid
            node,r,depthcap=states[aid]
            assert closure_complete[node]
            while cursors[aid]<len(adjacency[node]):
                offset=cursors[aid]; ei=adjacency[node][offset]; e=edges[ei]
                nxt=(e['to'],(-r-e['input'])%11,min(MIN_PAIRS,depthcap+1))
                created=nxt not in aindex
                if created:
                    if len(states)>=MAX_AUGMENTED:
                        status='AUGMENTED_STATE_BOUND'
                        augmented_interrupted={'augmented_state_id':aid,'next_adjacency_offset':offset,'saved_edge_id':ei}
                        return
                    nid=len(states); aindex[nxt]=nid; states.append(nxt)
                    aparents.append([aid,ei]); cursors.append(0); at_node[nxt[0]].append(nid)
                else: nid=aindex[nxt]
                transitions.append([aid,nid,ei]); cursors[aid]+=1
                if created:
                    schedule(nid)
                    if test_control(nid):
                        augmented_interrupted={'augmented_state_id':aid,'next_adjacency_offset':cursors[aid]}
                        return
                if time.monotonic()>=deadline:
                    status='WALL_BOUND_DURING_AUGMENTED_PROPAGATION'
                    augmented_interrupted={'augmented_state_id':aid,'next_adjacency_offset':cursors[aid]}
                    return
            current_augmented=None

    while physical_queue and status=='RUNNING':
        if time.monotonic()>=deadline:
            status='WALL_BOUND_BEFORE_PHYSICAL_EXPANSION'; break
        source_id=physical_queue.popleft(); current_physical=source_id
        assert source_id not in completed
        children=children_of(nodes[source_id]); pending_children=children
        for child_index,(target,a,y) in enumerate(children):
            if time.monotonic()>=deadline:
                status='WALL_BOUND_DURING_PHYSICAL_EXPANSION'
                physical_interrupted={'node':source_id,'next_child_index':child_index}; break
            created=target not in index
            if created:
                if len(nodes)>=MAX_PHYSICAL:
                    status='PHYSICAL_STATE_BOUND'
                    physical_interrupted={'node':source_id,'next_child_index':child_index}; break
                nid=len(nodes); index[target]=nid; nodes.append(target)
                depths.append(depths[source_id]+1)
                parents.append({'from':source_id,'to':nid,'input':a,'output':y})
                physical_queue.append(nid); closures.append([]); closure_complete.append(False)
            else: nid=index[target]
            ei=len(edges); edges.append({'from':source_id,'to':nid,'input':a,'output':y})
            adjacency[source_id].append(ei)
            for aid in at_node[source_id]: schedule(aid)
            if created:
                ports,g,second=target
                if g==6:
                    for digit in range(10):
                        if time.monotonic()>=deadline:
                            centre_interrupted={'node':nid,'next_digit':digit}
                            status='WALL_BOUND_DURING_NEW_CENTRE_CHECK'; break
                        centre_checks+=1
                        if ((11,11),0) in physical.flush(ports,(),2*digit):
                            closures[nid].append(digit)
                if centre_interrupted:
                    physical_interrupted={'node':source_id,'next_child_index':child_index+1}; break
                closure_complete[nid]=True
        if status!='RUNNING': break
        completed.add(source_id); expansions+=1; pending_children=None; current_physical=None
        drain_augmented()
    if status=='RUNNING':
        drain_augmented()
        if status=='RUNNING':
            assert not physical_queue and not aq and len(completed)==len(nodes)
            status='FULL_PHYSICAL_GRAPH_CLOSED_NO_QUALIFYING_CENTRE'
    seconds=time.monotonic()-started
    report={
        'status':status,'verification':'NUMERICAL_ONLY_PENDING_LEAN',
        'started_at_utc':start_utc,'finished_at_utc':datetime.now(timezone.utc).isoformat(),
        'algorithm_seconds':seconds,'limits':{'physical':MAX_PHYSICAL,'augmented':MAX_AUGMENTED,'algorithm_wall_seconds':MAX_SECONDS},
        'clock':list(CLOCK),'source_triples':SOURCES,'coupled_second_memory_preserved':True,
        'physical_states':len(nodes),'physical_edges':len(edges),'completed_physical_states':len(completed),
        'queued_physical_states':len(physical_queue),'current_physical_state':current_physical,
        'physical_interrupted':physical_interrupted,'new_centre_digit_checks':centre_checks,
        'centre_interrupted':centre_interrupted,'augmented_states':len(states),
        'augmented_transitions':len(transitions),'queued_augmented_states':len(aq),
        'current_augmented_state':current_augmented,'augmented_interrupted':augmented_interrupted,
        'closing_nodes':[{'node':i,'digits':ds} for i,ds in enumerate(closures) if ds],
        'minimum_m':12,'source_half_length':'m+2','source_center':'some(2*d), d<10',
        'ordinary_target':'[11,11] ++ replicate m 0','flush_target':[11,11],'final_center':0,
        'residue_step':'(-r-a) mod11','centre_condition':'(r+d)%11=0',
        'physical_graph_closed':status=='FULL_PHYSICAL_GRAPH_CLOSED_NO_QUALIFYING_CENTRE',
        'new_inverse_or_W3_query':False,'old_graph_recomputed':False,'native_processes':0,
        'actual196_membership_claimed':False,'script_sha256':sha(Path(__file__)),
        'lean_spec_sha256':sha(ROOT/'BThirteenthComplementaryCenterSpec.lean.txt'),
    }
    data={'nodes':nodes,'edges':edges,'depths':depths,'parents':parents,'completed':sorted(completed),
          'physical_frontier':list(physical_queue),'physical_interrupted':physical_interrupted,
          'pending_physical_children':pending_children,'closing_digits':closures,
          'closure_complete':closure_complete,'centre_interrupted':centre_interrupted,
          'augmented_states':states,'augmented_parents':aparents,'augmented_transitions':transitions,
          'augmented_cursors':cursors,'augmented_frontier':list(aq),'augmented_interrupted':augmented_interrupted}
    for name,value in data.items(): write_gz(name,value)
    (OUT/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    (OUT/'witness.json').write_text(json.dumps(witness,indent=2)+'\n')
    print(json.dumps(report,indent=2))
    if witness:
        print(json.dumps({k:v for k,v in witness.items() if k not in
                         ('coefficient_rows','path','normalization_carries','normalized_output_columns')},indent=2))

if __name__=='__main__': main()
