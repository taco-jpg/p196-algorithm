"""Independent committed-data replay only: no generator import or evaluation."""
from pathlib import Path
from collections import Counter
from array import array
from datetime import datetime, timezone
import argparse, copy, hashlib, json, resource, struct

ROOT = Path(__file__).resolve().parents[1]
BASE, OUT = ROOT / 'identity_base', ROOT / 'physical_window_1'
EDGE = struct.Struct('<IIBB')
resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def load(p):
    return json.loads(Path(p).read_text())

def u32(data):
    return list(struct.unpack('<' + 'I' * (len(data) // 4), data))

def node_ok(key, count):
    assert len(key) == count + 1 and key[-1] <= 6
    assert all(b <= 175 for b in key[:-1])

parser=argparse.ArgumentParser()
parser.add_argument('--manifest-sha256',required=True)
parser.add_argument('--report-sha256',required=True)
parser.add_argument('--previous-review',type=Path,required=True)
parser.add_argument('--previous-sha256',required=True)
parser.add_argument('--receipt',type=Path,required=True)
args=parser.parse_args()
assert not args.receipt.exists(), 'Preserve prior review receipts'
assert digest(args.previous_review)==args.previous_sha256
previous=load(args.previous_review)
assert previous['status']=='PASS_DATA_REPLAY_ONLY'
assert digest(OUT/'manifest.json')==args.manifest_sha256
assert digest(OUT/'report.json')==args.report_sha256
previous_checked=False
identity = load(ROOT / 'identity_receipt.json')
assert identity['status'] == 'IDENTITY_ROUNDTRIP_PASSED_NO_GENERATION'
for name, item in identity['files'].items():
    p = BASE / name
    assert p.stat().st_size == item['bytes'] and digest(p) == item['sha256'], name
manifest, report = load(OUT / 'manifest.json'), load(OUT / 'report.json')
assert digest(ROOT / 'continue_physical.py') == manifest['driver_sha256'] == 'aa261af816987b9090f02f9bee5086ffda854020029158aeceabcfe51f21e189'
assert digest(ROOT / 'driver_pins.json') == manifest['pins_sha256'] == '9f778aa0722866ed7f9af0e1afd2e47866209daba1442c3ba2ad4602dabacff9'
assert digest(ROOT / 'identity_receipt.json') == manifest['base_identity_sha256'] == '31f4324a85ee0e6a0fe4ecd8b5ca62818edcddecb2efe2d8a392d63ee49e1884'
pins = load(ROOT / 'driver_pins.json')
for name, item in pins['prepared_files'].items():
    assert digest(ROOT / name) == item['sha256'], name

raw_nodes = (BASE / 'nodes13.bin').read_bytes()
nodes = [raw_nodes[i:i+14] for i in range(0, len(raw_nodes), 14)]
index = {k: i for i, k in enumerate(nodes)}
assert len(nodes) == len(index) == 169933
base_nodes=len(nodes)
parents=bytearray((BASE/'parents13.bin').read_bytes())
depths=u32((BASE/'depths13.bin').read_bytes())
centre_masks=list(struct.unpack('<'+'H'*len(nodes),(BASE/'closure_masks13.bin').read_bytes()))
centre_done=bytearray((BASE/'closure_done13.bin').read_bytes())
created_count=0
edges = bytearray((BASE / 'edges13.bin').read_bytes())
assert len(edges) == 266304 * 10
completed = bytearray((BASE / 'completed13.bin').read_bytes())
assert sum(completed) == 117026 and completed == bytearray([1] * 117026 + [0] * 52907)
frontier = u32((BASE / 'frontier13.bin').read_bytes())
assert frontier == list(range(117026, 169933))
old_nodes_bytes = (BASE / 'nodes12.bin').read_bytes()
old_index = {old_nodes_bytes[i:i+13]: i // 13 for i in range(0, len(old_nodes_bytes), 13)}
old_completed = (BASE / 'completed12.bin').read_bytes()
base_cache = set()
with (BASE / 'cache12.bin').open('rb') as f:
    while key := f.read(14):
        assert len(key) == 14 and key not in base_cache
        n = struct.unpack('<I', f.read(4))[0]
        assert len(f.read(14 * n)) == 14 * n
        base_cache.add(key)
assert len(base_cache) == 905
cache = {}
child_records = {}
frontier_head = 0
prev_hash, prev_state = None, None
reasons, operations = Counter(), Counter()
last_time = None
referenced_cache, referenced_children = set(), set()

def children(active):
    if active['children_file'] is None:
        assert active['children_count'] == 0 and active['children_sha256'] is None
        return b''
    name = active['children_file']
    if name not in child_records:
        assert name.startswith('children/')
        data = (OUT / name).read_bytes()
        assert hashlib.sha256(data).hexdigest() == active['children_sha256']
        assert len(data) == 16 * active['children_count']
        for off in range(0, len(data), 16):
            node_ok(data[off:off+14], 13)
            assert data[off+14] <= 18 and data[off+15] <= 18
        child_records[name] = data
    referenced_children.add(name)
    data = child_records[name]
    assert hashlib.sha256(data).hexdigest() == active['children_sha256']
    assert len(data) == 16 * active['children_count']
    return data

for seq in range(1, manifest['sequence'] + 1):
    p = OUT / 'journal' / f'{seq:08d}.json'
    row = load(p)
    assert row['schema'] == 'p196-r13-physical-delta-v1'
    assert row['sequence'] == seq and row['previous_sha256'] == prev_hash
    at = datetime.fromisoformat(row['at_utc'])
    assert last_time is None or at >= last_time
    last_time = at
    state = row['state']; active = state['active']; reason = row['reason']
    reasons[reason] += 1
    if prev_state is not None:
        assert state['new_completed'] >= prev_state['new_completed']
        for k, value in prev_state['counters'].items():
            assert state['counters'][k] >= value, (seq, k)
    if active is not None:
        assert active['phase'] in ('build', 'apply')
        assert 0 <= active['input_index'] <= 19 and active['branch_index'] >= 0
        assert 0 <= active['next_child'] <= active['children_count']
        children(active)
    for event in row['events']:
        op = event['op']; operations[op] += 1
        if op == 'begin':
            assert reason == 'begin_retained_unexpanded_source'
            assert prev_state['active'] is None
            source = event['source']
            assert source == frontier[frontier_head] and source >= 117026
            assert not completed[source] and nodes[source][-1] >= 4
            frontier_head += 1
            assert active == {'source': source, 'phase': 'build', 'input_index': 0,
                'branch_index': 0, 'children_file': None, 'children_sha256': None,
                'children_count': 0, 'next_child': 0, 'centre': None}
        elif op == 'cache':
            assert reason == 'complete_component_answer_before_consumption'
            assert active == prev_state['active'] and active['phase'] == 'build'
            name = event['file']; data = load(OUT / name)
            assert digest(OUT / name) == event['sha256']
            key, answer = bytes.fromhex(data['key']), bytes.fromhex(data['answer'])
            assert key.hex() == event['key'] and name == f'cache/{key.hex()}.json'
            assert key not in cache and key not in base_cache
            assert data['complete'] is True and data['schema'] == 'complete-original12-answer-v1'
            assert data['physical_binding'] == pins['physical_binding']
            assert hashlib.sha256(answer).hexdigest() == data['answer_sha256']
            node_ok(key[:13], 12)
            assert len(key) == 14 and key[13] <= 18 and key[12] >= 4
            old = old_index.get(key[:13])
            assert old is None or not old_completed[old]
            assert len(answer) % 14 == 0 and len(answer) // 14 <= 4096
            for off in range(0, len(answer), 14):
                node_ok(answer[off:off+13], 12)
                assert answer[off+13] <= 18
            cache[key] = answer
            referenced_cache.add(name)
        elif op == 'edge':
            assert reason == 'physical_child_and_optional_centre_start'
            before = prev_state['active']
            assert before['phase'] == active['phase'] == 'apply'
            assert before['centre'] is None
            source, target = event['source'], event['target']
            assert source == before['source'] == active['source'] and not completed[source]
            data = children(before); off = 16 * before['next_child']
            assert off < len(data)
            key = data[off:off+14]
            assert data[off+14:off+16] == bytes([event['input'], event['output']])
            record=EDGE.pack(source,target,event['input'],event['output'])
            expected_active=copy.deepcopy(before);expected_active['next_child']+=1
            assert type(event['created']) is bool
            if event['created']:
                assert target==len(nodes) and key not in index and bytes.fromhex(event['key'])==key
                node_ok(key,13)
                index[key]=target;nodes.append(key)
                parents.extend(record);depths.append(depths[source]+1)
                completed.append(0);frontier.append(target)
                centre_masks.append(0);centre_done.append(key[-1]!=6)
                created_count+=1
                if key[-1]==6:expected_active['centre']={'node':target,'next_digit':0,'mask':0}
            else:
                assert 'key' not in event and target==index[key]
            assert active==expected_active
            edges.extend(record)
        elif op=='centre':
            assert reason=='completed_original_centre_digit'
            before=prev_state['active'];job=before['centre']
            node=event['node'];digit=job['next_digit']
            assert before['phase']=='apply' and job['node']==node and 0<=digit<10
            assert nodes[node][-1]==6 and not centre_done[node]
            assert centre_masks[node]==job['mask']
            assert event['mask'] in (job['mask'],job['mask']|(1<<digit))
            assert type(event['done']) is bool and event['done']==(digit==9)
            expected_active=copy.deepcopy(before)
            expected_active['centre']=None if digit==9 else {'node':node,'next_digit':digit+1,'mask':event['mask']}
            assert active==expected_active
            centre_masks[node]=event['mask'];centre_done[node]=event['done']
        elif op == 'complete':
            assert reason == 'source_fully_completed'
            before = prev_state['active']; source = event['source']
            assert before['source'] == source and before['phase'] == 'apply'
            assert before['input_index'] == 19 and before['branch_index'] == 0
            assert before['next_child'] == before['children_count'] and before['centre'] is None
            assert not completed[source] and active is None
            completed[source] = 1
            assert state['new_completed'] == prev_state['new_completed'] + 1
        else:
            raise AssertionError(('Unknown committed event', op))
    if reason in ('complete_children_before_assignment', 'partial_children_generation'):
        assert not row['events']
        before = prev_state['active']
        assert before['source'] == active['source'] and before['phase'] == 'build'
        assert (active['input_index'], active['branch_index']) >= (before['input_index'], before['branch_index'])
        assert children(active).startswith(children(before)) and active['next_child'] == 0
        if reason == 'complete_children_before_assignment':
            assert active['phase'] == 'apply' and active['input_index'] == 19 and active['branch_index'] == 0
        else:
            assert active['phase'] == 'build'
    expected_counts = {'nodes': len(nodes), 'edges': len(edges) // 10,
        'completed': 117026 + state['new_completed'], 'frontier': len(frontier) - frontier_head,
        'cache12_keys': 905, 'cache12_empty': 895, 'complete_new12_cache_keys': len(cache)}
    assert row['counts'] == expected_counts
    assert state['counters']['new12_queries_completed']==len(cache)
    assert state['counters']['centre_digit_checks']==operations['centre']
    assert state['new_completed']==operations['complete']
    if reason not in ('complete_children_before_assignment','partial_children_generation') and not row['events']:
        assert reason in ('bounded_window_started','bounded_window_stopped')
        assert active==(None if prev_state is None else prev_state['active'])
    if reason!='bounded_window_started':assert len(row['events'])<=1
    prev_hash,prev_state=digest(p),state
    if seq==previous['journal_records']:
        assert prev_hash==previous['journal_head_sha256'] and expected_counts==previous['replayed_counts']
        assert hashlib.sha256(edges).hexdigest()==previous['ordered_edge_stream_sha256']
        assert hashlib.sha256(completed).hexdigest()==previous['completed_mask_sha256']
        assert hashlib.sha256(struct.pack('<'+'I'*(len(frontier)-frontier_head),*frontier[frontier_head:])).hexdigest()==previous['frontier_tail_sha256']
        assert active==previous['pending']
        previous_checked=True

assert previous_checked
assert len(list((OUT/'journal').glob('*.json')))==manifest['sequence']
assert prev_hash==manifest['head_sha256']==report['journal_head_sha256']
assert manifest['sequence']==report['journal_head_sequence']
assert prev_state==manifest['state'] and expected_counts==manifest['counts']==report['counts']
assert report['pending']==prev_state['active'] and report['counters']==prev_state['counters']
assert report['newly_completed_sources']==operations['complete']
assert len(nodes)==base_nodes+created_count and len(edges)//10==266304+operations['edge']
assert len(nodes)==len(index)==len(depths)==len(completed)==len(centre_masks)==len(centre_done)
assert len(parents)==10*len(nodes) and sum(completed)==117026+operations['complete']
tail=frontier[frontier_head:]
assert len(tail)==len(set(tail))
expected_unfinished=set(tail)
if report['pending'] is not None:expected_unfinished.add(report['pending']['source'])
assert expected_unfinished=={i for i,v in enumerate(completed) if not v}
assert referenced_cache=={str(p.relative_to(OUT)) for p in (OUT/'cache').glob('*.json')}
assert referenced_children=={str(p.relative_to(OUT)) for p in (OUT/'children').glob('*.bin')}
assert b''.join(nodes[:base_nodes])==raw_nodes
assert bytes(parents[:base_nodes*10])==(BASE/'parents13.bin').read_bytes()
assert struct.pack('<'+'I'*base_nodes,*depths[:base_nodes])==(BASE/'depths13.bin').read_bytes()
assert struct.pack('<'+'H'*base_nodes,*centre_masks[:base_nodes])==(BASE/'closure_masks13.bin').read_bytes()
assert bytes(centre_done[:base_nodes])==(BASE/'closure_done13.bin').read_bytes()
unchanged=['nodes13.bin','depths13.bin','parents13.bin','closure_masks13.bin','closure_done13.bin']
for name in unchanged:assert digest(BASE/name)==identity['files'][name]['sha256']
closing=[{'node':i,'digits':[d for d in range(10) if mask&(1<<d)]} for i,mask in enumerate(centre_masks) if mask]
unfinished_centres=[i for i,v in enumerate(centre_done) if not v]
assert closing==report['closing_nodes'] and unfinished_centres==report['unfinished_centres']
job=None if report['pending'] is None else report['pending']['centre']
assert unfinished_centres==([] if job is None else [job['node']])
if job is not None:assert job['mask']==centre_masks[job['node']] and 0<=job['next_digit']<10
assert report['physical_graph_closed']==(report['status']=='FULL_PHYSICAL_GRAPH_CLOSED')
if report['physical_graph_closed']:assert not expected_unfinished
for name in ['native_processes','numeric_orbit_evaluations','inverse_queries','augmented_tuple_states_created','retained_completed13_sources_reexpanded','retained_completed12_sources_requeried']:
    assert report[name]==0
assert report['actual196_membership_claimed'] is False and report['mathematical_acceptance_claimed'] is False
assert report['limits']=={'address_space_bytes':512*1024**2,'algorithm_seconds':20,'newly_completed_sources':5000,'pure_cache_sizes':[2048,8,8],'total_edges':400000,'total_nodes':250000}

receipt = {
    'schema': 'p196-r13-independent-committed-window-review-v2',
    'previous_review_sha256':args.previous_sha256,'previous_journal_boundary_verified':previous['journal_records'],
    'status': 'PASS_DATA_REPLAY_ONLY', 'at_utc': datetime.now(timezone.utc).isoformat(),
    'review_script_sha256': digest(__file__), 'driver_sha256': manifest['driver_sha256'],
    'pins_sha256': manifest['pins_sha256'], 'identity_sha256': manifest['base_identity_sha256'],
    'manifest_sha256': digest(OUT / 'manifest.json'), 'report_sha256': digest(OUT / 'report.json'),
    'journal_records': manifest['sequence'], 'journal_head_sha256': prev_hash,
    'reason_counts': dict(reasons), 'event_counts': dict(operations), 'replayed_counts': expected_counts,
    'ordered_edge_stream_sha256': hashlib.sha256(edges).hexdigest(),
    'completed_mask_sha256': hashlib.sha256(completed).hexdigest(),
    'frontier_tail_sha256': hashlib.sha256(struct.pack('<' + 'I' * (len(frontier)-frontier_head), *frontier[frontier_head:])).hexdigest(),
    'unchanged_base_node_parent_depth_center_records': {name:digest(BASE/name) for name in unchanged},
    'new_nodes':created_count,'node_stream_sha256':hashlib.sha256(b''.join(nodes)).hexdigest(),
    'parents_sha256':hashlib.sha256(parents).hexdigest(),
    'depths_sha256':hashlib.sha256(struct.pack('<'+'I'*len(depths),*depths)).hexdigest(),
    'centre_masks_sha256':hashlib.sha256(struct.pack('<'+'H'*len(centre_masks),*centre_masks)).hexdigest(),
    'centre_done_sha256':hashlib.sha256(centre_done).hexdigest(),
    'unfinished_centres':unfinished_centres,
    'complete_new_cache_answers': len(cache), 'empty_new_cache_answers': sum(not a for a in cache.values()),
    'new_cache_answer_records': sum(len(a)//14 for a in cache.values()),
    'child_files_verified': len(referenced_children), 'pending': report['pending'],
    'closing_nodes': closing,
    'scope': 'Every committed hash-chain event, saved child order, graph identities, cache bytes, masks and cursors replayed. No physical answer is regenerated. Orphan cache adoption is deliberately rejected pending separate provenance review.',
    'generator_imports': 0, 'transition_evaluations': 0, 'orbit_evaluations': 0,
    'native_processes': 0, 'new_research_searches': 0,
    'peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
}
target=args.receipt
target.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': receipt['status'], 'receipt': str(target), 'sha256': digest(target),
                  'events': dict(operations), 'peak_rss_kib': receipt['peak_rss_kib']}))
