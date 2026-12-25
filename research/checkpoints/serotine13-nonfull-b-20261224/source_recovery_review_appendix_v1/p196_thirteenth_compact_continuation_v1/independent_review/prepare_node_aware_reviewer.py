"""Derive a separate node/centre-aware saved-data reviewer; no data query."""
from pathlib import Path
import ast
root=Path(__file__).resolve().parent
s=(root/'replay_window_1.py').read_text()
def replace(old,new):
 global s
 assert s.count(old)==1,(old[:80],s.count(old))
 s=s.replace(old,new)
replace('import hashlib, json, resource, struct','import argparse, copy, hashlib, json, resource, struct')
replace("identity = load(ROOT / 'identity_receipt.json')",'''parser=argparse.ArgumentParser()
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
identity = load(ROOT / 'identity_receipt.json')''')
replace("assert len(nodes) == len(index) == 169933",'''assert len(nodes) == len(index) == 169933
base_nodes=len(nodes)
parents=bytearray((BASE/'parents13.bin').read_bytes())
depths=u32((BASE/'depths13.bin').read_bytes())
centre_masks=list(struct.unpack('<'+'H'*len(nodes),(BASE/'closure_masks13.bin').read_bytes()))
centre_done=bytearray((BASE/'closure_done13.bin').read_bytes())
created_count=0''')
replace("        assert active['centre'] is None  # Actual window creates no new node.\n",'')
replace("            assert event['created'] is False  # Verified actual case, not a generic assumption.\n", "            assert before['centre'] is None\n")
replace("            assert target == index[key] and data[off+14:off+16] == bytes([event['input'], event['output']])\n            expected_active = dict(before); expected_active['next_child'] += 1\n            assert active == expected_active\n            edges.extend(EDGE.pack(source, target, event['input'], event['output']))",'''            assert data[off+14:off+16] == bytes([event['input'], event['output']])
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
            centre_masks[node]=event['mask'];centre_done[node]=event['done']''')
replace("        else:\n            raise AssertionError(('Unexpected actual event', op))", "        else:\n            raise AssertionError(('Unknown committed event', op))")
replace("    assert state['counters']['new12_queries_completed'] == len(cache)\n    prev_hash, prev_state = digest(p), state",'''    assert state['counters']['new12_queries_completed']==len(cache)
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
        previous_checked=True''')
start=s.index("assert len(list((OUT / 'journal').glob('*.json')))")
end=s.index('\nreceipt = {',start)
s=s[:start]+'''assert previous_checked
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
''' +s[end:]
replace("'schema': 'p196-r13-independent-committed-window-review-v1',", "'schema': 'p196-r13-independent-committed-window-review-v2',\n    'previous_review_sha256':args.previous_sha256,'previous_journal_boundary_verified':previous['journal_records'],")
replace("'unchanged_node_parent_depth_center_records': {name: digest(BASE / name) for name in unchanged},", "'unchanged_base_node_parent_depth_center_records': {name:digest(BASE/name) for name in unchanged},\n    'new_nodes':created_count,'node_stream_sha256':hashlib.sha256(b''.join(nodes)).hexdigest(),\n    'parents_sha256':hashlib.sha256(parents).hexdigest(),\n    'depths_sha256':hashlib.sha256(struct.pack('<'+'I'*len(depths),*depths)).hexdigest(),\n    'centre_masks_sha256':hashlib.sha256(struct.pack('<'+'H'*len(centre_masks),*centre_masks)).hexdigest(),\n    'centre_done_sha256':hashlib.sha256(centre_done).hexdigest(),\n    'unfinished_centres':unfinished_centres,")
replace("target = Path(__file__).with_name('physical_window_1_data_review.json')", "target=args.receipt")
replace("'scope': 'Every committed hash-chain event, saved child order, cache bytes, IDs, masks and cursors replayed. Physical transition truth and answer completeness rely on the frozen generator and Lean specification, not on this data audit.'", "'scope': 'Every committed hash-chain event, saved child order, graph identities, cache bytes, masks and cursors replayed. No physical answer is regenerated. Orphan cache adoption is deliberately rejected pending separate provenance review.'")
ast.parse(s)
p=root/'replay_committed_window.py'
assert not p.exists()
p.write_text(s)
print({'created':str(p),'bytes':len(s.encode())})
