"""Independent data-to-Lean factoring review; no mathematical enumeration."""
from pathlib import Path
from collections import defaultdict
from datetime import datetime, timezone
import gzip, hashlib, json, re

r = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
s = (r/'BFourteenthComplementaryGrowthPrefix.lean.txt').read_text()
old = (r/'BFourteenthComplementaryGrowthPrefix.failed_bbf29545.lean.txt').read_text()
assert sha(r/'BFourteenthComplementaryGrowthPrefix.lean.txt') == '8b5c228a4917fb4f0ba754fe5bfe78a12dcc90230f87cb4d9f202d76e1e8a04d'
assert sha(r/'BFourteenthComplementaryGrowthPrefix.failed_bbf29545.lean.txt') == 'bbf29545a5efe1657ab50ab13394e117c57babe643463c980fe393356cc072bc'
assert sha(r/'BFourteenthComplementaryGrowthPrefix.ImportedAudit.lean.txt') == '7fdeea79c4faaabf3d872cc4e40f35e785634a85c519a261c69dae1eb603bb6a'
public = ['coupled_prefix_exact','next14_complete','four_column_physical_control','four_layer_counts_and_control']
headers = lambda t: re.findall(r'^theorem\s+(\w+)\s*([\s\S]*?)\s*:= by', t, re.M)
assert headers(s) == headers(old) and [x[0] for x in headers(s)] == public
norm = lambda t: re.sub(r'\s+', '', re.sub(r'^#print axioms .*\n', '', t, flags=re.M))
assert norm(s.split('theorem four_column_physical_control')[0]) == norm(old.split('theorem four_column_physical_control')[0])
assert re.findall(r'^#print axioms (\S+)', s, re.M) == public
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', s)
p = r.parent/'p196_fourteenth_complementary_growth_product/result'
assert sha(p/'layers.json.gz') == '342e0af3841f3cdd02a9585f796a78eb4e0818849079022e4292a8306abdc917'
assert sha(p/'edges.json.gz') == 'd416eac5c7f42e95aa95baa7378a8516a9ddf0b49c232d263676931b90e9aa63'
layers = json.loads(gzip.decompress((p/'layers.json.gz').read_bytes()))
edges = json.loads(gzip.decompress((p/'edges.json.gz').read_bytes()))
assert [len(l) for l in layers] == [1,8,64,152,912]
ports = {}
for n,a,b,c,d,e in re.findall(r'^private def (certificatePort\d+) : FState := ⟨(\d+),(\d+),(\d+),(-?\d+),(true|false)⟩$',s,re.M):
    ports[n] = [int(a),int(b),int(c),int(d),e=='true']
assert len(ports) == 36
states = {}
for n,ps,g,b in re.findall(r'^private def (certificateState\d+) : SearchState := ⟨⟨\[([^]]*)\],(\d+)⟩,(\d+)⟩$',s,re.M):
    states[n] = [[ports[x] for x in ps.split(',')],int(g),int(b)]
assert len(states) == 225
assert list(states.values()) == [x for layer in layers[:4] for x in layer]
for d in range(4):
    text = re.search(r'private def certificateLayer'+str(d)+r' : List SearchState :=\s*\[([^]]*)\]',s).group(1)
    assert [states[x] for x in text.split(',')] == layers[d]
children = defaultdict(list)
for edge in edges:
    d,i,j = edge['depth'],edge['source_index'],edge['target_index']
    assert edge['output'] == (11 if d<2 else 0)
    children[d,i].append(j)
assert len(edges) == 1136
certs = re.findall(r'^private theorem certificateNext\d+ : next14 (certificateState\d+) = \[([^]]*)\] := by\n  decide \+kernel$',s,re.M)
assert len(certs) == 73
offset = 0
for d in range(3):
    for i,_ in enumerate(layers[d]):
        name,cs = certs[offset+i]
        assert states[name] == layers[d][i]
        assert ([states[x] for x in cs.split(',')] if cs else []) == [layers[d+1][j] for j in children[d,i]]
    offset += len(layers[d])
counts = re.findall(r'^private theorem certificateCount\d+ : \(next14 (certificateState\d+)\).length = (\d+) := by\n  decide \+kernel$',s,re.M)
assert len(counts) == 152
for i,(name,k) in enumerate(counts):
    assert states[name] == layers[3][i] and int(k) == len(children[3,i])
assert sum(int(k) for _,k in counts) == 912
for d in range(4):
    assert [j for i in range(len(layers[d])) for j in children[d,i]] == list(range(len(layers[d+1])))
out = {'status':'SAVED_DATA_FACTORING_SOURCE_REVIEW_PASSED_NATIVE_PENDING',
       'reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
       'candidate_source_sha256':sha(r/'BFourteenthComplementaryGrowthPrefix.lean.txt'),
       'unchanged_full_audit_sha256':sha(r/'BFourteenthComplementaryGrowthPrefix.ImportedAudit.lean.txt'),
       'reviewer_script_sha256':sha(__file__), 'unchanged_public_types':4,
       'saved_ports_checked':36,'saved_parent_states_checked':225,
       'successor_list_certificates_checked':73,'successor_count_certificates_checked':152,
       'original_ordered_edges_checked':1136,'original_layer_counts':[1,8,64,152,912],
       'original_failed_declaration':'UNKNOWN','actual_native_failure':'out of memory',
       'proof_review':'Finite per-parent kernel certificates compose exact first-three layers and fourth-layer length; existing physical completeness supplies final control membership.',
       'physical_queries':0,'new_native_processes':0,'P196_verdict':'UNRESOLVED'}
dest=r/'root_source_review.json'; dest.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'receipt_sha256':sha(dest),'native':0}))
