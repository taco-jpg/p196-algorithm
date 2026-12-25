"""Factor existing saved data into small Lean certificates; no generator calls."""
from pathlib import Path
from collections import defaultdict
import gzip, hashlib, json, re, shutil, difflib

R = Path(__file__).resolve().parent
W = R.parent
E = W / 'nonfull_b_fourteenth_control_run51696656971/evidence'
P = W / 'p196_fourteenth_complementary_growth_product/result'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins = json.loads((E / 'pins.json').read_text())
module = next(x for x in pins['modules'] if x['module'].endswith('BFourteenthComplementaryGrowthPrefix'))
original = E / 'frozen_packet' / module['source_file']
audit = E / 'frozen_packet' / module['audit_file']
assert sha(original) == module['source_sha256'] == 'bbf29545a5efe1657ab50ab13394e117c57babe643463c980fe393356cc072bc'
assert sha(audit) == module['audit_sha256'] == '7fdeea79c4faaabf3d872cc4e40f35e785634a85c519a261c69dae1eb603bb6a'
assert sha(P / 'layers.json.gz') == '342e0af3841f3cdd02a9585f796a78eb4e0818849079022e4292a8306abdc917'
assert sha(P / 'edges.json.gz') == 'd416eac5c7f42e95aa95baa7378a8516a9ddf0b49c232d263676931b90e9aa63'
layers = json.loads(gzip.decompress((P / 'layers.json.gz').read_bytes()))
edges = json.loads(gzip.decompress((P / 'edges.json.gz').read_bytes()))
assert [len(x) for x in layers] == [1,8,64,152,912] and len(edges) == 1136
children = defaultdict(list)
for edge in edges:
    d, i, j = edge['depth'], edge['source_index'], edge['target_index']
    assert 0 <= d < 4 and 0 <= i < len(layers[d]) and 0 <= j < len(layers[d+1])
    assert edge['output'] == (11 if d < 2 else 0)
    children[d,i].append(j)
for d in range(4):
    assert [j for i in range(len(layers[d])) for j in children[d,i]] == list(range(len(layers[d+1])))

key = lambda x: json.dumps(x,separators=(',',':'))
states = [s for layer in layers[:4] for s in layer]
assert len(states) == len({key(s) for s in states}) == 225
sid = {key(s): i for i,s in enumerate(states)}
ports = []
pid = {}
for state in states:
    assert len(state[0]) == 14
    for port in state[0]:
        if key(port) not in pid:
            pid[key(port)] = len(ports); ports.append(port)
sn = lambda i: f'certificateState{i:03d}'
pn = lambda i: f'certificatePort{i:02d}'
lst = lambda xs: '[' + ','.join(xs) + ']'
parts = ['''/-! Small private certificates factor the saved exact prefix layers.
No new successor census is used to produce these literals. Each parent query
is checked independently by the Lean kernel; fourth-layer membership uses
the physical witness, not another complete fourth-layer reduction. -/''']
for i,p in enumerate(ports):
    h,lo,hi,delay,started=p
    assert h in (0,1) and lo in (0,1) and hi in (0,1) and -1 <= delay <= 9 and type(started) is bool
    parts.append(f'private def {pn(i)} : FState := ⟨{h},{lo},{hi},{delay},{str(started).lower()}⟩')
for i,(ps,g,b) in enumerate(states):
    parts.append(f'private def {sn(i)} : SearchState := ⟨⟨{lst(pn(pid[key(p)]) for p in ps)},{g}⟩,{b}⟩')
for d in range(4):
    parts.append(f'private def certificateLayer{d} : List SearchState :=\n  {lst(sn(sid[key(s)]) for s in layers[d])}')
exact_names = {}
for d in range(3):
    for i,s in enumerate(layers[d]):
        n=sid[key(s)]; name=f'certificateNext{n:03d}'; exact_names[d,i]=name
        cs=lst(sn(sid[key(layers[d+1][j])]) for j in children[d,i])
        parts.append(f'private theorem {name} : next14 {sn(n)} = {cs} := by\n  decide +kernel')
count_names=[]
for i,s in enumerate(layers[3]):
    n=sid[key(s)];name=f'certificateCount{n:03d}';count_names.append(name)
    parts.append(f'private theorem {name} : (next14 {sn(n)}).length = {len(children[3,i])} := by\n  decide +kernel')
parts.append('private theorem certificate_layer0 : layers14 0 = certificateLayer0 := by\n  decide +kernel')
for d in range(1,4):
    rules=[f'certificateLayer{d-1}',f'certificateLayer{d}','List.flatMap_cons','List.flatMap_nil']
    rules += [exact_names[d-1,i] for i in range(len(layers[d-1]))]
    rules += ['List.cons_append','List.nil_append']
    parts.append(f'private theorem certificate_layer{d} : layers14 {d} = certificateLayer{d} := by\n'
      f'  calc\n    layers14 {d} = (layers14 {d-1}).flatMap next14 := rfl\n'
      f'    _ = certificateLayer{d-1}.flatMap next14 :=\n'
      f'      congrArg (fun xs : List SearchState => xs.flatMap next14) certificate_layer{d-1}\n'
      f'    _ = certificateLayer{d} := by\n      simp only ['+',\n        '.join(rules)+']')
rules=['certificateLayer3','List.flatMap_cons','List.flatMap_nil','List.length_append','List.length_nil']+count_names
parts.append('private theorem certificate_layer4_length : (layers14 4).length = 912 := by\n'
  '  calc\n    (layers14 4).length = ((layers14 3).flatMap next14).length := rfl\n'
  '    _ = (certificateLayer3.flatMap next14).length :=\n'
  '      congrArg (fun xs : List SearchState => (xs.flatMap next14).length) certificate_layer3\n'
  '    _ = 912 := by\n      simp only ['+',\n        '.join(rules)+'] <;> decide +kernel')
factored='\n\n'.join(parts)+'\n\n'

s=original.read_text()
names=['coupled_prefix_exact','next14_complete','four_column_physical_control','four_layer_counts_and_control']
for name in names:
    s=s.replace('#print axioms '+name+'\n','')
s=s.replace('\ndef inputs14','\n#print axioms coupled_prefix_exact\n\ndef inputs14',1)
s=s.replace('\ndef layers14','\n#print axioms next14_complete\n\ndef layers14',1)
old_physical='''  simp [initial14,clock14,List.map_cons,List.map_nil,
    controlPorts1,controlPorts2,controlPorts3,controlPorts4,
    PhysicalStep,Transition,initial,nextState,emit]
'''
new_physical='''  refine ⟨?_,?_,?_,?_⟩
  · simp [initial14,clock14,List.map_cons,List.map_nil,controlPorts1,
      PhysicalStep,Transition,initial,nextState,emit]
  · simp [controlPorts1,controlPorts2,PhysicalStep,Transition,nextState,emit]
  · simp [controlPorts2,controlPorts3,PhysicalStep,Transition,nextState,emit]
  · simp [controlPorts3,controlPorts4,PhysicalStep,Transition,nextState,emit]

#print axioms four_column_physical_control
'''
assert s.count(old_physical)==1
s=s.replace(old_physical,new_physical,1)
marker='/-- Exact finite diagnostic with the coupled source choices preserved. -/'
assert s.count(marker)==1
s=s.replace(marker,factored+marker,1)
old_final='''theorem four_layer_counts_and_control :
    (List.range 5).map (fun k => (layers14 k).length) = [1,8,64,152,912] ∧
      (⟨⟨controlPorts4,4⟩,0⟩ : SearchState) ∈ layers14 4 := by
  decide +kernel
'''
new_final='''theorem four_layer_counts_and_control :
    (List.range 5).map (fun k => (layers14 k).length) = [1,8,64,152,912] ∧
      (⟨⟨controlPorts4,4⟩,0⟩ : SearchState) ∈ layers14 4 := by
  constructor
  · have h0 : (layers14 0).length = 1 :=
      (congrArg List.length certificate_layer0).trans (by decide +kernel)
    have h1 : (layers14 1).length = 8 :=
      (congrArg List.length certificate_layer1).trans (by decide +kernel)
    have h2 : (layers14 2).length = 64 :=
      (congrArg List.length certificate_layer2).trans (by decide +kernel)
    have h3 : (layers14 3).length = 152 :=
      (congrArg List.length certificate_layer3).trans (by decide +kernel)
    change [(layers14 0).length,(layers14 1).length,(layers14 2).length,
      (layers14 3).length,(layers14 4).length] = [1,8,64,152,912]
    simp only [h0,h1,h2,h3,certificate_layer4_length]
  · change (⟨⟨controlPorts4,4⟩,0⟩ : SearchState) ∈ (layers14 3).flatMap next14
    apply List.mem_flatMap.mpr
    refine ⟨⟨⟨controlPorts3,3⟩,0⟩,?_,?_⟩
    · rw [certificate_layer3] <;> decide +kernel
    · have h := next14_complete ⟨⟨controlPorts3,3⟩,0⟩ ⟨controlPorts4,4⟩ 2 0
        (by decide +kernel) four_column_physical_control.2.2.2
        (by decide +kernel) (by decide +kernel)
      change (⟨⟨controlPorts4,4⟩,0⟩ : SearchState) ∈
        next14 ⟨⟨controlPorts3,3⟩,0⟩ at h
      exact h

#print axioms four_layer_counts_and_control
'''
assert s.count(old_final)==1
s=s.replace(old_final,new_final,1)
for name in names:
    header=lambda text:re.search(r'theorem '+name+r'\b(.*?) := by',text,re.S).group(1)
    assert header(s)==header(original.read_text()),name
assert re.findall(r'^import (\S+)',s,re.M)==module['imports']
assert re.findall(r'^theorem (\w+)',s,re.M)==names
assert re.findall(r'^#print axioms (\S+)',s,re.M)==names
out=R/'BFourteenthComplementaryGrowthPrefix.lean.txt';out.write_text(s)
shutil.copyfile(original,R/'BFourteenthComplementaryGrowthPrefix.failed_bbf29545.lean.txt')
shutil.copyfile(audit,R/'BFourteenthComplementaryGrowthPrefix.ImportedAudit.lean.txt')
(R/'factoring.patch').write_text(''.join(difflib.unified_diff(original.read_text().splitlines(True),s.splitlines(True),fromfile='actual_failed_bbf29545',tofile='saved_parent_factoring')))
data={'schema':'p196-r13-fourteenth-oom-source-factoring-v1','status':'SOURCE_ONLY_NATIVE_PENDING','original_failed_run':51696656971,'original_failed_source_sha256':sha(original),'candidate_source_sha256':sha(out),'unchanged_full_audit_sha256':sha(audit),'generator_sha256':sha(__file__),'saved_layers_sha256':sha(P/'layers.json.gz'),'saved_edges_sha256':sha(P/'edges.json.gz'),'counts':[len(x) for x in layers],'stored_parent_states':len(states),'stored_port_literals':len(ports),'private_successor_list_certificates':73,'private_successor_length_certificates':152,'maximum_saved_children_per_parent':max(len(v) for v in children.values()),'all_four_public_headers_and_imports_unchanged':True,'physical_transition_evaluations':0,'inverse_queries':0,'native_processes':0,'scope':'Factor one failed module only. Saved numerical data are proof candidates until the private kernel certificates pass. Actual failing declaration remains unknown; source splits physical witnesses and whole-layer reductions without changing public claims.'}
(R/'factoring_receipt.json').write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps({'source_sha256':sha(out),'source_bytes':out.stat().st_size,'receipt_sha256':sha(R/'factoring_receipt.json'),'parents':len(states),'ports':len(ports),'native':0}))
