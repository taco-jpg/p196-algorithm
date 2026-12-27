"""Source/API and saved-field packaging only; no mathematical evaluator runs."""
from pathlib import Path
import hashlib,json,re,shutil
R=Path('/workspace/scratch/494839441414');W=Path(__file__).parent
def pin(t):
 b=t.encode() if isinstance(t,str) else t
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,d):
 p=W/n;p.parent.mkdir(parents=True,exist_ok=True)
 s=json.dumps(d,ensure_ascii=False,indent=2)+'\n';p.write_text(s);return pin(s)
checks=[]
def check(n,v):
 checks.append({'id':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
def copy(src,dst):
 p=W/dst;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p);return pin(p.read_bytes())
base=R/'frontier_clock_zero_incoming_column'
old_api=json.loads((base/'COMPLETE_API.json').read_text())
old_graph=json.loads((base/'IMPORTS_AND_QUALIFICATIONS.json').read_text())
for f in ['COMPLETE_API.json','IMPORTS_AND_QUALIFICATIONS.json','REFERENCE_PINS.json','SOURCE_STATUS.json']:
 copy(base/f,'history/incoming/'+f)
for p in sorted((base/'reference').glob('*.lean.txt')):
 copy(p,'reference/'+p.name)
for name in ['ClockZeroIncomingColumnImage','ClockZeroIncomingColumnActual']:
 copy(base/'source'/f'{name}.lean.txt','reference/'+name+'.lean.txt')
copy(R/'root_native4_image_repair/source/ClockZeroIncomingColumnImage.lean.txt','reference/current_image_repair/ClockZeroIncomingColumnImage.lean.txt')
old_image=(W/'reference/ClockZeroIncomingColumnImage.lean.txt').read_text()
new_image=(W/'reference/current_image_repair/ClockZeroIncomingColumnImage.lean.txt').read_text()
check('image_repair_exact_one_simp_literal',old_image.replace('simp only [sourceWitness,inwardWitness,hz,↓reduceIte]','simp only [sourceWitness,inwardWitness,Nat.one_ne_zero,hz,↓reduceIte]')==new_image)
src=R/'frontier_third65_reopening_source_review/reference/original_third_program.js'
program_pin=copy(src,'reference/original_third_program.js')
check('exact_original_program',program_pin['git_blob']=='67be6e4ca720ac43d473fe632d8ef6e9cf9eca03')
program=src.read_text();begin=program.index(' function incomingContext(');end=program.index(' function allowedTriples(',begin)
block=program[begin:end]
check('output_only_key','const k=(x*19+y)*19+z;' in block)
check('first_witness_only','if(!ctx.tripleMap.has(k))ctx.tripleMap.set(k,' in block)
check('retained_source_witness_fields',all(x in block for x in ['extra21_12:a','extra21_13:b','extra21_14:d','eta21_15:eta']))
data_path=R/'root_third_column_execution/RESULT_DATA.json';raw=data_path.read_bytes();data=json.loads(raw)
check('exact_original_result',pin(raw)=={'git_blob':'178c001ffe5daaee40e45d1480488d3a064fe692','bytes':7068538,'sha256':'9f8a7dbbad074858104c95614e1ba623382402606885e8e80b492ca05a4ee333'})
ctx=next(c for c in data['incoming_contexts'] if c['id']==1)
matches=[(i,q) for i,q in enumerate(ctx['triples']) if (q['x22'],q['y22'],q['z22'])==(9,9,9)]
check('one_saved_output_witness',len(matches)==1)
ordinal,saved=matches[0]
check('saved_canonical_source',(saved['extra21_12'],saved['extra21_13'],saved['extra21_14'],saved['eta21_15'])==(4,4,9,1))
evidence=save('DEDUPLICATION_EVIDENCE.json',{'schema':'p196-incoming-output-dedup-port-gap-v1','original_program':program_pin,'complete_incoming_context_function':block,'function_pin':pin(block),'original_result':pin(raw),'saved_context':{k:v for k,v in ctx.items() if k!='triples'},'saved_output_index':ordinal,'saved_output_record':saved,'exact_defect_scope':'The key retains output triples and one source witness. It is sufficient for queries whose future depends only on the output triple and the same forced carry code, but it is not a complete cover of the next-column low/high ports.','local_counterexample':{'incoming_low':1,'incoming_high':0,'output_triple':[9,9,9],'saved_source':[4,4,9,1],'additional_source_examples':[[9,9,4,0],[9,9,9,0]],'final_ports_low_high':[[0,1],[0,0],[1,0]],'qualification':'Three local algebraic witnesses. No cap existence, future path, or original-root exclusion is inferred.'},'no_incoming_enumeration':True,'no_transition_or_query_calls':True,'original_classifications_unchanged':True})
def declarations(path,module):
 text=path.read_text();records=[]
 starts=list(re.finditer(r'(?m)^(theorem|def) ([A-Za-z0-9_]+)',text))
 for j,m in enumerate(starts):
  stop=starts[j+1].start() if j+1<len(starts) else len(text)
  tail=text[m.start():stop]
  cut=re.search(r'(?m)^(/--|#print axioms |end )',tail)
  if cut:tail=tail[:cut.start()]
  full=tail.rstrip();kind,name=m.group(1),m.group(2)
  sep=' := by\n' if kind=='theorem' else ' :=\n'
  at=full.index(sep);typ=full[:at];body=full[at+len(' := '):] if sep==' := by\n' else full[at+len(' :=\n'):]
  if kind=='theorem':check(name+'.proof_by',body.startswith('by\n'))
  check(name+'.exact_source_interval',text[m.start():m.start()+len(full)]==full)
  records.append({'module':module,'name':name,'kind':kind,'source':pin(text),'source_file':str(path.relative_to(W)),'start_byte':len(text[:m.start()].encode()),'end_byte':len(text[:m.start()+len(full)].encode()),'full':full,'type':typ,'body':body,'separator':sep,'full_pin':pin(full),'type_pin':pin(typ),'body_pin':pin(body)})
 return records
own=[];subjects=[]
for name in ['ClockZeroIncomingColumnPorts','ClockZeroIncomingColumnPortActual']:
 p=W/'source'/f'{name}.lean.txt';t=p.read_text();mod='P196.W20ScalarT240.'+name
 records=declarations(p,mod);own.extend(records)
 imports=re.findall(r'(?m)^import (\S+)$',t);prints=re.findall(r'(?m)^#print axioms (\S+)$',t)
 check(name+'.all_prints_resolve',all(x in {a['name'] for a in records} for x in prints))
 check(name+'.no_escape_tokens',not re.search(r'\b(sorry|axiom|unsafe|native_decide)\b',re.sub(r'/\-.*?\-/','',t,flags=re.S)))
 subjects.append({'module':mod,'file':str(p.relative_to(W)),'source':pin(t),'imports':imports,'printed_declarations':['W20ScalarT240.'+name+'.'+n for n in prints],'status':'NOT_INVOKED'})
called=[]
for r in old_api['own']:
 if r['name'] in ['admissible','image_necessary','edge_incoming_column_data']:
  called.append(r)
for r in old_api['called']:
 if r['name'] in ['clock','edgeB','capsB','lowCarry','highCarry']:
  called.append(r)
for r in called:
 source=base/r['source_file'];text=source.read_text()
 check('called_source.'+r['name'],pin(text)==r['source'])
 for field in ['full','type','body']:
  check('called_pin.'+r['name']+'.'+field,pin(r[field])==r[field+'_pin'])
 check('called_interval.'+r['name'],r['full'] in text)
 if r['module']=='P196.W20ScalarT240.ClockZeroIncomingColumnImage':
  check('repaired_image_called_interval.'+r['name'],r['full'] in new_image)
api=save('COMPLETE_API.json',{'schema':'p196-incoming-port-alternatives-complete-api-v1','status':'SOURCE_ONLY_NOT_INVOKED','own':own,'called':called,'standard_library':['Nat.add_assoc','List.all_eq_true','List.mem_range','Bool.and_eq_true','decide_eq_true_eq'],'no_generic_transport_duplication':True})
graph=dict(old_graph['imports'])
for r in subjects:graph[r['module']]=r['imports']
known=set(graph);unresolved=sorted({v for vs in graph.values() for v in vs if v.startswith('P196.') and v not in known})
check('all_imports_resolved',not unresolved)
order=[];active=set();done=set()
def visit(n):
 if n in done:return
 check('acyclic.'+n,n not in active);active.add(n)
 for m in graph[n]:
  if m in graph:visit(m)
 active.remove(n);done.add(n);order.append(n)
for n in graph:visit(n)
imports=save('IMPORTS_AND_QUALIFICATIONS.json',{'schema':'p196-incoming-port-alternatives-imports-v1','subjects':subjects,'imports':graph,'build_order':order,'unresolved':unresolved,'original_records':old_graph['original_records'],'old_full_descriptor':pin((base/'IMPORTS_AND_QUALIFICATIONS.json').read_bytes()),'inherited_source_history':old_graph['subjects'],'current_image_proof_repair':{'source':pin(new_image),'old_source':pin(old_image),'delta':'one Nat.one_ne_zero simp lemma; all called APIs byte-identical','status':'PARENT_OWNED_PROOF_REPAIR_NO_NATIVE_PROMOTION_IN_THIS_PACKET'},'counts':{'new_sources':2,'new_declarations':len(own),'new_prints':sum(len(x['printed_declarations']) for x in subjects),'graph_nodes':len(graph),'old_originals':len(old_graph['original_records'])},'current_execution_status':'NOT_OBSERVED_FOR_INHERITED_SUBJECTS; no inherited status is promoted','qualification':'Actual theorem returns the ports of the same physical rows. Converse witnesses are local cells only, never cap-existence claims.'})
argument=save('ARGUMENT.json',{'deduplication':evidence,'new_contract':'PortStep retains eta=(w+l)%2 and g=h or the exceptional w=9,l+h=1,g=l branch. ports_iff_cell_witness proves exact existential completeness for the same coefficient. ThreePorts composes three such cells through shared intermediate low/high ports.','actual_binding':'edge_port_step reuses edge_incoming_column_data; edge_three_column_ports applies it at j,j+1,j+2 on the same Q,R,t. The phase21 wrapper retains bases0/80/160 and explicit width15.','fourth_column_requirement':'An exhaustive fourth-column image must retain all ThreePorts final pairs or an equivalent actual-port cover. A chosen path/source lift is still only a chosen-path obstruction.','original_three_column_query':'Its future uses output triples and actual forced carry codes, not the discarded predecessor low exit. This packet does not invalidate or strengthen its existing classifications.','not_claimed':['actual cap existence for local witnesses','incoming-preimage table membership','future-path cover','original-root exclusion','native compilation'], 'native_invocations':0,'query_invocations':0,'incoming_enumeration_invocations':0})
comparison=save('AUTHOR_COMPARISON.json',{'status':'PASS_STATIC_SOURCE_AND_SAVED_FIELD_BINDINGS_ONLY','checks':checks,'count':len(checks),'own_declarations':len(own),'called_declarations':len(called),'arithmetic_proof_execution':0})
manifest=save('MANIFEST.json',{'schema':'p196-incoming-port-alternatives-manifest-v1','status':'SOURCE_READY_FOR_INDEPENDENT_PEER_NOT_INVOKED','subjects':subjects,'api':api,'imports':imports,'argument':argument,'deduplication_evidence':evidence,'comparison':comparison,'query_calls':0,'native_calls':0})
files=[{'path':str(p.relative_to(W)),**pin(p.read_bytes())}for p in sorted(W.rglob('*'))if p.is_file()and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
index=save('INDEX.json',{'schema':'p196-incoming-port-alternatives-index-v1','files':files})
handoff=save('HANDOFF.json',{'status':'COMPLETE_SOURCE_API_AND_SAVED_DEDUPLICATION_PACKET','manifest':manifest,'index':index,'api':api,'evidence':evidence,'subjects':subjects,'qualification':'No recurrence, enumeration, query, Lean, or native invocation. Independent source peer remains required.'})
print(json.dumps({'manifest':manifest,'index':index,'handoff':handoff,'subjects':subjects,'checks':len(checks),'declarations':len(own),'called':len(called)},indent=2))
