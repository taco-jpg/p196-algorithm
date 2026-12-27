from pathlib import Path
import hashlib, json, re, shutil
BASE=Path('/workspace/scratch/494839441414')
AUTHOR=BASE/'semantic_incoming_port_alternatives'
OUT=BASE/'frontier_incoming_port_alternatives_review'
def pin(value):
 b=value.encode() if isinstance(value,str) else value
 return {'git_blob':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(path,value):
 path.parent.mkdir(parents=True,exist_ok=True)
 s=json.dumps(value,ensure_ascii=False,indent=2)+'\n';path.write_text(s);return pin(s)
def copy_file(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
checks=[]
def check(name,condition,evidence=None):
 checks.append({'name':name,'pass':bool(condition),**({'evidence':evidence} if evidence is not None else {})});assert condition,name
index=json.loads((AUTHOR/'INDEX.json').read_text())
api=json.loads((OUT/'history/current-author/COMPLETE_API.json').read_text())
imports=json.loads((AUTHOR/'IMPORTS_AND_QUALIFICATIONS.json').read_text())
manifest=json.loads((AUTHOR/'MANIFEST.json').read_text())
handoff=json.loads((AUTHOR/'HANDOFF.json').read_text())
evidence=json.loads((AUTHOR/'DEDUPLICATION_EVIDENCE.json').read_text())
readbacks=json.loads((OUT/'REMOTE_SOURCE_READBACK.json').read_text())
files={};source_by_pin={}
for row in index['files']:
 b=(AUTHOR/row['path']).read_bytes();files[row['path']]=b.decode();source_by_pin[row['git_blob']]=(row['path'],b)
 check('file-pin:'+row['path'],pin(b)=={k:row[k] for k in ['git_blob','bytes','sha256']})
 rb=next(x for x in readbacks['files'] if x['path']==row['path'])
 check('full-remote-read:'+row['path'],rb['git_blob']==row['git_blob'] and rb['whole_text_equal'])
check('complete-author-file-count',len(index['files'])==27)
current_dir=OUT/'history/current-author'
current_index=json.loads((current_dir/'INDEX.json').read_text())
for p in current_dir.rglob('*'):
 if p.is_file():source_by_pin[pin(p.read_bytes())['git_blob']]=(str(p.relative_to(OUT)),p.read_bytes())
for n in ['INDEX.json','HANDOFF.json']:
 b=(AUTHOR/n).read_bytes();source_by_pin[pin(b)['git_blob']]=(n,b)
for row in current_index['files']:
 path,b=source_by_pin[row['git_blob']]
 check('current-packet-pin:'+row['path'],pin(b)=={k:row[k] for k in ['git_blob','bytes','sha256']})
old_api_text=(AUTHOR/'COMPLETE_API.json').read_text();current_api_text=(current_dir/'COMPLETE_API.json').read_text()
check('ten-metadata-separators-only',old_api_text.count('"separator": " := by\\n"')==10 and old_api_text.replace('"separator": " := by\\n"','"separator": " := "')==current_api_text)
check('whole-api-text-inverse',current_api_text.replace('"separator": " := "','"separator": " := by\\n"')==old_api_text)
api_inverse=json.loads((current_dir/'WHOLE_API_INVERSE.json').read_text())
check('api-inverse-original-pin',pin(old_api_text)==api_inverse['before'])
check('api-inverse-current-pin',pin(current_api_text)==api_inverse['after'])
check('api-inverse-ten-operations',len(api_inverse['operations'])==10 and all(x['path'][-1]=='separator' and x['before']==' := by\n' and x['after']==' := ' for x in api_inverse['operations']))
for old_row,new_row in zip(json.loads(old_api_text)['own'],api['own']):
 check('unchanged-api-nonseparators:'+old_row['name'],{k:v for k,v in old_row.items() if k!='separator'}=={k:v for k,v in new_row.items() if k!='separator'})
check('all-called-api-records-exact',json.loads(old_api_text)['called']==api['called'])
check('current-packet-thirty-seven-paths',len(current_index['files'])==37)
check('source-count',len(manifest['subjects'])==2)
check('subjects-common-across-metadata',manifest['subjects']==imports['subjects']==handoff['subjects'])
check('own-declaration-count',len(api['own'])==14)
check('called-declaration-count',len(api['called'])==8)
complete_records=[]
for family in ['own','called']:
 for row in api[family]:
  key=family+':'+row['module']+'.'+row['name'];path,b=source_by_pin[row['source']['git_blob']]
  check(key+':source-pin',pin(b)==row['source'])
  check(key+':whole-slice',b[row['start_byte']:row['end_byte']].decode()==row['full'])
  check(key+':whole-type-body',row['type']+row.get('separator',row.get('delimiter'))+row['body']==row['full'])
  for part in ['full','type','body']:check(key+':'+part+'-pin',pin(row[part])==row[part+'_pin'])
  check(key+':declaration-name',bool(re.match(r'(?:private\s+)?(?:def|theorem)\s+'+re.escape(row['name'])+r'\b',row['full'])))
  check(key+':full-source-occurrence',b.decode().count(row['full'])==1)
  complete_records.append({'family':family,'resolved_full_source_path':path,'complete_record':row})
own={x['name']:x for x in api['own']};new_sources={}
for sub in manifest['subjects']:
 text=files[sub['file']];new_sources[sub['module']]=text;recs=[x for x in api['own'] if x['module']==sub['module']]
 check(sub['module']+':all-declarations',re.findall(r'^(?:def|theorem)\s+(\w+)',text,re.M)==[x['name'] for x in recs])
 check(sub['module']+':exact-imports',re.findall(r'^import (.+)$',text,re.M)==sub['imports']==imports['imports'][sub['module']])
 ns=sub['module'].removeprefix('P196.')
 check(sub['module']+':namespace',re.findall(r'^namespace (.+)$',text,re.M)==[ns])
 check(sub['module']+':prints',[ns+'.'+n for n in re.findall(r'^#print axioms (.+)$',text,re.M)]==sub['printed_declarations'])
 check(sub['module']+':source-only',sub['status']=='NOT_INVOKED')
 tokens=re.sub(r'--[^\n]*','',re.sub(r'/\-.*?\-/','',text,flags=re.S))
 check(sub['module']+':no-escapes',not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s',tokens,re.M))
 check(sub['module']+':std-options',all(s in text for s in ['set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 2000000','set_option maxRecDepth 10000']))
check('exact-ten-prints',sum(len(x['printed_declarations']) for x in manifest['subjects'])==10)
old_imports=json.loads(files['history/incoming/IMPORTS_AND_QUALIFICATIONS.json'])
check('six-original-records-entirely-preserved',imports['original_records']==old_imports['original_records'] and len(imports['original_records'])==6)
check('no-unresolved-import',imports['unresolved']==[])
check('ten-node-import-graph',len(imports['imports'])==len(imports['build_order'])==10 and set(imports['build_order'])==set(imports['imports']))
pos={m:i for i,m in enumerate(imports['build_order'])}
for module,deps in imports['imports'].items():
 path=('source/' if module in new_sources else 'reference/')+module.rsplit('.',1)[-1]+'.lean.txt'
 check(module+':whole-import-list',re.findall(r'^import (.+)$',files[path],re.M)==deps)
 for dep in deps:check(module+':topology:'+dep,dep=='Std' or pos[dep]<pos[module])
for row in imports['original_records']:
 path='reference/'+row['module'].rsplit('.',1)[-1]+'.lean.txt'
 check(row['module']+':original-source-sha',pin(files[path])['sha256']==row['source_sha256'])
 check(row['module']+':qualification',row['qualification']=='EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY')
old_image=files['reference/ClockZeroIncomingColumnImage.lean.txt'];new_image=files['reference/current_image_repair/ClockZeroIncomingColumnImage.lean.txt']
check('image-repair-only-exact-known-region',old_image.replace('simp only [sourceWitness,inwardWitness,hz,↓reduceIte]','simp only [sourceWitness,inwardWitness,Nat.one_ne_zero,hz,↓reduceIte]')==new_image)
for row in api['called']:
 if row['module'].endswith('.ClockZeroIncomingColumnImage'):check(row['name']+':same-full-called-declaration-in-current-image',new_image.count(row['full'])==1)
check('actual-explicit-carry-namespace','open JointChargeSupport ClockZeroIncomingColumnPorts' in new_sources['P196.W20ScalarT240.ClockZeroIncomingColumnPortActual'])
check('ports-image-namespace','open ClockZeroIncomingColumnImage' in new_sources['P196.W20ScalarT240.ClockZeroIncomingColumnPorts'])
check('portstep-all-four-bit-bounds','l≤1 ∧ h≤1 ∧ g≤1 ∧ eta≤1' in own['PortStep']['body'])
check('portstep-exact-parity-and-alternative','eta=(w+l)%2 ∧ (g=h ∨ (w=9 ∧ l+h=1 ∧ g=l))' in own['PortStep']['body'])
check('cell-witness-one-shared-coefficient','u≤18 ∧ eta≤1 ∧ (u+eta)/10=h ∧ (u+l)/10=g ∧' in own['CellWitness']['body'])
check('inverse-keeps-both-endpoint-ports','(w+10*(g+h)-l-eta)/2' in own['portWitness']['body'])
check('converse-retains-all-four-bits',all(x in own['ports_have_witness']['body'] for x in ['rcases lbit with rfl | rfl','rcases hbit with rfl | rfl','rcases gbit with rfl | rfl','rcases ebit with rfl | rfl']))
check('iff-shared-witness','∃ u : Nat, CellWitness l h w g eta u' in own['ports_iff_cell_witness']['type'])
check('threeports-shared-intermediate-ports','PortStep l h x l1 h1 ∧ PortStep l1 h1 y l2 h2 ∧ PortStep l2 h2 z g eta' in own['ThreePorts']['body'])
check('three-witnesses-one-per-correlated-cell',own['three_ports_have_shared_witnesses']['body'].count('ports_have_witness')==3)
check('actual-one-cell-bound-same-row','width t Q R he hg j hj' in own['edge_port_step']['body'])
check('actual-cell-projections-exact','rcases cell with ⟨hu,heta,hl,_,hhigh,hlow,hout,_⟩' in own['edge_port_step']['body'])
for n,call in enumerate(['edge_port_step width t Q R he hg j (by omega)','edge_port_step width t Q R he hg (j+1) (by omega)','edge_port_step width t Q R he hg (j+2) hj']):check('actual-three-cell-call:'+str(n),call in own['edge_three_column_ports']['body'])
check('actual-three-cell-final-depth','(lowCarry t Q (j+3)) (highCarry t Q (j+3))' in own['edge_three_column_ports']['type'])
check('actual-three-cell-reassociation-only',own['edge_three_column_ports']['body'].count('simpa only [Nat.add_assoc]')==2)
cap=own['caps_phase21_three_extra_ports']
for n,s in [('width15','(hw15 : 15≤width)'),('all-bases','(hb : b=0 ∨ b=80 ∨ b=160)'),('actual-target12','(R.getD 12 0)'),('actual-target13','(R.getD 13 0)'),('actual-target14','(R.getD 14 0)'),('final-low15','(lowCarry (b+21) Q 15)'),('final-high15','(highCarry (b+21) Q 15)')]:check('actual-cap-contract:'+n,s in cap['type'])
check('actual-caps-edge-from-same-hc','have h := hc' in cap['body'] and '(List.all_eq_true.mp h.2) (b+21)' in cap['body'])
check('actual-wrap-index-explicit','(b+21+1)%240=b+22' in cap['body'])
check('actual-clock-zero-explicit','clock (b+21)=0' in cap['body'])
check('no-later-guard-or-selected-witness-premise',not re.search(r'h27|h36|preimage|candidate|saved',cap['type']))
program=files['reference/original_third_program.js'];func=evidence['complete_incoming_context_function']
check('saved-complete-incoming-function',program.count(func)==1 and pin(func)==evidence['function_pin'])
check('saved-program-whole-pin',pin(program)==evidence['original_program'])
check('dedup-key-output-only','const k=(x*19+y)*19+z;' in func)
check('dedup-first-witness-only','if(!ctx.tripleMap.has(k))ctx.tripleMap.set(k,' in func)
raw=(BASE/'root_third_column_execution/RESULT_DATA.json').read_bytes()
check('saved-result-entire-identity',pin(raw)==evidence['original_result'])
saved=json.loads(raw);ctx=next(x for x in saved['incoming_contexts'] if x['id']==evidence['saved_context']['id'])
check('saved-context-fields-exact',{k:ctx[k] for k in evidence['saved_context']}==evidence['saved_context'])
check('saved-output-record-exact',ctx['triples'][evidence['saved_output_index']]==evidence['saved_output_record'])
check('local-examples-not-exhaustive-claim','Three local algebraic witnesses.' in evidence['local_counterexample']['qualification'])
math={
 'schema':'p196-port-alternatives-independent-math-review-v1',
 'necessity':'Let g=floor((u+l)/10) and h=floor((u+eta)/10). The exact output identity is w=2*u+l+eta-10*(g+h). Modulo2 this gives eta=(w+l)%2 because eta is a bit. Different quotient bits require u=9 and unequal l,eta; then g=l,h=eta,w=9,l+h=1. These are all possible quotient crossings for u<=18 and binary inlets.',
 'inverse':'The same identity fixes 2*u=w+10*(g+h)-l-eta. The bounds, admissibility and ordinary/exceptional cases make both natural subtractions nontruncating and yield portWitness. The proof splits only the four bit-valued parameters; it does not enumerate source triples.',
 'inverse_cases':[
  {'l':0,'h':0,'ordinary':'g=0, eta=w%2, u=w/2, 0<=w<=18','exception':'none'},
  {'l':0,'h':1,'ordinary':'g=1, eta=w%2, u=10+w/2, 0<=w<=17','exception':'w=9,g=0,eta=1,u=9'},
  {'l':1,'h':0,'ordinary':'g=0, eta=(w-1)%2, u=(w-1)/2, 1<=w<=18','exception':'w=9,g=1,eta=0,u=9'},
  {'l':1,'h':1,'ordinary':'g=1; w=0 gives u=9,eta=1; w>0 gives u=10+(w-1)/2,eta=(w-1)%2','exception':'none'}],
 'composition':'Each local inverse keeps the endpoints already present in ThreePorts. The three coefficients use exactly the shared l1,h1,l2,h2. The actual proof never calls a canonical source witness: it projects the identical Q,R,t at j,j+1,j+2 and retains actual carries through j+3.',
 'example_scope':'The three displayed final port pairs are examples, not an exhaustive list. The general predicate also retains the fourth local pair (1,1): intermediates l1=0,h1=0,l2=0,h2=1 and source coefficients4,4,14 with final inward1 produce output9,9,9. This follows from the existing local equations; no cap existence is asserted. A future algorithm must use the general relation rather than only the displayed examples.',
 'incoming_gap':'The old saved map keys only x,y,z and keeps the first coefficient witness. That is sufficient for the old output-only future projection, but not to cover all final incoming ports for a further column. The new necessary actual relation and local existential converse provide the missing port cover.',
 'native_limit':'This is complete source/math/API review. It does not claim successful Lean elaboration; the two new subjects and repaired suppliers retain their separate native gates.',
 'queries':0,'enumeration_replays':0,'Lean_invocations':0}
math_pin=save(OUT/'MATHEMATICAL_REVIEW.json',math)
native_result_path=BASE/'frontier_phase79_closing_repair/history/NATIVE4_RESULT.json'
native=json.loads(native_result_path.read_text())
native_rows=[x for x in native['subjects'] if x['module'] in ['P196.W20ScalarT240.ClockZeroIncomingColumnImage','P196.W20ScalarT240.ClockZeroIncomingColumnActual']]
qualification={
 'schema':'p196-port-alternatives-current-native-qualification-v1',
 'original_native_result':pin(native_result_path.read_bytes()),'original_subject_records':native_rows,
 'historical_image_status':'The exact91a original failed locally; old inherited NOT_INVOKED fields remain historical only.',
 'current_image_repair':pin(new_image),'current_image_source_peer':'01f8bab300f19332384ef6546a040a23eefe305d',
 'called_image_full_declarations_unchanged':True,
 'actual_source':'41492b9c7b187ad1f6c121a45d43d7967abaea7f',
 'actual_original_native_status':'BLOCKED_NOT_INVOKED in the retained original Native4 result; no later runtime result is adopted here.',
 'new_subject_status':'Both port-alternative source subjects remain NOT_INVOKED in this packet.',
 'native_or_object_promotion':False}
qualification_pin=save(OUT/'NATIVE_QUALIFICATIONS.json',qualification)
comparison_pin=save(OUT/'COMPARISON.json',{
 'schema':'p196-port-alternatives-full-independent-comparison-v1','checks':checks,'check_count':len(checks),
 'all_pass':all(x['pass'] for x in checks),
 'complete_source_records':[{'module':m,'source':pin(t),'full_source':t} for m,t in new_sources.items()],
 'complete_declarations_and_called_apis':complete_records,
 'complete_original_record_comparison':{'old':old_imports['original_records'],'current':imports['original_records']},
 'saved_deduplication_evidence':evidence,'mathematical_review':math_pin,'native_qualifications':qualification_pin,
 'source_changes':0,'native_invocations':0,'query_or_enumeration_invocations':0})
review_pin=save(OUT/'REVIEW.json',{
 'schema':'p196-port-alternatives-independent-full-review-v1',
 'status':'CLOSED_COMPLETE_SOURCE_MATH_API_AND_SAVED_DEDUPLICATION_PEER_NATIVE_PENDING',
 'sources':[x['source'] for x in manifest['subjects']], 'comparison':comparison_pin,'mathematical_review':math_pin,
 'native_qualifications':qualification_pin,'check_count':len(checks),'full_declarations':14,'called_apis':8,'prints':10,
 'author_packet_files':37,'original_author_packet_files':27,'import_graph_nodes':10,'preserved_original_rows':6,
 'current_author_index':pin((current_dir/'INDEX.json').read_bytes()),'current_author_handoff':pin((current_dir/'HANDOFF.json').read_bytes()),
 'metadata_defect_and_repair':'Ten theorem separator fields duplicated by. Author corrected exactly those fields; all full/type/body/source bytes remain unchanged. Complete prior metadata and reviewer finding are retained.',
 'findings':[
  'PortStep is an exact local existential characterization preserving the same coefficient and both endpoint ports.',
  'ThreePorts retains all shared intermediate low/high ports. The phase21 actual wrapper uses identical physical source/target rows, all three bases, and explicit width15.',
  'The deduplicated original output record is exact. The new relation repairs a port-coverage limitation for further-column reasoning without changing earlier output-only classifications.',
  'The three explicit distinct-port examples are not an exhaustive enumeration; the general relation also retains final pair1,1.',
  'All exact declarations, namespaces, projections, three physical-cell calls, modulo240 row alignment, imports and prints match the complete API.',
  'Original failed Image91a and blocked Actual4149 history remain explicit. Repaired Image14403 has identical called declarations and a separate closed source peer; native success is not inferred.'
 ],
 'blockers':[],'source_changes':0,'actions':{'Lean':0,'query':0,'incoming_enumeration':0,'old_proof_replay':0,'object_or_archive_acquisition':0}})
for name in ['INDEX.json','HANDOFF.json','MANIFEST.json','COMPLETE_API.json','IMPORTS_AND_QUALIFICATIONS.json','DEDUPLICATION_EVIDENCE.json']:
 copy_file(AUTHOR/name,OUT/'history/author'/name)
copy_file(native_result_path,OUT/'history/NATIVE4_RESULT.json')
copy_file(BASE/'frontier_native4_image_repair_review/REVIEW.json',OUT/'history/CURRENT_IMAGE_REPAIR_PEER.json')
entries=[]
for p in sorted(OUT.rglob('*')):
 relative=str(p.relative_to(OUT))
 if p.is_file() and relative not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']:entries.append({'path':relative,**pin(p.read_bytes())})
for row in index['files']:entries.append({**row,'path':'history/author/files/'+row['path'],'retained_exact_alias':True})
for row in current_index['files']:entries.append({**row,'path':'history/current-author/files/'+row['path'],'retained_exact_alias':True})
index_pin=save(OUT/'INDEX.json',{'schema':'p196-port-alternatives-independent-review-index-v1','files':entries,'review':review_pin,'author_packet_preserved':True})
handoff_pin=save(OUT/'HANDOFF.json',{
 'schema':'p196-port-alternatives-independent-review-handoff-v1','status':'CLOSED_SOURCE_PEER_NATIVE_PENDING',
 'review':review_pin,'comparison':comparison_pin,'mathematical_review':math_pin,'index':index_pin,
 'source_api':pin(current_api_text),'sources':[x['source'] for x in manifest['subjects']],
 'check_count':len(checks),'files':len(entries),'native_invocations':0,'query_invocations':0})
print(json.dumps({'review':review_pin,'comparison':comparison_pin,'mathematical_review':math_pin,'index':index_pin,'handoff':handoff_pin,'checks':len(checks),'files':len(entries)}))
