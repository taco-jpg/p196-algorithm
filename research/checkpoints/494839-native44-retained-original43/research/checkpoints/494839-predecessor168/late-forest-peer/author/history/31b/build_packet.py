from pathlib import Path
import json,hashlib,re,shutil
R=Path('/workspace/scratch/494839441414');P=R/'semantic_third79_certificate_preparation';O=P/'forest_consumer'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,j):
    s=json.dumps(j,ensure_ascii=False,indent=2)+'\n';(O/n).write_text(s);return pin(s)
def extract(text,kind,name,module,path):
    m=re.search(r'(?m)^'+kind+r' '+re.escape(name)+r'\b',text);assert m
    start=m.start();tail=text[m.end():];n=re.search(r'(?m)^(?:theorem|def|inductive|#print|end)\b',tail)
    end=m.end()+n.start() if n else len(text)
    comment=text.find('\n/--',m.end(),end)
    if comment>=0:end=comment
    while text[end-1].isspace():end-=1
    end+=1;full=text[start:end]
    if ':= by' in full:delimiter=':= by';a,b=full.split(delimiter,1)
    elif ':=' in full:delimiter=':=';a,b=full.split(delimiter,1)
    elif kind=='inductive':delimiter='where';a,b=full.split(delimiter,1)
    else:delimiter='\n  |';a,b=full.split(delimiter,1)
    return {'name':name,'kind':kind,'module':module,'source_file':path,'source':pin(text),
            'start_byte':len(text[:start].encode()),'end_byte':len(text[:end].encode()),
            'full':full,'type':a.rstrip(),'body':b,'delimiter':delimiter,
            'full_pin':pin(full),'type_pin':pin(a.rstrip()),'body_pin':pin(b)}
sp='source/P196/W20ScalarT240/Terminal53Stronger79ForestConsumer.lean.txt';source=(O/sp).read_text()
own=[extract(source,'theorem',name,'P196.W20ScalarT240.Terminal53Stronger79ForestConsumer',sp)
     for name in ['forest_step_strengthen_guard','caps_forest_forward_mem78','caps_late_negative_forest_excluded']]
old=json.loads((R/'semantic_terminal79_preparation/COMPLETE_API.json').read_text())
names={'capsB','norm','scalarCarry','partialEdgeB','partialRaw','advance','partial_edge_forward','caps_window_partial_edge78'}
called=[r for r in old['called'] if r['name'] in names]
bridge=json.loads((P/'COMPLETE_API.json').read_text())
called.extend(r for r in bridge['own'] if r['name'] in ['terminalGuard','caps_terminal_guard'])
forestpath=R/'frontier_third_negative_certificate/reference/old_forest_helper.lean.txt';forest=forestpath.read_text()
for kind,name in [('inductive','Forest'),('def','forestMembers'),('def','forestContains'),('def','forestStepClaim'),
                  ('theorem','forest_contains_mem'),('theorem','from_tree_step'),('theorem','extend_right'),('theorem','append_sources')]:
    called.append(extract(forest,kind,name,'P196.W20ScalarT240.PrefixTreeForest','reference/PrefixTreeForest.lean.txt'))
paths={};checks=[]
for r in called:
    if r['module']=='P196.W20ScalarT240.PrefixTreeForest':raw=forest.encode()
    elif r['module']=='P196.W20ScalarT240.Terminal53Stronger79CertificateConsumer':raw=(P/r['source_file']).read_bytes()
    else:raw=(R/'semantic_terminal79_preparation'/r['source_file']).read_bytes()
    assert pin(raw)==r['source'] and raw[r['start_byte']:r['end_byte']].decode()==r['full']
    for key in ['full','type','body']:assert pin(r[key])==r[key+'_pin']
    target='called_sources/'+r['module'].replace('.','/')+'.lean.txt';p=O/target;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
    paths[target]=r['source'];checks.append({'name':r['name'],'source':r['source'],'full_interval_and_type_body_exact':True})
api=save('COMPLETE_API.json',{'schema':'p196-late-forest-consumer-complete-api-v1','own':own,'called':called,
                             'source_files':paths,'namespace':'W20ScalarT240.Terminal53Stronger79',
                             'native_status':'NOT_INVOKED','prior_tree_consumer_peer':'b4dc9f406b78ea079bbea6e364539b04c884253c'})
comparison=save('AUTHOR_COMPARISON.json',{'schema':'p196-late-forest-consumer-author-comparison-v1','checks':checks,
    'actual_row_source':'The exact cd707 late partial-edge theorem supplies the SAME actual inward carry.',
    'original_tree_consumer':'11cf5894b3c3615bbf750ecfb00db3b6034cfb09','source_assembly':pin((O/'SOURCE_ASSEMBLY.json').read_bytes()),
    'twelve_transports_reused_by_whole_inverse':True,'new_finite_proofs':0,'query_calls':0,'Lean_invocations':0})
argument=save('ARGUMENT.json',{'schema':'p196-late-forest-consumer-argument-v1',
    'gap':'PrefixTreeForest.caps_forest_forward_mem has s<=52. It cannot serve the53..65 suffix.',
    'resolution':'The minimal53..78 same-carry forest adapter applies existing caps_window_partial_edge78 and forest_contains_mem. The existing endpoint guard proof is reused verbatim.',
    'finite_reuse':'An old finite tree is retained as a forest leaf. from_tree_step, guard strengthening and extend_right preserve its complete step proof; append_sources adds only the new delta source list.',
    'remaining':'A complete forestStepClaim for each53..64 and an empty forest at65. Earlier phase53 membership and inherited early branches remain explicit original-context obligations.',
    'assumptions':['capsB=true','b=0 or80 or160','explicit width>=15'],
    'pending_source_dependencies':[{'module':'P196.W20ScalarT240.PrefixTreeForest','source':pin(forest),'source_peer':'dd1ffaea8596c7581675239884f1414ae53cc116','current_native_status':'UNOBSERVED'},
                                   {'module':'P196.W20ScalarT240.Terminal53Stronger79CertificateConsumer','source':'11cf5894b3c3615bbf750ecfb00db3b6034cfb09','source_peer':'b4dc9f406b78ea079bbea6e364539b04c884253c','current_native_status':'NOT_INVOKED'}],
    'scope_changes':0,'query_calls':0,'Lean_invocations':0})
shutil.copyfile(P/'prepare_forest_consumer.py',O/'prepare_forest_consumer.py')
manifest=save('MANIFEST.json',{'schema':'p196-late-forest-consumer-manifest-v1','status':'AUTHOR_FROZEN_PENDING_INDEPENDENT_PEER',
    'source':pin(source),'physical_module':'P196.W20ScalarT240.Terminal53Stronger79ForestConsumer',
    'namespace':'W20ScalarT240.Terminal53Stronger79','declarations':3,'prints':3,'api':api,'comparison':comparison,'argument':argument,
    'subject_status':'NOT_INVOKED'})
files=[{'path':str(p.relative_to(O)),**pin(p.read_bytes())} for p in sorted(O.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'source':pin(source),'api':api,'manifest':manifest,'index':index,
    'preserved_11cf_source':'11cf5894b3c3615bbf750ecfb00db3b6034cfb09','old_finite_reproofs':0,'query_calls':0,'native_calls':0})
print(json.dumps({'source':pin(source),'api':api,'manifest':manifest,'index':index,'handoff':handoff,'called':len(called)},indent=2))
