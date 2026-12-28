import hashlib,json,pathlib,re
B=pathlib.Path(__file__).resolve().parent;OLD=pathlib.Path('/workspace/scratch/root64-refined-linked-full123')
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
prior=json.loads((OLD/'target_01/RUN.json').read_text());assert prior['status']=='FAILED_COMPILE'
target={'target':{'module':prior['module']},'origin':{'source':prior['source'],'candidate':{'commit':prior['candidate']},'genuine_review':prior['genuine_source_review']}};source_path=OLD/'target_01'/(target['target']['module'].replace('.','/')+'.lean');original=source_path.read_text()
assert fp(original.encode())=={k:v for k,v in target['origin']['source'].items() if k!='file'}
pattern=r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)'
declarations=list(re.finditer(pattern,original,re.M));insertions=[];markers=[]
def marker(text):return '#eval do\n  let handle ← IO.FS.Handle.mk "/dev/stdout" .append\n  handle.putStr '+json.dumps(text+'\n')+'\n  handle.flush\n\n'
for i,m in enumerate(declarations,1):
 text=f'P196_REFINED_LINKED_PROGRESS BEGIN {i:02d} {m.group(1)}';markers.append(text);insertions.append((m.start(),marker(text)))
last='P196_REFINED_LINKED_PROGRESS DECLARATIONS_COMPLETE '+str(len(declarations));markers.append(last);insertions.append((original.index('#print axioms'),marker(last)))
instrumented=original
for at,text in reversed(insertions):instrumented=instrumented[:at]+text+instrumented[at:]
restored=instrumented
for _,text in insertions:
 assert restored.count(text)==1;restored=restored.replace(text,'',1)
assert restored==original
record={'schema':1,'status':'PASS_SOURCE_PRESERVING_INSTRUMENTATION','candidate':target['origin']['candidate'],'module':target['target']['module'],'original':fp(original.encode()),'instrumented':fp(instrumented.encode()),'full_source_inverse':True,'all_declarations_preserved':True,'declaration_count':len(declarations),'declarations':[m.group(1) for m in declarations],'markers':markers,'original_genuine_review':target['origin']['genuine_review'],'source_public_type_unchanged':True,'literal_audit_unchanged':True,'failed':0,'marker_syntax':'Exact previously exercised IO.FS.Handle /dev/stdout append-and-flush form; no new import probe.','diagnostic_only':True,'native_acceptance':False,'P196':'UNDECIDED'}
(B/'ORIGINAL_SOURCE.lean.txt').write_text(original);(B/'INSTRUMENTED_SOURCE.lean.txt').write_text(instrumented);(B/'INSTRUMENTATION_REVIEW.json').write_text(json.dumps(record,indent=2)+'\n')
authority={'schema':1,'task_id':'p196-r64-refined-linked-declaration-localization124','agent':64,'fence':1,'candidate':target['origin']['candidate']['commit'],'wrapper':fp((B/'RUN_DIAGNOSTIC.py').read_bytes()),'review':fp((B/'INSTRUMENTATION_REVIEW.json').read_bytes()),'limits':{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864},'allowed_stages':['single_instrumented_compile'],'accepted_dependency_rebuilds':0,'old_original_requests':0,'prior_failure':'8fd90d42500ce3bfc7c895eaa5be21755916367a','source_semantics_modified':False,'full5145_equivalence':False}
(B/'DIAGNOSTIC_AUTHORITY.json').write_text(json.dumps(authority,indent=2)+'\n')
manifest={p.name:fp(p.read_bytes()) for p in sorted(B.iterdir()) if p.is_file() and p.name!='PRELAUNCH_MANIFEST.json'}
(B/'PRELAUNCH_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'declarations':record['declarations'],'count':len(declarations),'source':record['instrumented'],'files':len(manifest)}))
