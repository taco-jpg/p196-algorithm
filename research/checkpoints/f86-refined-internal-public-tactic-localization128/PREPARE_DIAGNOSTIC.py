from pathlib import Path
import hashlib,json,re
B=Path('/workspace/scratch/root64-refined-public-tactic-localization128')
OLD=Path('/workspace/scratch/root64-refined-public-context-full126')
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
prior=json.loads((OLD/'target_01/RUN.json').read_text())
assert prior['status']=='FAILED_COMPILE' and prior['candidate']=='419e070516a4d4c1c1c416be33849064081915fc'
original=(OLD/'target_01'/(prior['module'].replace('.','/')+'.lean')).read_text()
assert fp(original.encode())==prior['source']
smoke=json.loads((B/'MARKER_SMOKE_RESULT.json').read_text())
assert smoke['returncode']==0 and smoke['output']=='P196_REFINED_PUBLIC_PROGRESS SMOKE_BEGIN\n'
declarations=list(re.finditer(r'^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)',original,re.M))
assert len(declarations)==50
insertions=[]
def command_marker(text):return '#eval do\n  let handle ← IO.FS.Handle.mk "/dev/stdout" .append\n  handle.putStr '+json.dumps(text+'\n')+'\n  handle.flush\n\n'
def tactic_marker(text,spaces):
 i=' '*spaces
 return i+'run_tac do\n'+i+'  let handle ← IO.FS.Handle.mk "/dev/stdout" .append\n'+i+'  handle.putStr '+json.dumps(text+'\n')+'\n'+i+'  handle.flush\n'
for i,m in enumerate(declarations,1):
 text=f'P196_REFINED_PUBLIC_PROGRESS DECLARATION {i:02d} {m.group(1)}'
 insertions.append({'offset':m.start(),'text':text,'insert':command_marker(text),'kind':'declaration'})
proof=(Path('/workspace/scratch/root64-refined-public-context125/packet')/'PUBLIC_PROOF_REPAIRED.lean.txt').read_text()
assert original.count(proof)==1
start=original.index(proof);offset=0;count=0
for lineno,line in enumerate(proof.splitlines(keepends=True),1):
 if re.match(r'^  (?:intro|have|obtain|clear|refine|rw|exact)\b',line) or line.strip()=='omega':
  count+=1; spaces=len(line)-len(line.lstrip(' '))
  text=f'P196_REFINED_PUBLIC_PROGRESS TACTIC {count:03d} PUBLIC_LINE {lineno:03d} '+line.strip()[:100]
  insertions.append({'offset':start+offset,'text':text,'insert':tactic_marker(text,spaces),'kind':'tactic','public_line':lineno,'original_line':line.rstrip('\n')})
 offset+=len(line)
text='P196_REFINED_PUBLIC_PROGRESS DECLARATIONS_COMPLETE 50'
insertions.append({'offset':original.index('#print axioms'),'text':text,'insert':command_marker(text),'kind':'completion'})
insertions.sort(key=lambda v:v['offset'])
instrumented=original
for x in reversed(insertions):instrumented=instrumented[:x['offset']]+x['insert']+instrumented[x['offset']:]
instrumented='import Lean\n'+instrumented
restored=instrumented.removeprefix('import Lean\n')
for x in insertions:
 assert restored.count(x['insert'])==1
 restored=restored.replace(x['insert'],'',1)
assert restored==original
record={'schema':1,'status':'PASS_SOURCE_PRESERVING_INTERNAL_TACTIC_INSTRUMENTATION','candidate':{'commit':prior['candidate']},'module':prior['module'],'original':fp(original.encode()),'instrumented':fp(instrumented.encode()),'full_source_inverse':True,'all_declarations_preserved':True,'declaration_count':50,'tactic_markers':count,'declarations':[m.group(1) for m in declarations],'markers':[x['text'] for x in insertions],'insertions':insertions,'original_genuine_review':prior['genuine_source_review'],'source_public_type_unchanged':True,'literal_audit_unchanged':True,'failed':0,'marker_syntax':'Tactic IO append-and-flush smoke compile passed, stdout marker observed; no logical tactic changes.','smoke_source':smoke['source'],'smoke_result':fp((B/'MARKER_SMOKE_RESULT.json').read_bytes()),'diagnostic_only':True,'native_acceptance':False,'P196':'UNDECIDED'}
(B/'ORIGINAL_SOURCE.lean.txt').write_text(original)
(B/'INSTRUMENTED_SOURCE.lean.txt').write_text(instrumented)
record['diagnostic_imports_added']=['Lean']
record['marker_syntax']='Exact prior successful run_tac IO smoke form with its explicit Lean import now included in diagnostic source; original proof restored by removing import and markers.'
(B/'INSTRUMENTATION_REVIEW.json').write_text(json.dumps(record,indent=2)+'\n')
runner=(Path('/workspace/scratch/root64-refined-linked-diagnostic124')/'RUN_DIAGNOSTIC.py').read_text().replace('/workspace/scratch/root64-refined-linked-full123','/workspace/scratch/root64-refined-public-context-full126').replace('P196_REFINED_LINKED_PROGRESS','P196_REFINED_PUBLIC_PROGRESS')
(B/'RUN_DIAGNOSTIC.py').write_text(runner)
authority={'schema':1,'task_id':'p196-r64-refined-public-tactic-localization128','agent':64,'fence':1,'candidate':prior['candidate'],'wrapper':fp(runner.encode()),'review':fp((B/'INSTRUMENTATION_REVIEW.json').read_bytes()),'limits':{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864},'allowed_stages':['single_instrumented_compile'],'accepted_dependency_rebuilds':0,'old_original_requests':0,'prior_failure':'f520c5f9699e74afc256229398437ab31e3900c1','source_semantics_modified':False,'full5145_equivalence':False}
(B/'DIAGNOSTIC_AUTHORITY.json').write_text(json.dumps(authority,indent=2)+'\n')
manifest={p.name:fp(p.read_bytes()) for p in sorted(B.iterdir()) if p.is_file() and p.suffix!='.olean' and p.name!='PRELAUNCH_MANIFEST.json'}
(B/'PRELAUNCH_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'declarations':50,'tactic_markers':count,'source':record['instrumented'],'inverse':True,'files':len(manifest)}))
