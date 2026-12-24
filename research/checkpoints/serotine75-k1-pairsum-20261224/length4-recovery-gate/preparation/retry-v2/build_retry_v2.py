from pathlib import Path
import hashlib,json,shutil,difflib,ast

R=Path(__file__).resolve().parent
OLD=R/'packet';NEW=R/'retry-v2/packet';OUT=R/'retry-v2'
FAIL=R.parent/'manager88-k1-window-retention/length4_run_51688138269'
old_source='eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa'
new_source='4bb2d9bf614aa64927f0e7be98e56c9ddf9182d89902fe272acfc50794b232e8'
parent='ba6b9eaffefaf09db30f087f1bfc8e9321a3922d'
parent_tree='ef05c27648516c91c0752f6987acaa0852877367'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def writejson(p,obj):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
def replace_exact(s,a,b,n=1):
    assert s.count(a)==n,(a,s.count(a),n)
    return s.replace(a,b)
if not NEW.exists():shutil.copytree(OLD,NEW)
original_manifest=json.loads((OLD/'manifest.json').read_text())
c=json.loads((OLD/'manifest.json').read_text())
assert digest(OLD/'LengthTransport.lean.txt')==old_source
assert digest(R/'repair-v2/source/LengthTransport.lean.txt')==new_source
shutil.copyfile(R/'repair-v2/source/LengthTransport.lean.txt',NEW/'LengthTransport.lean.txt')
gate=(OLD/'gate.py').read_text()
gate=replace_exact(gate,old_source,new_source)
gate=replace_exact(gate,"c['publication_parent']=='b7a57fd8ffb58cf1934c60f3f17b266e6a46d6dc'","c['publication_parent']=='"+parent+"'")
ast.parse(gate);(NEW/'gate.py').write_text(gate)
readme=(OLD/'README.md').read_text()
readme=replace_exact(readme,'Its original 11855-byte source and 2540-byte full4 audit are unchanged.','The original 11855-byte source is preserved in ancestry 和 held77 provenance. Its first actual strict compile failed at run51688138269. This retry uses the 12101-byte proof-only repair4bb2d9bf; all15 declaration headers, all4 public proofs 和 the 2540-byte full4 audit remain unchanged.')
readme=replace_exact(readme,'Status: frozen source and inert controls for independent review. No LengthTransport native acceptance is claimed.','Status: proof-only retry source 和 inert controls for independent review. Original compile failure is retained. No repaired LengthTransport native acceptance is claimed.')
(NEW/'README.md').write_text(readme)
context=json.loads((OLD/'RECOVERY_CONTEXT.json').read_text())
context['publication_parent']=parent;context['publication_parent_tree']=parent_tree
context['historical_source_binding_qualification']='Original SOURCE_BINDING.json, expected-input ledger 和 old source-only reviews are preserved historical snapshots for eaa69. First actual compilation51688138269 failed. Active proof-only retry4bb2d9bf changes two private proof bodies; all original statements, imports, public proofs 和 both audits remain unchanged.'
context['actual_failed_predecessor']={'source_commit':parent,'run_id':51688138269,'job_id':159779689120,'artifact_id':17810360874,'archive_sha256':'38f4cdf4a36b94c9f062a437fb963111f6a713ebfbbee078bb168251b71bfb1a','accepted_target_endpoints':0,'serotine_event':5336}
writejson(NEW/'RECOVERY_CONTEXT.json',context)
c['publication_parent']=parent;c['publication_parent_tree']=parent_tree
c['target']['sha256']=new_source;c['target']['bytes']=12101
c['controls']['gate.py']=digest(NEW/'gate.py')
for name in ['LengthTransport.lean.txt','README.md','RECOVERY_CONTEXT.json']:c['input_files'][name]=digest(NEW/name)
c['retry']={'number':2,'source_sha256':new_source,'original_source_sha256':old_source,'previous_failed_run':51688138269,'failure_event':5336,'proof_body_only':True,'public_headers_unchanged':True,'audits_unchanged':True,'original_expected_input_ledger_is_historical':True,'new_native_acceptance':False}
repair_files=['LengthTransport.proof-body.patch','INVERSE_DELTA.json','REPAIR_RECEIPT.json','ACTUAL_ERROR_EXPLANATION.md','verify_delta.py']
failure_files=['ROOT_FAILURE_REVIEW.py','ROOT_FAILURE_REVIEW.json','INDEPENDENT_FAILURE_REVIEW.py','INDEPENDENT_FAILURE_REVIEW.json','ORIGINAL_ARCHIVE_INVENTORY.json','PROVIDER_RUN.json','PROVIDER_JOBS.json','PROVIDER_ARTIFACTS.json','CANDIDATE_PUBLICATION_RECEIPT.json','RAW_JOB_LOG.txt']
failure_members=['01-compile.json','logs/01-compile.log','result.json','before-bindings.json','after-bindings.json','dependency-bindings.json','runtime-bindings.json','workflow-outcomes.json']
added=[]
for source,relative in [(R/'repair-v2'/n,'preparation/repair-v2/'+n) for n in repair_files]+[(FAIL/n,'preparation/failure-51688138269/'+n) for n in failure_files]+[(FAIL/'extracted'/n,'preparation/failure-51688138269/extracted/'+n) for n in failure_members]:
    dest=NEW/relative;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,dest)
    added.append({'path':relative,'bytes':dest.stat().st_size,'sha256':digest(dest)})
c['retry']['evidence_files']=added
writejson(NEW/'manifest.json',c)
old_manifest_hash=digest(OLD/'manifest.json');manifest_hash=digest(NEW/'manifest.json')
workflow=replace_exact((R/'workflow.yml.txt').read_text(),old_manifest_hash,manifest_hash,2)
(OUT/'workflow.yml.txt').write_text(workflow)
changed=[]
for p in sorted(OLD.rglob('*')):
    if p.is_file():
        rel=p.relative_to(OLD);np=NEW/rel
        if p.read_bytes()!=np.read_bytes():
            changed.append({'path':str(rel),'original_sha256':digest(p),'new_sha256':digest(np)})
            (OUT/(str(rel).replace('/','__')+'.diff')).write_text(''.join(difflib.unified_diff(p.read_text().splitlines(True),np.read_text().splitlines(True),fromfile='original/'+str(rel),tofile='retry-v2/'+str(rel))))
assert {x['path'] for x in changed}=={'LengthTransport.lean.txt','gate.py','manifest.json','README.md','RECOVERY_CONTEXT.json'}
for k in ['policy','native_flags','native_stage_count','expected_dependency_bindings','archives','runtime','audit','endpoints','predecessor','held77_provenance','historical_qualification','whole_native_wall_seconds']:
    assert c[k]==original_manifest[k],k
for name,want in {**c['controls'],**c['input_files']}.items():assert digest(NEW/name)==want,name
delta={'status':'PREPARED_RETRY_NATIVE_NOT_RUN','parent':parent,'parent_tree':parent_tree,'changed_existing_packet_files':changed,'added_evidence_files':added,'workflow_original_sha256':digest(R/'workflow.yml.txt'),'workflow_sha256':digest(OUT/'workflow.yml.txt'),'gate_sha256':digest(NEW/'gate.py'),'manifest_sha256':manifest_hash,'source_sha256':new_source,'original_audit_sha256':digest(NEW/'LengthTransportImportedAudit.lean.txt'),'executed_audit_sha256':digest(NEW/'ImportedAudit.lean.txt'),'native_processes':0,'remote_mutations':0}
writejson(OUT/'ROOT_PREPARED_DELTA.json',delta)
print(json.dumps({k:v for k,v in delta.items() if k not in ['added_evidence_files','changed_existing_packet_files']},indent=2))
