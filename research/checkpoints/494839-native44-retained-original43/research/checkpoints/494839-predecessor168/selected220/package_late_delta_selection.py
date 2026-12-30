from pathlib import Path
from collections import Counter
import hashlib,json,gzip,base64,shutil
R=Path('/workspace/scratch/494839441414/semantic_third79_certificate_preparation')
O=R/'late_delta_selection';P=O/'packet';assert not P.exists();P.mkdir()
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,j):
    t=json.dumps(j,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(t);return pin(t)
raw=(O/'RESULT.json').read_bytes();j=json.loads(raw)
assert pin(raw)['git_blob']=='c4e8eae2dc74ce73e13fe28b4125b9f800bf3eec'
z=gzip.compress(raw,compresslevel=9,mtime=0);enc=base64.b64encode(z).decode();parts=[]
for i,k in enumerate(range(0,len(enc),180000)):
    n=f'transport/RESULT.json.gz.b64.part{i:03}.txt';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(enc[k:k+180000]);parts.append({'path':n,**pin(p.read_bytes())})
assert gzip.decompress(base64.b64decode(''.join((P/x['path']).read_text() for x in parts),validate=True))==raw
tp=save('RESULT_TRANSPORT.json',{'schema':'p196-lossless-gzip-base64-parts-v1','raw':pin(raw),'gzip':pin(z),'raw_git_materialized':False,'base64_parts':parts,'readback_requirement':'Verify each physical text pin, concatenate in order, strict base64 decode, bounded gzip output exactly raw.bytes, and verify complete raw SHA256 and Git blob identity.'})
shutil.copyfile(R/'select_late_delta.py',P/'select_late_delta.py')
shutil.copyfile(__file__,P/'package_late_delta_selection.py')
shutil.copytree(O/'attempt01',P/'attempt01')
shutil.copytree(O/'packager_history',P/'packager_history')
summary=save('SUMMARY.json',{'schema':'p196-selected220-late-delta-summary-v1','status':j['status'],'result':pin(raw),'transport':tp,'inputs':j['inputs'],'source_comparison_records':j['source_comparison_records'],'counts':j['counts'],'phase_sizes':[{'phase':l['phase'],'depth':l['depth'],'rows':len(l['rows'])} for l in j['levels']],'dispositions':dict(Counter(b['disposition'] for b in j['branches'])),'remaining_finite_obligation':j['remaining_finite_obligation'],'early_context_qualification':j['early_context_qualification'],'qualification':'This is a selected closure of existing completed negative labels. It is not a query, native proof, or original15 exclusion. The full Boolean finite implications still require generated Lean certificates and subsequent independent review/native acceptance.','old_finite_transition_proofs_reexecuted':0,'model_function_calls':0,'unknown_states_classified':0,'Lean_invocations':0})
arg=save('CERTIFICATE_PLAN.json',{'schema':'p196-selected220-late-delta-certificate-plan-v1','selected_phase53_rows':220,'new_nodes':5313,'new_two_carry_obligations':10626,'old_target_links':64,'forests':'At each phase, join the unchanged old63 tree leaf with the new delta tree leaf. The latter is empty at62..65.','old_proof_reuse':'PrefixTreeForest.from_tree_step, the reviewed stronger guard implication, extend_right and append_sources reuse every old63 treeStepClaim without evaluating its finite predicate.','new_proof_requirement':'For every selected source row and both Fin2 carries, prove the full partialEdgeB -> terminalGuard -> forestContains implication. Saved edge absence is never treated as sufficient rejection.','actual_consumer':{'historical':'31bdebfe33a041174334b566c0afcb7940822e0e','current':'d61c982b003c8807c2896e6b47460eea72e40b19','independent_peer':'PENDING_FRONTIER','source_status':'NOT_INVOKED'},'endpoint_supplier':'11cf5894b3c3615bbf750ecfb00db3b6034cfb09','missing_upstream_obligation':j['early_context_qualification'],'native_scope_changes':0,'query_invocations':0})
manifest=save('MANIFEST.json',{'schema':'p196-selected220-late-delta-manifest-v1','status':'SAVED_ONLY_EXTRACTION_COMPLETE_FINITE_CERTIFICATES_PENDING','result':pin(raw),'transport':tp,'summary':summary,'certificate_plan':arg,'source':pin((P/'select_late_delta.py').read_bytes()),'process':pin((P/'attempt01/PROCESS.json').read_bytes()),'source_review':'PENDING_INDEPENDENT','query_calls':0,'native_calls':0})
files=[{'path':str(p.relative_to(P)),**pin(p.read_bytes())} for p in sorted(P.rglob('*')) if p.is_file()]
idx=save('INDEX.json',{'schema':'p196-selected220-late-delta-physical-index-v1','files':files,'logical_raw_result_not_a_git_tree_leaf':pin(raw)})
handoff=save('HANDOFF.json',{'schema':'p196-selected220-late-delta-handoff-v1','manifest':manifest,'index':idx,'transport':tp,'summary':summary,'result':pin(raw),'status':'SAVED_COMPLETED_LABELS_ONLY_FULL_FINITE_PROOFS_PENDING','missing_original15_membership':j['early_context_qualification'],'query_calls':0,'native_calls':0})
print(json.dumps({'raw':pin(raw),'gzip_bytes':len(z),'parts':len(parts),'summary':summary,'manifest':manifest,'index':idx,'handoff':handoff},indent=2))
