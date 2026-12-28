from pathlib import Path
import hashlib,json,shutil
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-five-next-ports-0001')
M='NormalSixteenFiveNextPorts'
def fp(b):
 b=b.encode() if isinstance(b,str) else b
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
prior=json.loads((P/'LEAN_VERIFICATION.json').read_text())
assert prior['status']=='FAILED' and len(prior['stages'])==3
assert [x['returncode'] for x in prior['stages']]==[0,0,-9] and prior['stages'][2]['timed_out']
old=(P/(M+'Audit.lean')).read_text();assert fp(old)==prior['audit']
assert fp((P/(M+'.olean')).read_bytes())==prior['object']
anchors=[('theorem literal_nine_after_five_next_support\n','BEGIN 01 literal_nine_after_five_next_support'),('theorem literal_same_u26_nine_one_nine_five_next_ports\n','BEGIN 02 literal_same_u26_nine_one_nine_five_next_ports'),('#print axioms literal_nine_after_five_next_support\n','DECLARATIONS_COMPLETE 02'),('#print axioms literal_same_u26_nine_one_nine_five_next_ports\n','AXIOM_REPORT 02'),('end P196.Research.NormalSixteenFiveNextPortsAudit\n','AXIOMS_COMPLETE 02')]
current=old;ops=[];lines=[]
for anchor,tail in anchors:
 line='P196_FIVE_NEXT_AUDIT_PROGRESS '+tail
 block='#eval do\n  let h ← IO.FS.Handle.mk "/dev/stdout" .append\n  h.putStr "'+line+'\\n"\n  h.flush\n\n'
 assert current.count(anchor)==1
 current=current.replace(anchor,block+anchor)
 ops.append(dict(anchor=anchor,insert=block,insert_binding=fp(block),line=line));lines.append(line)
inverse=current
for x in reversed(ops):
 assert inverse.count(x['insert'])==1
 inverse=inverse.replace(x['insert'],'')
assert inverse==old
for n,t in [('ORIGINAL_LITERAL_AUDIT.lean',old),('PROGRESS_LITERAL_AUDIT.lean',current)]:
 assert not (B/n).exists();(B/n).write_text(t)
assert not (B/'PRIOR_ACTUAL_FAILURE.json').exists();shutil.copyfile(P/'LEAN_VERIFICATION.json',B/'PRIOR_ACTUAL_FAILURE.json')
deps=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(P/(M+'.olean'))]=prior['object']['sha256']
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
(B/'INSTRUMENTATION_DELTA.json').write_text(json.dumps(dict(schema=1,original=fp(old),instrumented=fp(current),operations=ops,inverse_exact=True,all_literal_headers_and_proof_terms_unchanged=True,source_and_checked_object_unchanged=True,physical_lines=lines),indent=2)+'\n')
(B/'DIAGNOSTIC_PREPARATION.json').write_text(json.dumps(dict(schema=1,status='PREPARED_DIAGNOSTIC_ONLY',original_audit=fp(old),instrumented_audit=fp(current),current_source=prior['source'],current_object=prior['object'],prior_compile=prior['stages'][0],prior_replay=prior['stages'][1],prior_failed_audit=prior['stages'][2],limits=prior['limits'],dependency_count=len(deps),declarations=2,marker_sites=5,marker_lines=lines,output_object=None,diagnostic_only=True,native_acceptance=False,old_successful_stage_repetition=False,full5145_runtime_equivalence_established=False,required_log='Fresh O_EXCL|O_NOFOLLOW|O_APPEND regular file; inherited regular FD1 with O_APPEND hard-asserted before exec. Each marker opens /dev/stdout in append mode and flushes its physical handle.'),indent=2)+'\n')
print(json.dumps(dict(status='PREPARED',source=fp(current),original=fp(old),markers=5,dependencies=len(deps),native_calls=0)))
