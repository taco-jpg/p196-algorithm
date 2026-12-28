from pathlib import Path
import hashlib,json,re,sys
p=Path(sys.argv[1]);out=Path(sys.argv[2]);assert not out.exists()
d=p/'failed_file_marker';r=p/'proposed_repair'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
report=json.loads((d/'LEAN_VERIFICATION.json').read_text());stage=report['stages'][0]
instr=json.loads((d/'INSTRUMENTATION_DELTA.json').read_text());fix=json.loads((r/'EXACT_PROOF_REPAIR.json').read_text())
source=(d/'NormalSixteenUpperFourSuccessor.lean').read_text();stripped=source;records=[]
def ck(n,v):records.append({'id':n,'pass':bool(v)})
for i,x in enumerate(instr['literal_insertions'],1):
 ck('one-literal-marker-command-'+str(i),stripped.count(x['text'])==1);stripped=stripped.replace(x['text'],'',1)
 q=d/x['marker_path'];ck('exact-marker-file-'+str(i),q.is_file() and not q.is_symlink() and q.read_text()==x['marker_text'])
ck('strip-all-original-bytes',stripped==(d/'ORIGINAL_SOURCE.lean.txt').read_text() and fp(stripped)==fix['original_source'])
ck('effective-source-pin',fp(source)==report['source']);ck('unchanged-audit-pin',fp((d/'NormalSixteenUpperFourSuccessorAudit.lean').read_bytes())==report['audit'])
ck('exact13-markers',len(report['file_markers'])==len(instr['literal_insertions'])==13)
ck('all12-original-declarations',len(re.findall(r'(?m)^(?:private )?(?:theorem|def) ',stripped))==12)
ck('one-actual-failed-compile',report['native_processes_started']==report['launch_attempts']==1 and len(report['stages'])==1 and stage['returncode']==1 and stage['timed_out'] is False)
ck('same-source-command',stage['command'][-1]=='NormalSixteenUpperFourSuccessor.lean' and stage['cwd']=='/workspace/scratch/cap-normal-sixteen-upper-four-successor-file-marker-0001')
ck('all-measured-limits',json.loads((d/'compile.resource.json').read_text())=={'affinity':[2],'cpu':[60,60],'memory':[8589934592,8589934592],'schema':'P196_ISOLATED_COMPONENT_LIMITS_V1','stack':[67108864,67108864]})
ck('49-inputs-and-runtime-postchecks',report['dependency_count']==49 and stage['dependency_objects_unchanged'] and stage['foundation_unchanged'] and stage['runtime_unchanged'])
ck('actual-log-bound',fp((d/'compile.log').read_bytes())==stage['log_binding'])
log=(d/'compile.log').read_text();ck('exact-four-same-site-errors',log.count('NormalSixteenUpperFourSuccessor.lean:454:49: error:')==4 and log.count('error:')==4)
ck('failed-sorryAx-rejected','sorryAx' in log and report['status']=='FAILED' and not list(d.glob('*.olean')))
ck('no-replay-or-audit',not (d/'official_replay.log').exists() and not (d/'imported_audit.log').exists())
ck('prior-cost-preserved',report['prior_combined_seconds']==129.465327305 and report['prior_native_processes']==2)
ck('actual-cost-preserved',stage['seconds']==13.886083023 and stage['wait_seconds']==12.447208987)
ck('CPU-measurements-preserved',stage['child_cpu_delta']=={'user_seconds':11.303988,'system_seconds':0.337845})
old=(d/'ORIGINAL_SOURCE.lean.txt').read_text();new=(r/'NormalSixteenUpperFourSuccessor.lean').read_text();op=fix['operations'][0]
ck('one-proof-replacement',old.count(op['before'])==1 and new.count(op['after'])==1 and old.replace(op['before'],op['after'])==new)
ck('whole-proof-inverse',new.replace(op['after'],op['before'])==old)
name='same_u26_nine_one_nine_upper_four_successor';idx=old.index('theorem '+name);jdx=new.index('theorem '+name)
ck('all11-prior-declarations-exact',old[:idx]==new[:jdx])
ck('actual51-header-exact',old[idx:old.index(':= by',idx)]==new[jdx:new.index(':= by',jdx)])
ck('entire-literal-audit-exact',(r/'NormalSixteenUpperFourSuccessorAudit.lean').read_bytes()==(d/'NormalSixteenUpperFourSuccessorAudit.lean').read_bytes())
ck('no-new-public-premises',fix['complete_actual51_public_header_exact'] and not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',new))
ck('new-repair-not-executed',fix['new_native_processes']==0 and fix['native_status']=='PREPARED_NOT_LAUNCHED_PENDING_ROOT_SCHEDULING' and not (r/'LEAN_VERIFICATION.json').exists() and not list(r.glob('*.olean')))
failed=sum(not x['pass'] for x in records)
result={'schema':1,'status':'PASS_FAILURE_CUSTODY_AND_SOURCE_ONLY_REPAIR_BINDINGS' if not failed else 'FAIL_CURRENT_PACKET','passed':len(records)-failed,'failed':failed,'records':records,'native_processes_during_checks':0,'old_scalar_enumerations_rerun':0}
out.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'passed':result['passed'],'failed':failed}))
sys.exit(bool(failed))
