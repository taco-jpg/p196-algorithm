from pathlib import Path
import hashlib,json,re,sys
M='NormalSixteenUpperFourSuccessor';E='same_u26_nine_one_nine_upper_four_successor';PE='same_u26_nine_one_nine_five_upper_four'
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def spans(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s))
 return {m.group(1):s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())] for i,m in enumerate(ms)}
def interface(s,n):
 h=spans(s)[n].split(':=',1)[0].rstrip();i=h.index('(');gs=[]
 while i<len(h):
  if h[i]==':':return gs,h[i+1:].strip()
  if h[i]!='(':i+=1;continue
  a=i;i+=1;d=1
  while d:d+=(h[i]=='(')-(h[i]==')');i+=1
  gs.append(h[a:i])
 raise ValueError(n)
def verify(p):
 checks=[]
 def ck(n,x):
  checks.append(dict(name=n,pass_=bool(x)))
  if not x:raise AssertionError(n)
 def T(n):return (p/n).read_text()
 def J(n):return json.loads(T(n))
 s=T(M+'.lean');a=T(M+'Audit.lean');r=J('LEAN_VERIFICATION.json');d=J('diagnostic/LEAN_VERIFICATION.json');report=J('PENDING_COMPONENT_REPORT.json');delta=J('diagnostic/INSTRUMENTATION_DELTA.json');deps=J('INPUT_OBJECT_BINDINGS.json');b=J('PARENT_BOUNDARY_BINDING.json')
 ck('pending_not_accepted',report['status']=='PENDING_NO_OBJECT_TWO_BOUNDED_TIMEOUTS' and not report['source_compile_accepted'] and report['object'] is None)
 ck('source_exact',fp(s)==r['source']==report['source']);ck('audit_exact',fp(a)==r['audit']==d['audit']==report['audit']);ck('diagnostic_source_exact',fp(T('diagnostic/'+M+'.lean'))==d['source']==delta['diagnostic_source']==report['diagnostic_source'])
 ck('saved_original_source',T('diagnostic/ORIGINAL_SOURCE.lean.txt')==s and fp(s)==delta['original_source'])
 rebuilt=s
 for op in reversed(delta['literal_insertions']):rebuilt=rebuilt[:op['offset']]+op['text']+rebuilt[op['offset']:]
 ck('literal_marker_forward',rebuilt==T('diagnostic/'+M+'.lean'))
 inverse=rebuilt
 for i,op in enumerate(delta['literal_insertions']):
  ck('marker_unique.'+str(i),inverse.count(op['text'])==1)
  ck('fixed_direct_flush.'+str(i),op['text']=='#eval do\n  let out ← IO.FS.Handle.mk "/dev/stdout" .append\n  out.putStr "'+op['output'].rstrip('\n')+'\\n"\n  out.flush\n\n')
  inverse=inverse.replace(op['text'],'',1)
 ck('whole_strip_inverse',inverse==s);ck('twelve_declarations_thirteen_markers',len(spans(s))==delta['declarations']==12 and len(delta['literal_insertions'])==delta['markers']==13)
 limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864)
 for prefix,run in [('',r),('diagnostic/',d)]:
  ck(prefix+'failed_single_stage',run['status']=='FAILED' and len(run['stages'])==1 and run['launch_attempts']==run['native_processes_started']==1)
  st=run['stages'][0];ck(prefix+'timeout',st['stage']=='compile' and st['timed_out'] and st['returncode']==-9);ck(prefix+'no_object','object' not in st and 'object' not in run);ck(prefix+'exact_empty_log',T(prefix+'compile.log')=='' and fp('')==st['log_binding']);ck(prefix+'resource_binding',fp(T(prefix+'compile.resource.json'))==st['resource_receipt']);rr=J(prefix+'compile.resource.json');ck(prefix+'measured_limits',run['limits']==limits and rr['memory']==[8589934592]*2 and rr['cpu']==[60]*2 and rr['stack']==[67108864]*2 and rr['affinity']==[2]);ck(prefix+'closed_inputs',st['dependency_objects_unchanged'] and st['foundation_unchanged'] and st['runtime_unchanged']);ck(prefix+'exact_source_command',st['command'][-3:]==['-o',M+'.olean',M+'.lean']);ck(prefix+'cpu_delta',all(st['child_cpu_delta'][k]==st['child_cpu_after'][k]-st['child_cpu_before'][k] for k in ['user_seconds','system_seconds']));ph=st['phase_timestamps'];ck(prefix+'wall_delta',st['seconds']==(ph['stage_end']['monotonic_ns']-ph['stage_start']['monotonic_ns'])/1e9 and st['wait_seconds']==(ph['wait_end']['monotonic_ns']-ph['wait_start']['monotonic_ns'])/1e9);ck(prefix+'timeout_cleanup_recorded',all(ph[k] is not None for k in ['timeout_detected','timeout_cleanup_start','timeout_cleanup_end']))
 ck('no_marker_no_decl_identified',d['physical_markers_present']==[] and not d['all_markers_present_in_order'] and report['diagnostic_attempt']['declaration_identified'] is None)
 ck('all49_dependencies',len(deps)==49 and deps==J('diagnostic/INPUT_OBJECT_BINDINGS.json') and set(deps)==set(r['dependency_objects_before'])==set(d['dependency_objects_before']))
 for path,sha in deps.items():ck('dependency.'+path,r['dependency_objects_before'][path]==d['dependency_objects_before'][path] and r['dependency_objects_before'][path]['sha256']==sha)
 ck('total_counts',report['total_native_processes']==2 and report['official_replay_runs']==report['expanded_audit_runs']==report['provider_calls']==report['old_stage_reruns']==0)
 ck('combined_cost_retained',report['total_compile_combined_seconds']==r['stages'][0]['seconds']+d['stages'][0]['seconds'] and report['total_compile_wait_seconds']==r['stages'][0]['wait_seconds']+d['stages'][0]['wait_seconds'])
 gs,cs=interface(s,E);ga,ca=interface(a,'literal_'+E);gp,cp=interface(T('references/PARENT_SOURCE.lean'),PE);gpa,cpa=interface(T('references/PARENT_AUDIT.lean'),'literal_'+PE)
 ck('same51_arguments',gs==ga==gp==gpa and sum(len(g[1:g.index(':')].split()) for g in gs)==51);ck('whole_parent_source',cs=='('+cp+') ∧\n    '+b['appendix']);ck('whole_parent_literal',ca=='('+cpa+') ∧\n    '+b['literal_appendix']);ck('expanded_new_appendix',all(x not in b['literal_appendix'] for x in ['UpperFourNextRows','Matched ','FutureNineFrame.Frame']));ck('no_placeholder',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('no_new_width_premise',all('41 ≤ V' not in g and '43 ≤ L' not in g for g in gs))
 old=spans(T('references/PARENT_SOURCE.lean'));new=spans(s)
 for row in J('EXACT_PRIVATE_COPIES.json'):ck('exact_copy.'+row['name'],old[row['name']]==new[row['name']] and fp(old[row['name']])==row['span'])
 ck('all_four_new_declarations',list(new)[-4:]==['UpperFourNextRows','upper_four_next_scalar','upper_nine_ancestor_scalar',E])
 for path,pin in J('REFERENCE_BINDINGS.json')['rows'].items():ck('reference.'+path,fp(T('references/'+path))==pin)
 ar=J('NEW_ARITHMETIC_CHECK.json');ck('arithmetic_only_saved',ar['triple_ports']==80 and ar['ancestor_ports']==20 and ar['historical_enumerations_repeated']==0 and ar['failed']==0);ck('nine_saved_rows',len(ar['surviving_rows'])==9)
 ck('diagnostic_fresh_append_logger',all(t in T('diagnostic/verify_diagnostic.py') for t in ['os.O_EXCL|os.O_NOFOLLOW|os.O_APPEND','stat.S_ISREG(os.fstat(1).st_mode)','fcntl.fcntl(1,fcntl.F_GETFL)&os.O_APPEND']))
 ck('cause_unestablished',report['failure_causes']=='UNESTABLISHED' and report['source_compile_accepted'] is False)
 return dict(schema=1,status='PASS_PENDING_SOURCE_AND_FAILURE_BINDINGS_ONLY',check_count=len(checks),failed=0,checks=checks,Lean_calls=0,finite_enumerations_repeated=0,component_acceptance=False)
if __name__=='__main__':
 p=Path(sys.argv[1]);out=Path(sys.argv[2]);assert not out.exists();r=verify(p);out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}))
