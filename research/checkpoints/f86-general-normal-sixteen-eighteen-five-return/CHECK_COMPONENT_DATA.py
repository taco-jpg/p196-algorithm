import pathlib,json,re,hashlib,base64,zlib,sys
M='NormalSixteenEighteenFiveReturn';E='same_u26_nine_one_nine_eighteen_five_return';G='five_with_fourteen_next_support'
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def spans(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s))
 return {m.group(1):s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())] for i,m in enumerate(ms)}
def interface(s,n):
 h=spans(s)[n].split(':=',1)[0].rstrip();i=h.index('(');groups=[]
 while i<len(h):
  if h[i]==':':return groups,h[i+1:].strip(),h
  if h[i]!='(':i+=1;continue
  a=i;i+=1;d=1
  while d:d+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[a:i])
 raise ValueError(n)
def names(groups):return [n for g in groups for n in g[1:g.index(':')].split()]
def verify(P):
 T=lambda n:(P/n).read_text();J=lambda n:json.loads(T(n));checks=[]
 def ck(n,v):checks.append(dict(id=n,passed=bool(v)))
 s=T(M+'.lean');a=T(M+'Audit.lean');run=J('LEAN_VERIFICATION.json');rep=J('COMPONENT_REPORT.json');scope=J('SOURCE_SCOPE.json');api=J('PUBLIC_INTERFACES.json');bound=J('PARENT_BOUNDARY_BINDING.json');deps=J('INPUT_OBJECT_BINDINGS.json')
 ck('source_binding',fp(s)==run['source']==rep['source']);ck('audit_binding',fp(a)==run['audit']==rep['audit'])
 ck('three_actual_passes',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [x['stage'] for x in run['stages']]==['compile','official_replay','imported_audit'] and all(x['returncode']==0 and not x['timed_out'] for x in run['stages']))
 ck('strict_limits',run['limits']==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864))
 selection=run['affinity_selection'];selected=2 if 2 in selection['allowed_before'] else min(selection['allowed_before'])
 ck('measured_cpu_selection',selection['preferred']==2 and selection['selected']==selected and selection['cpus']==1 and selection['policy']=='prefer2_else_minimum')
 for st in run['stages']:
  n=st['stage'];ck(n+'.same_object',st['object']==run['object']);ck(n+'.exact_log',fp(T(st['log']))==st['log_binding']);ck(n+'.exact_resource',fp(T(st['resource_receipt_file']))==st['resource_receipt']);r=J(st['resource_receipt_file'])
  ck(n+'.memory',r['memory']==[8589934592]*2);ck(n+'.cpu',r['cpu']==[60]*2);ck(n+'.stack',r['stack']==[67108864]*2);ck(n+'.affinity',r['affinity']==[selected]);ck(n+'.postchecks',st['dependency_objects_unchanged'] and st['foundation_unchanged'] and st['runtime_unchanged']);ck(n+'.elapsed',0<st['seconds']<60)
  ck(n+'.exact_target',st['command'][-1]=={'compile':M+'.lean','official_replay':M,'imported_audit':M+'Audit.lean'}[n])
  ck(n+'.cpu_delta',st['child_cpu_delta']=={k:st['child_cpu_after'][k]-st['child_cpu_before'][k] for k in ['user_seconds','system_seconds']} and all(0<=v<=61 for v in st['child_cpu_delta'].values()))
  phase=st['phase_timestamps'];ordered=['stage_start','launch_start','launch_return','wait_start','wait_end','postchecks_start','postchecks_end','stage_end']
  ck(n+'.phase_monotonic_order',all(phase[x]['monotonic_ns']<=phase[y]['monotonic_ns'] for x,y in zip(ordered,ordered[1:])))
  ck(n+'.phase_unix_present',all(isinstance(phase[x]['unix_ns'],int) and phase[x]['unix_ns']>0 for x in ordered))
  ck(n+'.no_timeout_cleanup',all(phase[x] is None for x in ['timeout_detected','timeout_cleanup_start','timeout_cleanup_end']) and st['timeout_cleanup_seconds'] is None)
  ck(n+'.combined_wall',st['seconds']==(phase['stage_end']['monotonic_ns']-phase['stage_start']['monotonic_ns'])/1e9)
  ck(n+'.launch_and_wait',st['launch_seconds']==(phase['launch_return']['monotonic_ns']-phase['launch_start']['monotonic_ns'])/1e9 and st['wait_seconds']==(phase['wait_end']['monotonic_ns']-phase['wait_start']['monotonic_ns'])/1e9)
 ck('new_metric_contract',run['schema']==2 and run['metrics_contract']['schema']=='NEW_STAGE_PHASES_AND_CHILD_CPU_V1');ck('empty_replay',T('official_replay.log')=='')
 for file,namespace,prefix in [('compile.log',M,''),('imported_audit.log',M+'Audit','literal_')]:
  log=T(file);cursor=0;union=set();valid=True
  for endpoint in [G,E]:
   pattern="'P196.Research."+re.escape(namespace+'.'+prefix+endpoint)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*"
   mt=re.compile(pattern).match(log,cursor);ck(file+'.axiom_report.'+endpoint,mt is not None)
   if mt:
    axioms={x.strip() for x in (mt.group(1) or '').split(',') if x.strip()};union|=axioms;cursor=mt.end();ck(file+'.standard_axioms.'+endpoint,axioms<={'propext','Classical.choice','Quot.sound'})
   else:valid=False
  ck(file+'.whole_exact_report',valid and cursor==len(log) and 'sorryAx' not in log);ck(file+'.reported_union',union==set(run['axioms']))
 ck('forty_six_dependencies',len(deps)==run['dependency_count']==46 and set(deps)==set(run['dependency_objects_before']))
 for p,sha in deps.items():ck('dependency.'+p,run['dependency_objects_before'][p]['sha256']==sha)
 ck('exact_parent_object',deps['/workspace/scratch/cap-normal-sixteen-eighteen-return-successor-0002/NormalSixteenEighteenReturnSuccessor.olean']=='f47bf399767ab3a86412b59e51c9a7851b2341abaec60919a66ee9e2158b1f9a')
 for f,key in [('references/PARENT_SOURCE.lean','source'),('references/PARENT_AUDIT.lean','audit')]:ck('parent_'+key,fp(T(f))==bound[key])
 gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E)
 gp,cp,_=interface(T('references/PARENT_SOURCE.lean'),'same_u26_nine_one_nine_eighteen_return_successor');gap,cap,_=interface(T('references/PARENT_AUDIT.lean'),'literal_same_u26_nine_one_nine_eighteen_return_successor')
 go,_,_=interface(T('references/ORIGINAL49_SOURCE.lean'),'same_u26_nine_enters_uniform_phase')
 ck('actual51_names',names(gs)==api['actual']['argument_names']==bound['arguments'] and len(names(gs))==51);ck('same_parent_binders',gs==ga==gp==gap);ck('original49_plus_two',gs[:-2]==go and gs[-2:]==['(hOne : U 28 = 1)','(hNine : U 29 = 9)'])
 ck('whole_parent_source_conclusion',cp==bound['whole_parent_source_conclusion'] and cs=='('+cp+') ∧\n    '+bound['appendix']);ck('whole_parent_literal_conclusion',cap==bound['whole_parent_literal_conclusion'] and ca=='('+cap+') ∧\n    '+bound['literal_appendix']);ck('exact_current_headers',hs==api['actual']['source_header'] and ha==api['actual']['literal_audit_header'])
 expanded=bound['appendix']
 for x,y in bound['literal_substitutions']:expanded=expanded.replace(x,y)
 ck('literal_appendix_exact',expanded==bound['literal_appendix']);ck('actual_exact_audit_application','P196.Research.'+M+'.'+E+' '+' '.join(names(gs)) in a)
 for alias in ['Matched','EighteenReturnNextRows','AncestorReturnPorts','ZeroReturnFrame','ZeroFutureReturnRows','EighteenFutureRows','FutureNineFrame.Frame']:ck('literal_expanded.'+alias,not re.search(r'\b'+re.escape(alias)+r'\b',ca))
 gg,cg,hg=interface(s,G);gag,cag,hag=interface(a,'literal_'+G)
 ck('generic16_interface',gg==gag and cg==cag and len(names(gg))==16 and names(gg)==api['generic']['argument_names'])
 ck('generic_exact_headers',hg==api['generic']['source_header'] and hag==api['generic']['literal_audit_header'])
 ck('generic_exact_literal_application','P196.Research.'+M+'.'+G+' '+' '.join(names(gg)) in a)
 ck('generic_strict_room','(hi : i + 1 < L)' in gg)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('seven_exact_private_copies',len(copies)==7)
 for c in copies:
  t=spans(T('references/PARENT_SOURCE.lean'))[c['name']];ck('copy.'+c['name'],c['supplier']=='NormalSixteenEighteenReturnSuccessor' and fp(t)==c['span'] and s.count(t)==1)
 for label in ['PARENT','TERMINAL_ROOM']:
  rr=J('references/'+label+'_LEAN_VERIFICATION.json');ck('supplier_checked.'+label,rr['status'] in ['PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'] and fp(T('references/'+label+'_SOURCE.lean'))==rr['source'])
 roomgroups,roomconclusion,_=interface(T('references/TERMINAL_ROOM_SOURCE.lean'),'matched_terminal_room')
 ck('actual_terminal_room_API',len(names(roomgroups))==8 and not any('Admissible' in g for g in roomgroups) and roomconclusion=='i + 1 < V')
 decls=spans(s);ck('sixteen_declarations',len(decls)==16)
 ck('nine_new_declarations',list(decls)[-9:]==['fourteen_row_scalar','fourteen_high_cuts','high_small_one_low_successor','five_growing_next_support',G,'five_return_triple_scalar','eighteen_from_eight_predecessor','nine_transfer_matched',E])
 ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helpers',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_public_proof',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=decls[E].split(':= by',1)[1]
 for n,t in [('same_parent','same_u26_nine_one_nine_eighteen_return_successor'),('whole_parent_retained','refine ⟨current, ?_⟩'),('same_current_bounds','current.2 q30nine u31nine q32eighteen u33twelve q3418'),('same_future_history','current.1.1.1.1.2 q30nine u31nine q32eighteen u33twelve'),('new_generic_actual_application','five_with_fourteen_next_support (Q U L) L 35 hQ hB'),('same_P_to_U','row_grow P W 35 hP'),('same_ancestor_transfer','same_matched_ancestor_transfer A P V 35 5'),('actual_terminal_room','matched_terminal_room A V 36 4 (by omega) (Nat.le_of_eq hA0) hGrowA matched36'),('correlated_triple','five_return_triple_scalar _ _ _ _ _ _ _'),('same_P36_scalar','eighteen_from_eight_predecessor _ _ plo phi pn37 emitP'),('honest_frame_mismatch','have notStandard : ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36')]:ck(n,t in proof)
 for t in ['U 36 = 18','T U L 36 = 17','R U L 36 = 14','Q U L 36 = 9','P 36 = 9','Matched A V 36 4','38 ≤ V','40 ≤ L','carry P 37 = 0','carry P (W - 36) = 1','carry P (W - 37) = 1','carry U 37 = 1','carry (T U L) 37 = 1','carry (R U L) 37 = 1','carry U (L - 37) = 0','carry (T U L) (L - 37) = 0','carry (R U L) (L - 37) = 0','carry (Q U L) 36 = 0','carry (Q U L) 37 = 0','14 + carry (Q U L) (L - 36)','¬ P196.Research.FutureNineFrame.Frame']:ck('appendix.'+t,t in bound['appendix'])
 ck('other_branch_and_parent_retained',rep['mathematical_consequence']['Q34_eighteen_retained'] and rep['mathematical_consequence']['Q35_zero_branch_retained_in_parent'])
 ck('conditional_only',rep['mathematical_consequence']['arbitrary_iteration_claimed'] is False and rep['mathematical_consequence']['realizability_claimed'] is False)
 prior=J('history/attempt1/LEAN_VERIFICATION.json');hist=J('FAILED_ATTEMPT_BINDINGS.json');delta=J('EXACT_ATTEMPT2_REPAIR.json');baseline=T('history/attempt1/'+M+'.lean')
 for n,pin in hist['complete_preserved_paths'].items():ck('history.'+n,fp(T('history/attempt1/'+n))==pin)
 ck('actual_first_failure',prior['status']=='FAILED' and prior['native_processes_started']==1 and len(prior['stages'])==1 and prior['stages'][0]['returncode']==1 and not prior['stages'][0]['timed_out'] and 'object' not in prior)
 ck('failed_log_bound',fp(T('history/attempt1/compile.log'))==prior['stages'][0]['log_binding']);ck('failed_sorry_rejected','sorryAx' in T('history/attempt1/compile.log') and not hist['object_created']);ck('two_actual_diagnostics',T('history/attempt1/compile.log').count(': error:')==2)
 ck('two_repair_operations',[o['name'] for o in delta['operations']]==['explicit_bounded_predecessor_quotient','normalize_closed_growing_sum_leftward']);ck('whole_before_after',fp(baseline)==delta['baseline'] and fp(s)==delta['current'])
 forward=baseline
 for o in delta['operations']:
  ck('repair_hashes.'+o['name'],fp(o['before'])==o['before_binding'] and fp(o['after'])==o['after_binding']);ck('repair_unique_before.'+o['name'],forward.count(o['before'])==1);forward=forward.replace(o['before'],o['after'])
 ck('exact_forward',forward==s)
 for o in reversed(delta['operations']):ck('repair_unique_after.'+o['name'],forward.count(o['after'])==1);forward=forward.replace(o['after'],o['before'])
 ck('exact_inverse',forward==baseline);olddecl=spans(baseline);ck('all16_headers_unchanged',list(olddecl)==list(decls) and all(olddecl[n].split(':=',1)[0]==decls[n].split(':=',1)[0] for n in decls));ck('other14_whole_declarations',all(olddecl[n]==decls[n] for n in decls if n not in ['eighteen_from_eight_predecessor',E]));ck('failed_literal_audit_preserved',a==T('history/attempt1/'+M+'Audit.lean'))
 ck('truthful_process_counts',run['native_processes_started']==run['launch_attempts']==rep['current_source_actual_processes']==3 and rep['total_component_actual_processes']==4 and prior['native_processes_started']==1)
 ck('no_external_enumeration',rep['external_finite_enumeration_runs']==0 and rep['external_finite_enumeration_repeated'] is False)
 enc=J('OBJECT_ENCODING.json');z=b''
 for i,p in enumerate(enc['parts']):
  t=T(p['path']);d=base64.b64decode(t.strip(),validate=True);ck('part_order_'+str(i),p['index']==i and p['offset']==len(z));ck('part_encoded_'+str(i),fp(t)==p['encoded']);ck('part_decoded_'+str(i),fp(d)==p['decoded']);z+=d
 ck('exact_gzip',fp(z)==enc['gzip']);dec=zlib.decompressobj(31);raw=dec.decompress(z)+dec.flush();ck('single_complete_member',dec.eof and not dec.unused_data and not dec.unconsumed_tail);ck('same_reconstructed_object',fp(raw)==enc['object']==run['object']==rep['object']);ck('raw_crc',f'{zlib.crc32(raw)&0xffffffff:08x}'==enc['raw_crc32']);ck('gzip_crc',f'{zlib.crc32(z)&0xffffffff:08x}'==enc['gzip_crc32'])
 for n,p in J('REFERENCE_BINDINGS.json')['rows'].items():ck('reference.'+n,fp(T('references/'+n))==p)
 ck('source_scope_limits',scope['all_native_limits']==run['limits'] and scope['affinity_selection']==selection);ck('scope_counts',scope['actual_arguments']==51 and scope['generic_arguments']==16 and scope['total_declarations']==16 and scope['exact_private_copies']==7)
 ck('no_full_original_admission',run['full_original196_endpoint_compiled'] is False and rep['full_original196_endpoint_compiled'] is False and scope['full5145_runtime_equivalence_established'] is False);ck('no_old_suite_or_provider',rep['old_Lean_or_DATA_suite_reruns']==rep['provider_calls']==0)
 failed=sum(not x['passed'] for x in checks)
 return dict(schema=1,status='PASS_CURRENT_COMPONENT_DATA' if not failed else 'FAIL',check_count=len(checks),failed=failed,checks=checks,Lean_calls=0,historical_suite_runs=0,finite_enumeration_runs=0)
if __name__=='__main__':
 r=verify(pathlib.Path(sys.argv[1]));pathlib.Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}));sys.exit(bool(r['failed']))
