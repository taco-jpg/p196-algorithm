import pathlib,json,re,hashlib,base64,zlib,sys
M='NormalSixteenFiveNextPorts';E='same_u26_nine_one_nine_five_next_ports';G='nine_after_five_next_support'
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
 ck('three_actual_passes',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXACT_INSTRUMENTED_EXPANDED_LITERAL_AUDIT' and [x['stage'] for x in run['stages']]==['compile','official_replay','imported_audit'] and all(x['returncode']==0 and not x['timed_out'] for x in run['stages']))
 ck('strict_limits',run['limits']==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864))
 selection=run['affinity_selection'];selected=2 if 2 in selection['allowed_before'] else min(selection['allowed_before'])
 ck('measured_cpu_selection',selection['preferred']==2 and selection['selected']==selected and selection['cpus']==1 and selection['policy']=='prefer2_else_minimum')
 for st in run['stages']:
  n=st['stage'];ck(n+'.same_object',st['object']==run['object']);ck(n+'.exact_log',fp(T(st['log']))==st['log_binding']);ck(n+'.exact_resource',fp(T(st['resource_receipt_file']))==st['resource_receipt']);r=J(st['resource_receipt_file'])
  ck(n+'.memory',r['memory']==[8589934592]*2);ck(n+'.cpu',r['cpu']==[60]*2);ck(n+'.stack',r['stack']==[67108864]*2);ck(n+'.affinity',r['affinity']==[selected]);ck(n+'.postchecks',st['dependency_objects_unchanged'] and st['foundation_unchanged'] and st['runtime_unchanged']);ck(n+'.elapsed',0<st['seconds']<60)
  ck(n+'.exact_target',st['command'][-1]=={'compile':M+'.lean','official_replay':M,'imported_audit':'/workspace/scratch/cap-normal-sixteen-five-next-audit-diagnostic-0001/PROGRESS_LITERAL_AUDIT.lean'}[n])
  ck(n+'.cpu_delta',st['child_cpu_delta']=={k:st['child_cpu_after'][k]-st['child_cpu_before'][k] for k in ['user_seconds','system_seconds']} and all(0<=v<=61 for v in st['child_cpu_delta'].values()))
  phase=st['phase_timestamps'];ordered=['stage_start','launch_start','launch_return','wait_start','wait_end','postchecks_start','postchecks_end','stage_end']
  ck(n+'.phase_monotonic_order',all(phase[x]['monotonic_ns']<=phase[y]['monotonic_ns'] for x,y in zip(ordered,ordered[1:])))
  ck(n+'.phase_unix_present',all(isinstance(phase[x]['unix_ns'],int) and phase[x]['unix_ns']>0 for x in ordered))
  ck(n+'.no_timeout_cleanup',all(phase[x] is None for x in ['timeout_detected','timeout_cleanup_start','timeout_cleanup_end']) and st['timeout_cleanup_seconds'] is None)
  ck(n+'.combined_wall',st['seconds']==(phase['stage_end']['monotonic_ns']-phase['stage_start']['monotonic_ns'])/1e9)
  ck(n+'.launch_and_wait',st['launch_seconds']==(phase['launch_return']['monotonic_ns']-phase['launch_start']['monotonic_ns'])/1e9 and st['wait_seconds']==(phase['wait_end']['monotonic_ns']-phase['wait_start']['monotonic_ns'])/1e9)
 ck('new_metric_contract',run['schema']==3 and run['metrics_contract']['schema']=='NEW_STAGE_PHASES_AND_CHILD_CPU_V1');ck('empty_replay',T('official_replay.log')=='')
 for file,namespace,prefix in [('compile.log',M,''),('diagnostic/run/ORIGINAL_STDOUT_STDERR.log',M+'Audit','literal_')]:
  log=T(file)
  if file.startswith('diagnostic/'):
   expected=J('diagnostic/INSTRUMENTATION_DELTA.json')['physical_lines'];lines=log.splitlines(keepends=True)
   got=[x[:-1] for x in lines if x.startswith('P196_FIVE_NEXT_AUDIT_PROGRESS ')]
   ck('exact_five_physical_markers',got==expected and all(log.count(x+'\n')==1 for x in expected))
   log=''.join(x for x in lines if not x.startswith('P196_FIVE_NEXT_AUDIT_PROGRESS '))
  cursor=0;union=set();valid=True
  for endpoint in [G,E]:
   pattern="'P196.Research."+re.escape(namespace+'.'+prefix+endpoint)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*"
   mt=re.compile(pattern).match(log,cursor);ck(file+'.axiom_report.'+endpoint,mt is not None)
   if mt:
    axioms={x.strip() for x in (mt.group(1) or '').split(',') if x.strip()};union|=axioms;cursor=mt.end();ck(file+'.standard_axioms.'+endpoint,axioms<={'propext','Classical.choice','Quot.sound'})
   else:valid=False
  ck(file+'.whole_exact_report',valid and cursor==len(log) and 'sorryAx' not in log);ck(file+'.reported_union',union==set(run['axioms']))
 ck('forty_seven_dependencies',len(deps)==run['dependency_count']==47 and set(deps)==set(run['dependency_objects_before']))
 for p,sha in deps.items():ck('dependency.'+p,run['dependency_objects_before'][p]['sha256']==sha)
 ck('exact_parent_object',deps['/workspace/scratch/cap-normal-sixteen-eighteen-five-return-0002/NormalSixteenEighteenFiveReturn.olean']=='7b3cbf40b962d22421d24a68a23567c1ce5c0630c466062a70f077858bd4b032')
 for f,key in [('references/PARENT_SOURCE.lean','source'),('references/PARENT_AUDIT.lean','audit')]:ck('parent_'+key,fp(T(f))==bound[key])
 gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E)
 gp,cp,_=interface(T('references/PARENT_SOURCE.lean'),'same_u26_nine_one_nine_eighteen_five_return');gap,cap,_=interface(T('references/PARENT_AUDIT.lean'),'literal_same_u26_nine_one_nine_eighteen_five_return')
 go,_,_=interface(T('references/ORIGINAL49_SOURCE.lean'),'same_u26_nine_enters_uniform_phase')
 ck('actual51_names',names(gs)==api['actual']['argument_names']==bound['arguments'] and len(names(gs))==51);ck('same_parent_binders',gs==ga==gp==gap);ck('original49_plus_two',gs[:-2]==go and gs[-2:]==['(hOne : U 28 = 1)','(hNine : U 29 = 9)'])
 ck('whole_parent_source_conclusion',cp==bound['whole_parent_source_conclusion'] and cs=='('+cp+') ∧\n    '+bound['appendix']);ck('whole_parent_literal_conclusion',cap==bound['whole_parent_literal_conclusion'] and ca=='('+cap+') ∧\n    '+bound['literal_appendix']);ck('exact_current_headers',hs==api['actual']['source_header'] and ha==api['actual']['literal_audit_header'])
 expanded=bound['appendix']
 for x,y in bound['literal_substitutions']:expanded=expanded.replace(x,y)
 ck('literal_appendix_exact',expanded==bound['literal_appendix']);ck('actual_exact_audit_application','P196.Research.'+M+'.'+E+' '+' '.join(names(gs)) in a)
 for alias in ['Matched','EighteenReturnNextRows','AncestorReturnPorts','ZeroReturnFrame','ZeroFutureReturnRows','EighteenFutureRows','FutureNineFrame.Frame']:ck('literal_expanded.'+alias,not re.search(r'\b'+re.escape(alias)+r'\b',ca))
 gg,cg,hg=interface(s,G);gag,cag,hag=interface(a,'literal_'+G)
 ck('generic16_interface',gg==gag and len(names(gg))==16 and names(gg)==api['generic']['argument_names'])
 ck('generic_exact_headers',hg==api['generic']['source_header'] and hag==api['generic']['literal_audit_header'])
 ck('generic_literal_expansion',cg==bound['generic_source_conclusion'] and cag==bound['generic_literal_conclusion'] and cg.replace('NineFiveNextSupport (q (i + 1))','('+re.sub(r'\bq\b','(q (i + 1))',bound['generic_support_definition'])+')')==cag)
 ck('generic_exact_literal_application','P196.Research.'+M+'.'+G+' '+' '.join(names(gg)) in a);ck('generic_strict_room','(hi : i + 1 < L)' in gg)
 ck('new_literal_aliases_expanded','FiveNextRows' not in ca and 'NineFiveNextSupport' not in cag)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('six_exact_private_copies',len(copies)==6)
 for c in copies:
  t=spans(T('references/PARENT_SOURCE.lean'))[c['name']];ck('copy.'+c['name'],c['supplier']=='NormalSixteenEighteenFiveReturn' and fp(t)==c['span'] and s.count(t)==1)
 for label in ['PARENT','TERMINAL_ROOM']:
  rr=J('references/'+label+'_LEAN_VERIFICATION.json');ck('supplier_checked.'+label,rr['status'] in ['PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'] and fp(T('references/'+label+'_SOURCE.lean'))==rr['source'])
 roomgroups,roomconclusion,_=interface(T('references/TERMINAL_ROOM_SOURCE.lean'),'matched_terminal_room');ck('actual_terminal_room_API',len(names(roomgroups))==8 and roomconclusion=='i + 1 < V')
 decls=spans(s);ck('eighteen_declarations',len(decls)==18)
 ck('twelve_new_declarations',list(decls)[-12:]==['NineFiveNextSupport','FiveNextRows','bounded_eighteen_cases','nine_cut_scalar','fourteen_carry_scalar','nine_five_future_scalar',G,'five_next_triple_scalar','five_next_predecessor_scalar','four_transfer_matched','four_transfer_upper',E])
 ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helpers',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_public_proof',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=decls[E].split(':= by',1)[1]
 for n,t in [('same_parent','same_u26_nine_one_nine_eighteen_five_return'),('whole_parent_retained','refine ⟨current, ?_⟩'),('same_actual_history','current.2 q30nine u31nine q32eighteen u33twelve q3418 q355'),('new_generic_actual_application','nine_after_five_next_support (Q U L) L 36 hQ hB'),('same_P_to_U','row_grow P W 36 hP'),('same_ancestor_transfer','same_matched_ancestor_transfer A P V 36 4'),('actual_terminal_room','matched_terminal_room A V 37 (P 37 - 4)'),('upper_terminal_exclusion','low0.symm.trans hGrowA'),('correlated_triple','five_next_triple_scalar _ _ _ _ _ _ _'),('same_P37_scalar','five_next_predecessor_scalar _ _ _'),('honest_frame_mismatch','have notStandard : ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37')]:ck(n,t in proof)
 for t in ['FiveNextRows (U 37)','U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9','P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14','Matched A V 37 (P 37 - 4)','P 37 = 14 → A 37 = 9','carry A 38 = 0','39 ≤ V','41 ≤ L','carry P 38 = P 37 / 10','Q U L 37 = 9 → carry (Q U L) (L - 37) = 1','¬ P196.Research.FutureNineFrame.Frame']:ck('appendix.'+t,t in bound['appendix'])
 ck('conditional_only',rep['mathematical_consequence']['arbitrary_iteration_claimed'] is False and rep['mathematical_consequence']['realizability_claimed'] is False and rep['mathematical_consequence']['whole_parent_retained'])
 finite=J('NEW_PORT_ENUMERATION.json');ck('saved_new_enumeration_bound',fp(T('NEW_PORT_ENUMERATION.json'))==rep['saved_arithmetic_report'])
 ck('single_new_enumeration',finite['enumeration_executions']==1 and finite['prior_enumerations_repeated']==finite['Lean_calls']==0 and finite['future_input_ports']==finite['triple_input_ports']==152)
 ck('saved_future_support',finite['Q37_support']==[0,1,2,5,6,7,9,10,11,14,15,16]);ck('saved_actual_support',finite['actual_Q37_support']==[7,9,10,11,14,15,16] and finite['actual_U37_support']==[0,1,4,9]);ck('ten_saved_rows',len(finite['triple_rows'])==10)
 body=decls['FiveNextRows'].split(':=',1)[1].strip();ck('exact_rows_definition',body==bound['rows_definition'])
 for i,row in enumerate(finite['triple_rows']):
  vals=[row['U37'],row['T37'],row['R37'],row['Q37'],*row['back_UTR38']];text=' ∧ '.join(f'{name} = {value}' for name,value in zip(['u','t','r','q','a','b','c'],vals));ck('saved_row_literal.'+str(i),'('+text+')' in body)
 ck('truthful_process_counts',run['native_processes_started']==run['launch_attempts']==rep['current_source_actual_processes']==rep['total_component_actual_processes']==4 and run['selected_successful_processes']==3 and len(rep['failed_attempts'])==1)
 ck('no_enumeration_repeat_in_DATA',rep['external_finite_enumeration_runs']==1 and rep['external_finite_enumeration_repeated'] is False)
 prior=J('history/attempt1/LEAN_VERIFICATION.json');dv=J('diagnostic/COMPLETE_LITERAL_AUDIT_VERIFICATION.json');dr=J('diagnostic/run/RUN.json');delta=J('diagnostic/INSTRUMENTATION_DELTA.json')
 ck('original_failed_audit_retained',prior['status']=='FAILED' and [x['returncode'] for x in prior['stages']]==[0,0,-9] and prior['stages'][2]['timed_out'])
 ck('original_compile_replay_exact_reuse',run['stages'][:2]==prior['stages'][:2])
 ck('failed_empty_audit_log',T('history/attempt1/imported_audit.log')=='' and fp(T('history/attempt1/imported_audit.log'))==prior['stages'][2]['log_binding'])
 ck('failed_resource_retained',fp(T('history/attempt1/imported_audit.resource.json'))==prior['stages'][2]['resource_receipt'])
 ck('diagnostic_current_success',dr['status']=='DIAGNOSTIC_COMPLETED' and dr['returncode']==0 and not dr['timed_out'] and dv['status']=='PASS_COMPLETE_INSTRUMENTED_EXPANDED_LITERAL_AUDIT')
 ck('diagnostic_saved_binding',fp(T('diagnostic/run/RUN.json'))==dv['actual_report'] and fp(T('diagnostic/run/ORIGINAL_STDOUT_STDERR.log'))==dv['actual_log'])
 ck('original_audit_exact',a==T('diagnostic/ORIGINAL_LITERAL_AUDIT.lean') and fp(a)==dv['original_audit']==delta['original'])
 instrumented=T('diagnostic/PROGRESS_LITERAL_AUDIT.lean');inverse=instrumented
 ck('effective_audit_exact',fp(instrumented)==run['effective_audit']==dv['effective_audit']==delta['instrumented'])
 for i,op in enumerate(reversed(delta['operations'])):
  ck('instrumentation_unique.'+str(i),inverse.count(op['insert'])==1);inverse=inverse.replace(op['insert'],'')
 ck('whole_audit_stripping_inverse',inverse==a)
 ck('same_checked_object_in_diagnostic',dr['dependencies_before']['/workspace/scratch/cap-normal-sixteen-five-next-ports-0001/'+M+'.olean']==run['object'] and dr['all_inputs_unchanged'])
 ck('current_effective_audit_truthful',rep['original_uninstrumented_audit_remains_failed'] and rep['original_timeout_cause']=='UNESTABLISHED' and rep['authorized_marker_diagnostic_processes']==1)
 ck('no_successful_stage_rerun',run['successful_source_compile_repetitions']==run['successful_official_replay_repetitions']==0)
 enc=J('OBJECT_ENCODING.json');z=b''
 for i,p in enumerate(enc['parts']):
  t=T(p['path']);d=base64.b64decode(t.strip(),validate=True);ck('part_order_'+str(i),p['index']==i and p['offset']==len(z));ck('part_encoded_'+str(i),fp(t)==p['encoded']);ck('part_decoded_'+str(i),fp(d)==p['decoded']);z+=d
 ck('exact_gzip',fp(z)==enc['gzip']);dec=zlib.decompressobj(31);raw=dec.decompress(z)+dec.flush();ck('single_complete_member',dec.eof and not dec.unused_data and not dec.unconsumed_tail);ck('same_reconstructed_object',fp(raw)==enc['object']==run['object']==rep['object']);ck('raw_crc',f'{zlib.crc32(raw)&0xffffffff:08x}'==enc['raw_crc32']);ck('gzip_crc',f'{zlib.crc32(z)&0xffffffff:08x}'==enc['gzip_crc32'])
 for n,p in J('REFERENCE_BINDINGS.json')['rows'].items():ck('reference.'+n,fp(T('references/'+n))==p)
 ck('source_scope_limits',scope['all_native_limits']==run['limits'] and scope['affinity_selection']==selection);ck('scope_counts',scope['actual_arguments']==51 and scope['generic_arguments']==16 and scope['total_declarations']==18 and scope['exact_private_copies']==6)
 ck('no_full_original_admission',run['full_original196_endpoint_compiled'] is False and rep['full_original196_endpoint_compiled'] is False and scope['full5145_runtime_equivalence_established'] is False);ck('no_old_suite_or_provider',rep['old_Lean_or_DATA_suite_reruns']==rep['provider_calls']==0)
 failed=sum(not x['passed'] for x in checks)
 return dict(schema=1,status='PASS_CURRENT_COMPONENT_DATA' if not failed else 'FAIL',check_count=len(checks),failed=failed,checks=checks,Lean_calls=0,historical_suite_runs=0,finite_enumeration_runs=0)
if __name__=='__main__':
 r=verify(pathlib.Path(sys.argv[1]));pathlib.Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}));sys.exit(bool(r['failed']))
