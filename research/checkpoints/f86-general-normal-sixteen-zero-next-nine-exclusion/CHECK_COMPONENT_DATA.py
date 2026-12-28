import pathlib,json,re,hashlib,base64,zlib,sys
M='NormalSixteenZeroNextNineExclusion';E='same_u26_nine_one_nine_zero_next_excludes_nine';G='eighteen_nine_with_high_B_forces_eighteen'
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
  ck(file+'.whole_exact_two_reports',valid and cursor==len(log) and 'sorryAx' not in log);ck(file+'.reported_union',union==set(run['axioms']))
 ck('forty_four_dependencies',len(deps)==run['dependency_count']==44 and set(deps)==set(run['dependency_objects_before']))
 for p,sha in deps.items():ck('dependency.'+p,run['dependency_objects_before'][p]['sha256']==sha)
 ck('exact_parent_object',deps['/workspace/scratch/cap-normal-sixteen-zero-return-successor-0002/NormalSixteenZeroSuccessorAncestors.olean']=='bebc10363e76c76474150d583d323af4e288ddaa73a055be53c6302c6cd1a1d5')
 for f,key in [('references/PARENT_SOURCE.lean','source'),('references/PARENT_AUDIT.lean','audit')]:ck('parent_'+key,fp(T(f))==bound[key])
 gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E)
 gp,cp,_=interface(T('references/PARENT_SOURCE.lean'),'same_u26_nine_one_nine_zero_successor_ancestors');gap,cap,_=interface(T('references/PARENT_AUDIT.lean'),'literal_same_u26_nine_one_nine_zero_successor_ancestors')
 go,_,_=interface(T('references/ORIGINAL49_SOURCE.lean'),'same_u26_nine_enters_uniform_phase')
 ck('actual51_names',names(gs)==api['actual']['argument_names']==bound['arguments'] and len(names(gs))==51);ck('same_parent_binders',gs==ga==gp==gap);ck('original49_plus_two',gs[:-2]==go and gs[-2:]==['(hOne : U 28 = 1)','(hNine : U 29 = 9)'])
 ck('whole_parent_source_conclusion',cp==bound['whole_parent_source_conclusion'] and cs=='('+cp+') ∧\n    '+bound['appendix']);ck('whole_parent_literal_conclusion',cap==bound['whole_parent_literal_conclusion'] and ca=='('+cap+') ∧\n    '+bound['literal_appendix']);ck('exact_current_headers',hs==api['actual']['source_header'] and ha==api['actual']['literal_audit_header'])
 expanded=bound['appendix']
 for x,y in bound['literal_substitutions']:expanded=expanded.replace(x,y)
 ck('literal_appendix_exact',expanded==bound['literal_appendix']);ck('actual_exact_audit_application','P196.Research.'+M+'.'+E+' '+' '.join(names(gs)) in a)
 for alias in ['Matched','EighteenReturnNextRows','AncestorReturnPorts','ZeroReturnFrame','ZeroFutureReturnRows','EighteenFutureRows','FutureNineFrame.Frame']:ck('literal_expanded.'+alias,not re.search(r'\b'+re.escape(alias)+r'\b',ca))
 gg,cg,hg=interface(s,G);gag,cag,hag=interface(a,'literal_'+G);gb=bound['generic_interfaces'][0]
 ck('generic_exact10_arguments',gg==gag==gb['source_binders']==gb['literal_binders'] and names(gg)==api['generic']['argument_names']==gb['argument_names'] and len(names(gg))==10)
 ck('generic_exact_headers',hg==api['generic']['source_header']==gb['source_header'] and hag==api['generic']['literal_audit_header']);ck('generic_literal_conclusion',cg==cag==gb['source_conclusion']==gb['literal_conclusion']=='q (i + 2) = 18')
 ck('generic_strict_room_retained','(hi : i + 2 < L)' in gg);ck('generic_exact_audit_application','P196.Research.'+M+'.'+G+' '+' '.join(names(gg)) in a)
 ck('new_ports_definition',spans(s)['EighteenReturnNextRows'].split(':=',1)[1].strip()==bound['new_ports_definition'])
 copies=J('EXACT_PRIVATE_COPIES.json');ck('twelve_exact_private_copies',len(copies)==12)
 for c in copies:
  supplier={'NormalSixteenZeroSuccessorAncestors':'PARENT_SOURCE.lean','ComplementaryFutureNineEighteenNine':'FUTURE_SOURCE.lean','NormalSixteenEighteenNineExclusion':'EXCLUSION_SOURCE.lean'}[c['supplier']]
  t=spans(T('references/'+supplier))[c['name']];ck('copy.'+c['name'],fp(t)==c['span'] and s.count(t)==1)
 for label in ['PARENT','FUTURE','EXCLUSION']:
  rr=J('references/'+label+'_LEAN_VERIFICATION.json');ck('supplier_checked.'+label,rr['status'] in ['PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'] and fp(T('references/'+label+'_SOURCE.lean'))==rr['source'])
 ck('future_source_bound',fp(T('references/FUTURE_SOURCE.lean'))==bound['future_source']);ck('exclusion_source_bound',fp(T('references/EXCLUSION_SOURCE.lean'))==bound['exclusion_source'])
 decls=spans(s);ck('seventeen_declarations',len(decls)==17);ck('five_new_declarations',list(decls)[-5:]==[G,'EighteenReturnNextRows','selected_current_eighteen','eighteen_next_scalar',E]);ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helpers',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_public_proof',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=decls[E].split(':= by',1)[1]
 for n,t in [('same_parent','same_u26_nine_one_nine_zero_successor_ancestors'),('whole_parent_retained','refine ⟨current, ?_⟩'),('same_ancestor_ports','current.2 q30nine u31nine q32eighteen u33twelve'),('same_zero_frame','current.1.2 q30nine u31nine q32eighteen u33twelve'),('same_previous_rows','current.1.1.2 q30nine u31nine q32eighteen u33twelve'),('same_previous_carries','current.1.1.1.2 q30nine u31nine q32eighteen u33twelve'),('actual_generic_at34','eighteen_nine_with_high_B_forces_eighteen (Q U L) L 34'),('exact_high_B_projection','frame34.2.2.2.2.2.1'),('same_R36_low','row_low (R U L) 35,r359,rl35'),('checked_zero_low_obstruction','high_one_zero_low_not_eighteen _ _'),('same_matched35','simpa only [base5] using match35')]:ck(n,t in proof)
 for t in ['Q U L 35 ≠ 9','U 35 ≠ 9','Q U L 34 = 18 →','U 35 = 12','P 35 = 8','Matched A V 35 5']:ck('appendix.'+t,t in bound['appendix'])
 ck('two_eighteen_rows',rep['mathematical_consequence']['eighteen_branch']['rows']==[[4,10,0,0,1,0],[5,12,5,1,1,1]]);ck('eighteen_retained',rep['mathematical_consequence']['Q34_eighteen_retained'] and 'Q U L 34 ≠ 18' not in bound['appendix']);ck('conditional_only',rep['mathematical_consequence']['arbitrary_iteration_claimed'] is False and rep['mathematical_consequence']['realizability_claimed'] is False)
 ck('generic_only_same_qB','let B := nextColumns q L' in decls[G] and '(hBh : carry (nextColumns q L)' in hg and 'exact last_eighteen' in decls[G]);ck('closed_new_scalar','rcases hu with rfl | rfl' in decls['eighteen_next_scalar'] and 'simp [EighteenReturnNextRows] at hU hT hR hQ ⊢' in decls['eighteen_next_scalar'])
 app=J('EXISTING_SUPPLIER_APPLICABILITY.json');ck('prior_public_applicability_retained',app['checked_future_supplier']=='70b215a6e9cbea71716d1f46552d29d154a1203d' and app['old_scalar_or_stage_reruns']==0)
 ck('truthful_process_counts',run['native_processes_started']==run['launch_attempts']==rep['current_source_actual_processes']==rep['total_component_actual_processes']==3 and rep['failed_attempts']==[])
 ck('no_external_enumeration',rep['external_finite_enumeration_runs']==0 and rep['external_finite_enumeration_repeated'] is False)
 enc=J('OBJECT_ENCODING.json');z=b''
 for i,p in enumerate(enc['parts']):
  t=T(p['path']);d=base64.b64decode(t.strip(),validate=True);ck('part_order_'+str(i),p['index']==i and p['offset']==len(z));ck('part_encoded_'+str(i),fp(t)==p['encoded']);ck('part_decoded_'+str(i),fp(d)==p['decoded']);z+=d
 ck('exact_gzip',fp(z)==enc['gzip']);dec=zlib.decompressobj(31);raw=dec.decompress(z)+dec.flush();ck('single_complete_member',dec.eof and not dec.unused_data and not dec.unconsumed_tail);ck('same_reconstructed_object',fp(raw)==enc['object']==run['object']==rep['object']);ck('raw_crc',f'{zlib.crc32(raw)&0xffffffff:08x}'==enc['raw_crc32']);ck('gzip_crc',f'{zlib.crc32(z)&0xffffffff:08x}'==enc['gzip_crc32'])
 for n,p in J('REFERENCE_BINDINGS.json')['rows'].items():ck('reference.'+n,fp(T('references/'+n))==p)
 ck('source_scope_limits',scope['all_native_limits']==run['limits'] and scope['affinity_selection']==selection);ck('scope_counts',scope['actual_arguments']==51 and scope['generic_arguments']==10 and scope['total_declarations']==17 and scope['exact_private_copies']==12)
 ck('no_full_original_admission',run['full_original196_endpoint_compiled'] is False and rep['full_original196_endpoint_compiled'] is False and scope['full5145_runtime_equivalence_established'] is False);ck('no_old_suite_or_provider',rep['old_Lean_or_DATA_suite_reruns']==rep['provider_calls']==0)
 failed=sum(not x['passed'] for x in checks)
 return dict(schema=1,status='PASS_CURRENT_COMPONENT_DATA' if not failed else 'FAIL',check_count=len(checks),failed=failed,checks=checks,Lean_calls=0,historical_suite_runs=0,finite_enumeration_runs=0)
if __name__=='__main__':
 r=verify(pathlib.Path(sys.argv[1]));pathlib.Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}));sys.exit(bool(r['failed']))
