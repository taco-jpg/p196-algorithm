from pathlib import Path
import base64,gzip,hashlib,json,re,sys,zlib
M='NormalSixteenFiveUpperFour';E='same_u26_nine_one_nine_five_upper_four';G='nine_with_next_carry_one_support'
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def spans(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s))
 return {m.group(1):s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())] for i,m in enumerate(ms)}
def interface(s,n):
 h=spans(s)[n].split(':=',1)[0].rstrip();i=h.index('(');gs=[]
 while i<len(h):
  if h[i]==':':return gs,h[i+1:].strip(),h
  if h[i]!='(':i+=1;continue
  a=i;i+=1;d=1
  while d:d+=(h[i]=='(')-(h[i]==')');i+=1
  gs.append(h[a:i])
 raise ValueError(n)
def names(gs):return [n for g in gs for n in g[1:g.index(':')].split()]
def verify(p):
 checks=[]
 def ck(n,x):
  checks.append(dict(name=n,pass_=bool(x)))
  if not x:raise AssertionError(n)
 def T(n):return (p/n).read_text()
 def J(n):return json.loads(T(n))
 s=T(M+'.lean');a=T(M+'Audit.lean');run=J('LEAN_VERIFICATION.json');rep=J('COMPONENT_REPORT.json');api=J('PUBLIC_INTERFACES.json');bound=J('PARENT_BOUNDARY_BINDING.json')
 ck('source_pins',fp(s)==run['source']==rep['source']);ck('audit_pins',fp(a)==run['audit']==rep['audit']);ck('selected_status',run['status']==rep['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
 ck('exact_three_processes',run['launch_attempts']==run['native_processes_started']==rep['current_source_actual_processes']==rep['total_component_actual_processes']==3)
 ck('three_stage_order',[x['stage'] for x in run['stages']]==['compile','official_replay','imported_audit'])
 ck('fixed_limits',run['limits']==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864))
 ck('one_selected_cpu2',run['affinity_selection']['selected']==2 and 2 in run['affinity_selection']['allowed_before'] and run['affinity_selection']['cpus']==1)
 for x in run['stages']:
  n=x['stage'];ck(n+'.pass',x['returncode']==0 and not x['timed_out']);ck(n+'.same_object',x['object']==run['object']==rep['object']);ck(n+'.exact_log',fp(T(x['log']))==x['log_binding']);ck(n+'.exact_resource',fp(T(x['resource_receipt_file']))==x['resource_receipt']);rr=J(x['resource_receipt_file'])
  ck(n+'.measured_limits',rr['memory']==[8589934592]*2 and rr['cpu']==[60]*2 and rr['stack']==[67108864]*2 and rr['affinity']==[2]);ck(n+'.closed_inputs',x['dependency_objects_unchanged'] and x['foundation_unchanged'] and x['runtime_unchanged']);ck(n+'.wall_bound',0<x['wait_seconds']<60)
  ph=x['phase_timestamps'];ck(n+'.phase_order',all(ph[z]['monotonic_ns']<=ph[w]['monotonic_ns'] for z,w in zip(['stage_start','launch_start','launch_return','wait_start','wait_end','postchecks_start','postchecks_end'],['launch_start','launch_return','wait_start','wait_end','postchecks_start','postchecks_end','stage_end'])));ck(n+'.no_timeout_cleanup',all(ph[z] is None for z in ['timeout_detected','timeout_cleanup_start','timeout_cleanup_end']) and x['timeout_cleanup_seconds'] is None);ck(n+'.wall_metrics',x['seconds']==(ph['stage_end']['monotonic_ns']-ph['stage_start']['monotonic_ns'])/1e9 and x['wait_seconds']==(ph['wait_end']['monotonic_ns']-ph['wait_start']['monotonic_ns'])/1e9)
  ck(n+'.cpu_metrics',all(x['child_cpu_delta'][k]==x['child_cpu_after'][k]-x['child_cpu_before'][k] and x['child_cpu_delta'][k]>=0 for k in ['user_seconds','system_seconds']))
 ck('compile_exact_target',run['stages'][0]['command'][-3:]==['-o',M+'.olean',M+'.lean']);ck('official_exact_module',run['stages'][1]['command'][-1]==M and 'lean4checker' in run['stages'][1]['command'][0]);ck('literal_exact_audit',run['stages'][2]['command'][-1]==M+'Audit.lean');ck('empty_replay',T('official_replay.log')=='')
 for file,prefix in [('compile.log','P196.Research.'+M+'.'),('imported_audit.log','P196.Research.'+M+'Audit.literal_')]:
  text=T(file);pos=0
  for endpoint in [G,E]:
   pat="'"+re.escape(prefix+endpoint)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*"
   m=re.compile(pat).match(text,pos);ck(file+'.endpoint.'+endpoint,m is not None)
   axioms={x.strip() for x in (m.group(1) or '').split(',') if x.strip()};ck(file+'.axioms.'+endpoint,axioms<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in text);pos=m.end()
  ck(file+'.entire_log',pos==len(text))
 gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);gp,cp,_=interface(T('references/PARENT_SOURCE.lean'),'same_u26_nine_one_nine_five_next_ports');gpa,cpa,_=interface(T('references/PARENT_AUDIT.lean'),'literal_same_u26_nine_one_nine_five_next_ports');go,_,_=interface(T('references/ORIGINAL49_SOURCE.lean'),'same_u26_nine_enters_uniform_phase')
 ck('actual51_exact',gs==ga==gp==gpa and len(names(gs))==51);ck('original49_prefix',names(gs)[:49]==names(go));ck('same_two_extra_guards',names(gs)[49:]==['hOne','hNine']);ck('exact_api_headers',hs==api['actual']['source_header'] and ha==api['actual']['literal_audit_header']);ck('whole_source_parent',cs=='('+cp+') ∧\n    '+bound['appendix']);ck('whole_literal_parent',ca=='('+cpa+') ∧\n    '+bound['literal_appendix']);ck('bound_parent_full_conclusions',cp==bound['whole_parent_source_conclusion'] and cpa==bound['whole_parent_literal_conclusion']);ck('actual_literal_application','P196.Research.'+M+'.'+E+' '+' '.join(names(gs)) in a)
 gg,cg,hg=interface(s,G);gl,cl,hl=interface(a,'literal_'+G);ck('generic16_exact',gg==gl and len(names(gg))==16 and names(gg)==api['generic']['argument_names']);ck('generic_exact_headers',hg==api['generic']['source_header'] and hl==api['generic']['literal_audit_header']);ck('generic_source_and_literal',cg==bound['generic_source_conclusion'] and cl==bound['generic_literal_conclusion']);ck('generic_literal_application','P196.Research.'+M+'.'+G+' '+' '.join(names(gg)) in a);ck('strict_generic_room','(hi : i + 1 < L)' in gg);ck('new_Frame_expanded','FutureNineFrame.Frame' not in bound['literal_appendix'] and 'FutureNineFrame.Frame' not in cl);ck('literal_frame_exact',cg.replace('P196.Research.FutureNineFrame.Frame q L (i + 1)',bound['generic_frame_expansion'])==cl);ck('actual_frame_exact',bound['appendix'].replace('P196.Research.FutureNineFrame.Frame (Q U L) L 38',bound['actual_frame_expansion'])==bound['literal_appendix'])
 copies=J('EXACT_PRIVATE_COPIES.json');ck('eight_exact_copies',len(copies)==8)
 old=spans(T('references/PARENT_SOURCE.lean'));decls=spans(s)
 for c in copies:ck('copy.'+c['name'],fp(old[c['name']])==c['span'] and decls[c['name']]==old[c['name']] and c['supplier_commit']=='e81bdd8c2abd5573ad7b4d4cb32066c69d6e089d')
 ck('seventeen_declarations',len(decls)==17);ck('nine_new_declarations',list(decls)[-9:]==['nine_one_carry_future_scalar',G,'four_selected_row','four_predecessor_scalar','four_lower_scalar','four_next_triple_scalar','upper_four_predecessor_scalar','nine_mod_predecessor_scalar',E]);ck('no_placeholder',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('new_helper_exact',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('actual_proof_exact',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=decls[E]
 for n,t in [('same_parent','same_u26_nine_one_nine_five_next_ports'),('whole_parent_retained','refine ⟨current, ?_⟩'),('same_future_application','nine_with_next_carry_one_support (Q U L) L 37'),('same_upper_wrap','upper p3714'),('same_ancestor_row38','row_grow A V 37'),('same_P_to_U38','row_grow P W 37'),('same_P_to_U39','row_grow P W 38'),('terminal_boundary_derived','by_cases veq : V = 39'),('boundary_growth_contradiction','al390.symm.trans hGrowA'),('same_actual_triple','four_next_triple_scalar _ _ _ _ _ _ _')]:ck(n,t in proof)
 for t in ['Q U L 37 = 9','Q U L 38 = 10','Q U L 38 = 16','U 37 = 4','P 37 = 14','U 38 = 4','T U L 38 = 9','R U L 38 = 9','Q U L 38 = 9','P 38 = 9','A 38 = 9','carry A 39 = 0','40 ≤ V','42 ≤ L','9 ≤ U 39']:ck('appendix.'+t,t in bound['appendix'])
 dep=J('INPUT_OBJECT_BINDINGS.json');ck('48_dependencies',len(dep)==48 and set(dep)==set(run['dependency_objects_before']))
 for path,sha in dep.items():ck('dependency.'+path,run['dependency_objects_before'][path]['sha256']==sha)
 ck('immediate_parent_object',dep['/workspace/scratch/cap-normal-sixteen-five-next-ports-0001/NormalSixteenFiveNextPorts.olean']=='57d30e6cbead7c6e6d85aa1b0397509072ab520bf3e2fa71f06dab80b93b5c0e')
 rr=J('references/PARENT_LEAN_VERIFICATION.json');pc=J('references/PARENT_COMPONENT_REPORT.json');ck('parent_instrumented_audit_qualification',rr['status']==pc['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXACT_INSTRUMENTED_EXPANDED_LITERAL_AUDIT' and rr['original_uninstrumented_audit_status']=='FAILED_TIMEOUT' and rr['original_failure_cause']=='UNESTABLISHED');ck('exact_parent_source_audit',fp(T('references/PARENT_SOURCE.lean'))==rr['source'] and fp(T('references/PARENT_AUDIT.lean'))==rr['audit']);ck('parent_object_exact',rr['object']['sha256']==dep['/workspace/scratch/cap-normal-sixteen-five-next-ports-0001/NormalSixteenFiveNextPorts.olean']);ck('parent_complete_readback',J('references/PARENT_SOURCE_READBACK.json')['candidate']['commit']=='e81bdd8c2abd5573ad7b4d4cb32066c69d6e089d')
 ref=J('REFERENCE_BINDINGS.json')
 for n,pin in ref['rows'].items():ck('reference.'+n,fp(T('references/'+n))==pin)
 ck('prior_upper_supplier_inapplicable','(hRun : StateFrame U L i 1 4 9 1 1 0 1 0 1)' in T('references/UPPER_ONE_SOURCE.lean'));ck('prior_four_supplier_distinct','StateFrame U L (i + 1) 4 9 9 0 1 0 1 0 1' in T('references/FOUR_TRANSITION_SOURCE.lean'))
 ar=J('NEW_ARITHMETIC_CHECK.json');ck('new_arithmetic_once',ar['future_input_ports']==152 and ar['triple_input_ports']==48 and ar['enumeration_executions']==1 and ar['historical_enumerations_repeated']==0 and ar['Lean_calls']==0);ck('saved_single_upper_four_row',ar['triple_survivors']==[dict(u=4,t=9,r=9,q=9,a=1,b=0,c=0)]);ck('saved_future_support',sorted({x['q'] for x in ar['future_survivors']})==[9,10,11,14,15,16])
 enc=J('OBJECT_ENCODING.json');pieces=[]
 for i,r in enumerate(enc['parts']):
  t=T(r['path']);b=base64.b64decode(t.strip(),validate=True);ck('object.part.'+str(i),r['index']==i and fp(t)==r['encoded'] and fp(b)==r['decoded'] and r['offset']==sum(map(len,pieces)));pieces.append(b)
 z=b''.join(pieces);raw=gzip.decompress(z);ck('whole_gzip',fp(z)==enc['gzip'] and f'{zlib.crc32(z)&0xffffffff:08x}'==enc['gzip_crc32']);ck('whole_raw_object',fp(raw)==enc['object']==run['object'] and f'{zlib.crc32(raw)&0xffffffff:08x}'==enc['raw_crc32'])
 scope=J('SOURCE_SCOPE.json');ck('scope',scope['actual_arguments']==51 and scope['generic_arguments']==16 and scope['total_declarations']==17 and scope['exact_private_copies']==8);ck('no_pool_or_full_consumer_admission',not scope['native_gate_approval'] and not rep['full_original196_endpoint_compiled'] and rep['accepted_pool_change']==0 and rep['provider_calls']==0);ck('new_component_only',rep['old_Lean_or_DATA_suite_reruns']==0 and rep['external_finite_enumeration_runs']==1 and rep['external_finite_enumeration_repeated'] is False and rep['failed_attempts']==[])
 return dict(schema=1,status='PASS_CURRENT_COMPONENT_DATA',check_count=len(checks),failed=0,checks=checks,Lean_calls=0,historical_suite_runs=0,finite_enumeration_runs=0)
if __name__=='__main__':
 p=Path(sys.argv[1]);out=Path(sys.argv[2]);assert not out.exists();r=verify(p);out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}))
