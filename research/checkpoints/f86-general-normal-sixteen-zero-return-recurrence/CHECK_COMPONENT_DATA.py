import pathlib,json,re,hashlib,base64,zlib,sys
M='NormalSixteenZeroReturnRecurrence';E='same_u26_nine_one_nine_zero_return_recurrence'
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def span(s,n):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s))
 for i,m in enumerate(ms):
  if m.group(1)==n:return s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())]
 raise ValueError(n)
def interface(s,n):
 h=span(s,n).split(':=',1)[0].rstrip();i=h.index('(');groups=[]
 while i<len(h):
  if h[i]==':':return groups,h[i+1:].strip(),h
  if h[i]!='(':i+=1;continue
  a=i;i+=1;d=1
  while d:d+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[a:i])
 raise ValueError(n)
def verify(P):
 T=lambda n:(P/n).read_text();J=lambda n:json.loads(T(n));rows=[]
 def ck(n,v):rows.append(dict(id=n,passed=bool(v)))
 s=T(M+'.lean');a=T(M+'Audit.lean');run=J('LEAN_VERIFICATION.json');report=J('COMPONENT_REPORT.json');scope=J('SOURCE_SCOPE.json');api=J('PUBLIC_INTERFACES.json');bound=J('PARENT_BOUNDARY_BINDING.json');deps=J('INPUT_OBJECT_BINDINGS.json')
 def expand(t):
  for x,y in bound['literal_substitutions']:t=t.replace(x,y)
  return t
 ck('source_bound',fp(s)==run['source']==report['source']);ck('audit_bound',fp(a)==run['audit']==report['audit']);ck('three_selected_passes',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [x['stage'] for x in run['stages']]==['compile','official_replay','imported_audit'] and all(x['returncode']==0 and not x['timed_out'] for x in run['stages']))
 ck('strict_limits',run['limits']==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864))
 for st in run['stages']:
  n=st['stage'];ck(n+'.same_object',st['object']==run['object']);ck(n+'.exact_log',fp(T(st['log']))==st['log_binding']);ck(n+'.exact_resource',fp(T(st['resource_receipt_file']))==st['resource_receipt']);r=J(st['resource_receipt_file']);ck(n+'.memory',r['memory']==[8589934592]*2);ck(n+'.cpu',r['cpu']==[60]*2);ck(n+'.stack',r['stack']==[67108864]*2);ck(n+'.affinity',len(r['affinity'])==1);ck(n+'.postchecks',st['dependency_objects_unchanged'] and st['foundation_unchanged'] and st['runtime_unchanged']);ck(n+'.elapsed',0<st['seconds']<60)
  ck(n+'.exact_target',st['command'][-1]==({'compile':M+'.lean','official_replay':M,'imported_audit':M+'Audit.lean'}[n]))
 ck('empty_replay',T('official_replay.log')=='')
 for file,namespace,prefix in [('compile.log',M,''),('imported_audit.log',M+'Audit','literal_')]:
  names=['zero_return_frame_not_standard','zero_return_frame_next_support',E];log=T(file);pos=0;sets=[];complete=True
  for n in names:
   pattern="'P196.Research."+re.escape(namespace+'.'+prefix+n)+"' (?:does not depend on any axioms\s*|depends on axioms:\s*\[([^\]]*)\]\s*)"
   match=re.compile(pattern).match(log,pos)
   if match is None:complete=False;break
   sets.append({x.strip() for x in (match.group(1) or '').split(',') if x.strip()});pos=match.end()
  ck(file+'.three_whole_axiom_reports',complete and pos==len(log) and 'sorryAx' not in log)
  ck(file+'.standard_axioms',len(sets)==3 and sets[0]==set() and all(x<={'propext','Classical.choice','Quot.sound'} for x in sets) and set().union(*sets)==set(run['axioms']))
 ck('forty_two_dependencies',len(deps)==run['dependency_count']==42 and set(deps)==set(run['dependency_objects_before']))
 for p,sha in deps.items():ck('dependency.'+p,run['dependency_objects_before'][p]['sha256']==sha)
 ck('exact_checked_parent_object',deps['/workspace/scratch/cap-normal-sixteen-zero-future-return-0001/NormalSixteenZeroFutureReturn.olean']=='fb1caf26c2260482958254fbed31e353fbb8368e5492d06f08490dcf80310bc5')
 for f,key in [('references/PARENT_SOURCE.lean','source'),('references/PARENT_AUDIT.lean','audit')]:ck('parent_'+key,fp(T(f))==bound[key])
 gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);gp,cp,hp=interface(T('references/PARENT_SOURCE.lean'),'same_u26_nine_one_nine_zero_future_return');gap,cap,hap=interface(T('references/PARENT_AUDIT.lean'),'literal_same_u26_nine_one_nine_zero_future_return');go,_,_=interface(T('references/ORIGINAL49_SOURCE.lean'),'same_u26_nine_enters_uniform_phase')
 names=[n for g in gs for n in g[1:g.index(':')].split()];ck('actual_fifty_one_exact_names',names==api['actual']['argument_names']==bound['arguments'] and len(names)==51);ck('same_parent_binders',gs==ga==gp==gap);ck('same_original49_plus_two',gs[:-2]==go and gs[-2:]==['(hOne : U 28 = 1)','(hNine : U 29 = 9)']);ck('whole_parent_source_conclusion',cp==bound['whole_parent_source_conclusion'] and cs=='('+cp+') ∧\n    '+bound['appendix']);ck('whole_parent_literal_conclusion',cap==bound['whole_parent_literal_conclusion'] and ca=='('+cap+') ∧\n    '+bound['literal_appendix']);ck('exact_current_headers',hs==api['actual']['source_header'] and ha==api['actual']['literal_audit_header']);ck('literal_appendix_expanded',bound['literal_appendix']==expand(bound['appendix']))
 ck('actual_own_exact_audit_call','P196.Research.'+M+'.'+E+' '+' '.join(names) in a);ck('parent_row_alias_expanded','EighteenFutureRows' not in ca);ck('matched_alias_expanded',not re.search(r'\bMatched\b',ca))
 for index,g in enumerate(bound['generic_interfaces']):
  gg,cg,hg=interface(s,g['endpoint']);gga,cga,hga=interface(a,'literal_'+g['endpoint']);gn=[n for x in gg for n in x[1:x.index(':')].split()]
  ck('generic_names_'+str(index),len(gn)==[4,11][index] and gn==api['generic'][index]['argument_names'])
  ck('generic_source_binders_'+str(index),gg==g['source_binders'])
  ck('generic_literal_expanded_binders_'+str(index),gga==[expand(x) for x in gg]==g['literal_binders'])
  ck('generic_literal_expanded_conclusion_'+str(index),cga==expand(cg)==g['literal_conclusion'])
  ck('generic_exact_headers_'+str(index),hg==api['generic'][index]['source_header'] and hga==api['generic'][index]['literal_audit_header'])
  ck('generic_own_exact_audit_call_'+str(index),'P196.Research.'+M+'.'+g['endpoint']+' '+' '.join(gn) in a)
 ck('explicit_generic_room','(hi : i + 2 < L)' in bound['generic_interfaces'][1]['source_binders'])
 ck('new_frame_definition_exact',span(s,'ZeroReturnFrame').split(':=',1)[1].strip()==bound['new_frame_definition'])
 ck('old_frame_definition_exact',span(T('references/STANDARD_FRAME_SOURCE.lean'),'Frame').split(':=',1)[1].strip()==bound['old_frame_definition'])
 ck('old_frame_whole_source_bound',fp(T('references/STANDARD_FRAME_SOURCE.lean'))==bound['standard_frame_source'])
 ck('new_frame_all_literal_expanded','ZeroReturnFrame' not in ca and all('ZeroReturnFrame' not in x['literal_audit_header'] for x in api['generic']))
 ck('old_frame_all_literal_expanded','FutureNineFrame.Frame' not in ca and all('FutureNineFrame.Frame' not in x['literal_audit_header'] for x in api['generic']))
 ck('parent_row_alias_expanded_current','ZeroFutureReturnRows' not in ca)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('seven_complete_private_copies',len(copies)==7)
 for c in copies:
  supplier='references/OLDER_FUTURE_SOURCE.lean' if c['supplier']=='NormalSixteenEighteenFutureSupport' else 'references/PARENT_SOURCE.lean'
  t=span(T(supplier),c['name']);ck('copy.'+c['name'],fp(t)==c['span'] and s.count(t)==1)
 old=J('references/OLDER_FUTURE_LEAN_VERIFICATION.json');ck('older_future_supplier_checked',old['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and fp(T('references/OLDER_FUTURE_SOURCE.lean'))==old['source'])
 sf=J('references/STANDARD_FRAME_FINAL_HANDOFF.json');ck('standard_frame_supplier_binding',fp(T('references/STANDARD_FRAME_SOURCE.lean'))==sf['source'] and sf['component']['commit']==bound['standard_frame_publication']['commit'])
 declarations=re.findall(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s);ck('eleven_current_declarations',len(declarations)==11);ck('new_declaration_set',declarations[-4:]==['ZeroReturnFrame','zero_return_frame_not_standard','zero_return_frame_next_support',E]);ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helper_fragment',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_new_public_proof_fragment',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=span(s,E).split(':= by',1)[1];ck('same_parent_application','same_u26_nine_one_nine_zero_future_return' in proof and 'refine ⟨current, ?_⟩' in proof)
 for n,t in [('actual_room_from_same_parent','current.1.2 q30nine u31nine q32eighteen u33twelve'),('actual_current_ports','current.2 q30nine u31nine q32eighteen u33twelve'),('same_future_generic_application','zero_return_frame_next_support (Q U L) L 34 hQ hB (by omega)'),('same_future_global_guards','hcQ hcB hcC hsmall frame'),('standard_frame_incompatible','zero_return_frame_not_standard (Q U L) L 34 frame'),('conditional_zero_return','have returned := next.2.2 q350')]:ck(n,t in proof)
 for t in ['ZeroReturnFrame (Q U L) L 34','¬ P196.Research.FutureNineFrame.Frame (Q U L) L 34','Q U L 34 = 18 →','Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36','Q U L 36 = 9 ∨ Q U L 36 = 18']:ck('appendix.'+t,t in bound['appendix'])
 ck('eighteen_not_excluded','Q U L 34 ≠ 18' not in bound['appendix'] and report['mathematical_consequence']['Q34_eighteen_retained'] is True)
 ck('not_unconditional_or_infinite',report['mathematical_consequence']['unconditional_nine_propagation'] is False and report['mathematical_consequence']['arbitrary_iteration_claimed'] is False)
 hist=J('SAVED_LOG_FORMAT_CORRECTION.json');before=J('history/REPORT_BEFORE_LOG_FORMAT_CORRECTION.json')
 ck('saved_format_report_bound',fp(T('SAVED_LOG_FORMAT_CORRECTION.json'))==run['saved_log_format_finalization']['binding'])
 ck('original_driver_report_retained',fp(T('history/REPORT_BEFORE_LOG_FORMAT_CORRECTION.json'))==hist['original_report'] and fp(T('history/DRIVER_WITH_POSITIVE_AXIOM_LIST_ONLY.py'))==hist['original_driver'])
 ck('original_actual_three_passes_retained',before['stages']==run['stages'] and before['source']==run['source'] and before['audit']==run['audit'] and before['object']==run['object'])
 ck('format_only_no_stage_repeat',hist['new_native_processes']==hist['old_stage_reruns']==0 and hist['source_audit_object_changed'] is False and before['status']=='RUNNING')
 ck('truthful_process_counts',run['native_processes_started']==run['launch_attempts']==report['current_source_actual_processes']==report['total_component_actual_processes']==3 and report['failed_attempts']==[])
 enc=J('OBJECT_ENCODING.json');z=b''
 for i,p in enumerate(enc['parts']):
  t=T(p['path']);d=base64.b64decode(t.strip(),validate=True);ck('part_order_'+str(i),p['index']==i and p['offset']==len(z));ck('part_encoded_'+str(i),fp(t)==p['encoded']);ck('part_decoded_'+str(i),fp(d)==p['decoded']);z+=d
 ck('exact_gzip',fp(z)==enc['gzip']);dec=zlib.decompressobj(31);raw=dec.decompress(z)+dec.flush();ck('single_complete_member',dec.eof and not dec.unused_data and not dec.unconsumed_tail);ck('same_reconstructed_object',fp(raw)==enc['object']==run['object']==report['object']);ck('raw_crc',f'{zlib.crc32(raw)&0xffffffff:08x}'==enc['raw_crc32']);ck('gzip_crc',f'{zlib.crc32(z)&0xffffffff:08x}'==enc['gzip_crc32'])
 for n,p in J('REFERENCE_BINDINGS.json')['rows'].items():ck('reference.'+n,fp(T('references/'+n))==p)
 ck('source_scope_limits',scope['all_native_limits']==run['limits']);ck('no_full_original_admission',run['full_original196_endpoint_compiled'] is False and report['full_original196_endpoint_compiled'] is False);ck('no_old_suite_or_provider',report['old_Lean_or_DATA_suite_reruns']==report['provider_calls']==report['external_finite_enumeration_runs']==0)
 failed=sum(not x['passed'] for x in rows)
 return dict(schema=1,status='PASS_CURRENT_COMPONENT_DATA' if not failed else 'FAIL',check_count=len(rows),failed=failed,checks=rows,Lean_calls=0,historical_suite_runs=0,finite_enumeration_runs=0)
if __name__=='__main__':
 r=verify(pathlib.Path(sys.argv[1]));pathlib.Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}));sys.exit(bool(r['failed']))
