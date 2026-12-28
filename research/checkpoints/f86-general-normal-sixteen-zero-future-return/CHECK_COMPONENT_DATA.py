import pathlib,json,re,hashlib,base64,zlib,sys
M='NormalSixteenZeroFutureReturn';E='same_u26_nine_one_nine_zero_future_return'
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
 ck('source_bound',fp(s)==run['source']==report['source']);ck('audit_bound',fp(a)==run['audit']==report['audit']);ck('three_selected_passes',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [x['stage'] for x in run['stages']]==['compile','official_replay','imported_audit'] and all(x['returncode']==0 and not x['timed_out'] for x in run['stages']))
 ck('strict_limits',run['limits']==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864))
 for st in run['stages']:
  n=st['stage'];ck(n+'.same_object',st['object']==run['object']);ck(n+'.exact_log',fp(T(st['log']))==st['log_binding']);ck(n+'.exact_resource',fp(T(st['resource_receipt_file']))==st['resource_receipt']);r=J(st['resource_receipt_file']);ck(n+'.memory',r['memory']==[8589934592]*2);ck(n+'.cpu',r['cpu']==[60]*2);ck(n+'.stack',r['stack']==[67108864]*2);ck(n+'.affinity',len(r['affinity'])==1);ck(n+'.postchecks',st['dependency_objects_unchanged'] and st['foundation_unchanged'] and st['runtime_unchanged']);ck(n+'.elapsed',0<st['seconds']<60)
  ck(n+'.exact_target',st['command'][-1]==({'compile':M+'.lean','official_replay':M,'imported_audit':M+'Audit.lean'}[n]))
 ck('empty_replay',T('official_replay.log')=='')
 for file,namespace,prefix in [('compile.log',M,''),('imported_audit.log',M+'Audit','literal_')]:
  names=['future_zero_with_nine_double_high',E];log=T(file)
  pattern=''.join("'P196.Research."+re.escape(namespace+'.'+prefix+n)+"'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*" for n in names)
  match=re.fullmatch(pattern,log);ck(file+'.two_whole_axiom_reports',match is not None and 'sorryAx' not in log)
  sets=[{x.strip() for x in group.split(',') if x.strip()} for group in match.groups()] if match else []
  ck(file+'.standard_axioms',len(sets)==2 and all(x<={'propext','Classical.choice','Quot.sound'} for x in sets) and set().union(*sets)==set(run['axioms']))
 ck('forty_one_dependencies',len(deps)==run['dependency_count']==41 and set(deps)==set(run['dependency_objects_before']))
 for p,sha in deps.items():ck('dependency.'+p,run['dependency_objects_before'][p]['sha256']==sha)
 ck('exact_checked_parent_object',deps['/workspace/scratch/cap-normal-sixteen-twelve-matched-return-0001/NormalSixteenTwelveMatchedReturn.olean']=='a6a11eb23661c42d7b6d216b24be12c2af8ef60b16a355d3d2d964d7e079d7af')
 for f,key in [('references/PARENT_SOURCE.lean','source'),('references/PARENT_AUDIT.lean','audit')]:ck('parent_'+key,fp(T(f))==bound[key])
 gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);gp,cp,hp=interface(T('references/PARENT_SOURCE.lean'),'same_u26_nine_one_nine_twelve_returns_matched');gap,cap,hap=interface(T('references/PARENT_AUDIT.lean'),'literal_same_u26_nine_one_nine_twelve_returns_matched');go,_,_=interface(T('references/ORIGINAL49_SOURCE.lean'),'same_u26_nine_enters_uniform_phase')
 names=[n for g in gs for n in g[1:g.index(':')].split()];ck('actual_fifty_one_exact_names',names==api['actual']['argument_names']==bound['arguments'] and len(names)==51);ck('same_parent_binders',gs==ga==gp==gap);ck('same_original49_plus_two',gs[:-2]==go and gs[-2:]==['(hOne : U 28 = 1)','(hNine : U 29 = 9)']);ck('whole_parent_source_conclusion',cp==bound['whole_parent_source_conclusion'] and cs=='('+cp+') ∧\n    '+bound['appendix']);ck('whole_parent_literal_conclusion',cap==bound['whole_parent_literal_conclusion'] and ca=='('+cap+') ∧\n    '+bound['literal_appendix']);ck('exact_current_headers',hs==api['actual']['source_header'] and ha==api['actual']['literal_audit_header']);ck('literal_appendix_expanded',bound['literal_appendix']==bound['appendix'].replace(bound['new_row_application'],bound['new_row_expansion']))
 ck('actual_own_exact_audit_call','P196.Research.'+M+'.'+E+' '+' '.join(names) in a);ck('parent_row_alias_expanded','EighteenFutureRows' not in ca);ck('matched_alias_expanded',not re.search(r'\bMatched\b',ca))
 gg,cg,hg=interface(s,'future_zero_with_nine_double_high');gga,cga,hga=interface(a,'literal_future_zero_with_nine_double_high');gn=[n for g in gg for n in g[1:g.index(':')].split()]
 ck('generic_fourteen_names',len(gn)==14 and gn==api['generic']['argument_names']);ck('generic_exact_binders',gg==gga);ck('generic_exact_literal_conclusion',cg==cga);ck('generic_exact_headers',hg==api['generic']['source_header'] and hga==api['generic']['literal_audit_header']);ck('no_generic_nine_assumption','(hzero : q i = 0)' in gg and '(hBi : nextColumns q L i = 9)' in gg)
 ck('current_row_definition',span(s,'ZeroFutureReturnRows').split(':=',1)[1].strip()==bound['new_row_definition']);ck('current_row_alias_expanded','ZeroFutureReturnRows' not in ca)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('seven_complete_private_copies',len(copies)==7)
 for c in copies:
  supplier='references/OLDER_FUTURE_SOURCE.lean' if c['supplier']=='NormalSixteenEighteenFutureSupport' else 'references/PARENT_SOURCE.lean'
  t=span(T(supplier),c['name']);ck('copy.'+c['name'],fp(t)==c['span'] and s.count(t)==1)
 old=J('references/OLDER_FUTURE_LEAN_VERIFICATION.json');ck('older_future_supplier_checked',old['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and fp(T('references/OLDER_FUTURE_SOURCE.lean'))==old['source'])
 declarations=re.findall(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s);ck('thirteen_current_declarations',len(declarations)==13);ck('new_declaration_set',declarations[-6:]==['small_double_high','zero_growing_support','future_zero_with_nine_double_high','ZeroFutureReturnRows','zero_return_rows',E]);ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helper_fragment',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_new_public_proof_fragment',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=span(s,E).split(':= by',1)[1];ck('same_parent_application','same_u26_nine_one_nine_twelve_returns_matched' in proof and 'refine ⟨current, ?_⟩' in proof);ck('same_actual_zero_source','current.1.2 q30nine u31nine q32eighteen' in proof);ck('same_checked_future_source','current.1.1.2 q30nine u31nine q32eighteen' in proof);ck('same_matched_parent_source','current.2 q30nine u31nine q32eighteen u33twelve' in proof)
 for name,text in [('generic_application','future_zero_with_nine_double_high (Q U L) L 33 hQ hB'),('actual_B33','row_grow (Q U L) L 32 hQ'),('actual_zero_Qhigh33','row_high (Q U L) L 33 hQ'),('actual_Qlow33','row_low (Q U L) 32'),('exact_numeric_index_change','change ((Q U L 34 = 9'),('row_join','zero_return_rows _ _ _ _ _ _ _ uChoices'),('distinct_nine_and_eighteen','rcases qports with nine | eighteen')]:ck(name,text in proof)
 for name in ['Q U L 34 = 9 ∨ Q U L 34 = 18','carry (Q U L) 34 = 0','nextColumns (Q U L) L 34 = 9','ZeroFutureReturnRows','carry (Q U L) (L - 35) = 0','Q U L 34 = 18 → carry (Q U L) (L - 34) = 1']:ck('appendix.'+name,name in bound['appendix'])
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
