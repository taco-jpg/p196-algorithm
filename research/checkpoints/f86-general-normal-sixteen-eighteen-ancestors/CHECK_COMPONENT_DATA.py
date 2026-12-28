import pathlib,json,re,hashlib,base64,zlib,sys
M='NormalSixteenEighteenAncestors';E='same_u26_nine_one_nine_eighteen_ancestor_ports'
def fp(b):
 if isinstance(b,str):b=b.encode()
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
  begin=i;i+=1;depth=1
  while depth:depth+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[begin:i])
 raise ValueError('interface')
def verify(P):
 text=lambda n:(P/n).read_text();j=lambda n:json.loads(text(n));rows=[]
 def ck(n,v):rows.append(dict(id=n,passed=bool(v)))
 s=text(M+'.lean');a=text(M+'Audit.lean');run=j('LEAN_VERIFICATION.json');report=j('COMPONENT_REPORT.json');bound=j('PARENT_BOUNDARY_BINDING.json');api=j('PUBLIC_INTERFACES.json');deps=j('INPUT_OBJECT_BINDINGS.json')
 ck('source_binding',fp(s)==run['source']==report['source']);ck('audit_binding',fp(a)==run['audit']==report['audit']);ck('three_selected_passes',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [x['stage'] for x in run['stages']]==['compile','official_replay','imported_audit'] and all(x['returncode']==0 and not x['timed_out'] for x in run['stages']))
 ck('strict_limits',run['limits']==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864))
 for st in run['stages']:
  n=st['stage'];ck(n+'.same_object',st['object']==run['object']);ck(n+'.exact_log',fp(text(st['log']))==st['log_binding']);ck(n+'.exact_resource',fp(text(st['resource_receipt_file']))==st['resource_receipt'])
  resource=j(st['resource_receipt_file']);ck(n+'.measured_memory',resource['memory']==[8589934592]*2);ck(n+'.measured_cpu',resource['cpu']==[60]*2);ck(n+'.measured_stack',resource['stack']==[67108864]*2);ck(n+'.single_cpu',len(resource['affinity'])==1)
  ck(n+'.postchecks',st['dependency_objects_unchanged'] and st['foundation_unchanged'] and st['runtime_unchanged']);ck(n+'.positive_within_wall',0<st['seconds']<60)
 ck('empty_official_replay',text('official_replay.log')=='')
 for f,ns,n in [('compile.log',M,E),('imported_audit.log',M+'Audit','literal_'+E)]:
  log=text(f);m=re.fullmatch("'P196.Research."+ns+'\\.'+n+"'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*",log);ck(f+'.whole_axiom_report',m is not None and 'sorryAx' not in log)
  axs={x.strip() for x in m.group(1).split(',') if x.strip()} if m else set();ck(f+'.standard_axioms',axs==set(run['axioms']) and axs<={'propext','Classical.choice','Quot.sound'})
 ck('exact_thirty_seven_dependencies',len(deps)==run['dependency_count']==37 and set(deps)==set(run['dependency_objects_before']))
 for p,h in deps.items():ck('dependency.'+p,run['dependency_objects_before'][p]['sha256']==h)
 ck('parent_object',deps['/workspace/scratch/cap-normal-sixteen-eighteen-nine-exclusion-0002/NormalSixteenEighteenNineExclusion.olean']=='3516604e14527dc6e53bcbc104b4d0c355faf40b930a44e305ea1638e32e5246')
 ck('parent_source',fp(text('references/PARENT_SOURCE.lean'))==bound['source']);ck('parent_literal_audit',fp(text('references/PARENT_AUDIT.lean'))==bound['audit'])
 gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);gp,cp,hp=interface(text('references/PARENT_SOURCE.lean'),'same_u26_nine_one_nine_eighteen_excludes_nine');gap,cap,hap=interface(text('references/PARENT_AUDIT.lean'),'literal_same_u26_nine_one_nine_eighteen_excludes_nine');go,_,_=interface(text('references/ORIGINAL49_SOURCE.lean'),'same_u26_nine_enters_uniform_phase')
 names=[n for g in gs for n in g[1:g.index(':')].split()];ck('exact_fifty_one_arguments',names==api['argument_names']==bound['arguments'] and len(names)==51)
 ck('original_forty_nine_binders_exact',gs[:-2]==go and gs[-2:]==['(hOne : U 28 = 1)','(hNine : U 29 = 9)'])
 ck('parent_telescope_exact',gs==gp==ga==gap);ck('complete_parent_source_conclusion',cp==bound['whole_parent_source_conclusion'] and cs=='('+cp+') ∧\n    '+bound['appendix']);ck('complete_parent_literal_conclusion',cap==bound['whole_parent_literal_conclusion'] and ca=='('+cap+') ∧\n    '+bound['appendix'])
 ck('source_complete_header',api['source_header']==hs);ck('audit_complete_header',api['literal_audit_header']==ha)
 copies=j('EXACT_PRIVATE_COPIES.json');ck('seven_private_copies',len(copies)==7)
 for c in copies:
  parent=text('references/RETURN_SOURCE.lean' if c['name'] in ['row_grow','zero_carry_upper'] else 'references/PARENT_SOURCE.lean');original=span(parent,c['name']);ck('copy.'+c['name'],fp(original)==c['span'] and s.count(original)==1)
 namesdecl=re.findall(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s);ck('seven_copies_three_helpers_one_public',len(namesdecl)==11 and namesdecl[-4:]==['after_eighteen_bounds','incoming_small_ancestor','three_transfer_ports',E]);ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a))
 proof=span(s,E).split(':= by',1)[1];ck('same_ancestor_transfer_used','same_matched_ancestor_transfer' in proof);ck('terminal_room_used','matched_terminal_room' in proof);ck('no_new_room_hypotheses','35 ≤ V' not in ''.join(gs) and '37 ≤ L' not in ''.join(gs));ck('lower_wrap_no_room_claim','new_width_claim' in report['mathematical_consequence']['ports'][0] and report['mathematical_consequence']['ports'][0]['new_width_claim'] is False)
 for p in report['mathematical_consequence']['ports']:
  ck('correlated_port_'+str(p['U33']),p['U33']-p['P33']==10 and p['U33'] in [12,13,14] and p['P33'] in [2,3,4])
 repair=j('EXACT_ATTEMPT2_REPAIR.json');oldsource=text('history/attempt1/'+M+'.lean');ck('source_repair_forward',oldsource.count(repair['before'])==1 and oldsource.replace(repair['before'],repair['after'],1)==s);ck('source_repair_inverse',s.count(repair['after'])==1 and s.replace(repair['after'],repair['before'],1)==oldsource)
 oldrun=j('history/attempt1/LEAN_VERIFICATION.json');ck('failed_compile_retained',oldrun['status']=='FAILED' and len(oldrun['stages'])==1 and oldrun['stages'][0]['returncode']==1 and not oldrun['stages'][0]['timed_out']);ck('failed_compile_log',fp(text('history/attempt1/compile.log'))==oldrun['stages'][0]['log_binding']);ck('failed_compile_no_object','object' not in oldrun)
 ar=j('audit_repair/EXACT_AUDIT_NAMESPACE_REPAIR.json');olda=text('history/attempt2_initial_audit/'+M+'Audit.lean');ck('audit_repair_forward',olda.replace(ar['before'],ar['after'],1)==a and olda.count(ar['before'])==1);ck('audit_repair_inverse',a.replace(ar['after'],ar['before'],1)==olda and a.count(ar['after'])==1);ck('literal_header_unchanged_by_audit_fix',interface(olda,'literal_'+E)[2]==ha)
 fr=j('history/attempt2_initial_audit/LEAN_VERIFICATION.json');ck('failed_audit_retained',[x['returncode'] for x in fr['stages']]==[0,0,1]);ck('failed_audit_error_exact',"unknown identifier '"+E+"'" in text('history/attempt2_initial_audit/imported_audit.log'));ck('same_compile_replay_reused',run['stages'][:2]==fr['stages'][:2]);ck('source_object_unchanged_during_audit_repair',run['source']==fr['source'] and run['object']==fr['object']);ck('honest_process_count',run['native_processes_started']==4 and run['total_all_attempts_processes']==5 and report['selected_source_sequence_actual_processes']==4 and report['total_component_actual_processes']==5)
 enc=j('OBJECT_ENCODING.json');compressed=b''
 for k,p in enumerate(enc['parts']):
  t=text(p['path']);b=base64.b64decode(t.strip(),validate=True);ck('part_order_'+str(k),p['index']==k and p['offset']==len(compressed));ck('part_encoded_'+str(k),fp(t)==p['encoded']);ck('part_decoded_'+str(k),fp(b)==p['decoded']);compressed+=b
 ck('gzip_exact',fp(compressed)==enc['gzip']);dec=zlib.decompressobj(31);raw=dec.decompress(compressed)+dec.flush();ck('one_complete_gzip_member',dec.eof and dec.unused_data==b'' and dec.unconsumed_tail==b'');ck('reconstructed_exact_object',fp(raw)==enc['object']==run['object']==report['object'])
 refs=j('REFERENCE_BINDINGS.json')
 for n,p in refs['rows'].items():ck('reference.'+n,fp((P/'references'/n).read_bytes())==p)
 ck('no_full_original_acceptance',run['full_original196_endpoint_compiled'] is False and report['accepted_pool_change']==0 and report['provider_calls']==0 and report['finite_enumerations']==0 and report['old_Lean_or_DATA_suite_reruns']==0)
 failed=sum(not r['passed'] for r in rows)
 return dict(schema=1,status='PASS_CURRENT_COMPONENT_DATA' if failed==0 else 'FAIL',check_count=len(rows),failed=failed,checks=rows,lean_processes=0,historical_suites=0)
if __name__=='__main__':
 d=verify(pathlib.Path(sys.argv[1]));pathlib.Path(sys.argv[2]).write_text(json.dumps(d,indent=2)+'\n');print(json.dumps({k:v for k,v in d.items() if k!='checks'}));sys.exit(bool(d['failed']))
