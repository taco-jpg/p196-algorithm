import pathlib,json,re,hashlib,base64,zlib,sys
M='NormalSixteenEighteenFutureSupport';E='same_u26_nine_one_nine_eighteen_future_support';G='future_nine_eighteen_successor_support'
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
 ck('empty_replay',T('official_replay.log')=='')
 for file,namespace,name in [('compile.log',M,E),('imported_audit.log',M+'Audit','literal_'+E)]:
  log=T(file);match=re.fullmatch("'P196.Research."+namespace+'\\.'+name+"'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*",log);ck(file+'.whole_axiom_report',match is not None and 'sorryAx' not in log);axioms={x.strip() for x in match.group(1).split(',')} if match else set();ck(file+'.standard_axioms',axioms==set(run['axioms']) and axioms<={'propext','Classical.choice','Quot.sound'})
 ck('thirty_eight_dependencies',len(deps)==run['dependency_count']==38 and set(deps)==set(run['dependency_objects_before']))
 for p,sha in deps.items():ck('dependency.'+p,run['dependency_objects_before'][p]['sha256']==sha)
 ck('exact_checked_parent_object',deps['/workspace/scratch/cap-normal-sixteen-eighteen-ancestors-0002/NormalSixteenEighteenAncestors.olean']=='737388f55bdb24d828e0bd221323ecdf6ac84c7644dbbe76e48485e9552f3d48')
 for f,key in [('references/PARENT_SOURCE.lean','source'),('references/PARENT_AUDIT.lean','audit')]:ck('parent_'+key,fp(T(f))==bound[key])
 gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);gp,cp,hp=interface(T('references/PARENT_SOURCE.lean'),'same_u26_nine_one_nine_eighteen_ancestor_ports');gap,cap,hap=interface(T('references/PARENT_AUDIT.lean'),'literal_same_u26_nine_one_nine_eighteen_ancestor_ports');go,_,_=interface(T('references/ORIGINAL49_SOURCE.lean'),'same_u26_nine_enters_uniform_phase')
 names=[n for g in gs for n in g[1:g.index(':')].split()];ck('actual_fifty_one_exact_names',names==api['actual']['argument_names']==bound['arguments'] and len(names)==51);ck('same_parent_binders',gs==ga==gp==gap);ck('same_original49_plus_two',gs[:-2]==go and gs[-2:]==['(hOne : U 28 = 1)','(hNine : U 29 = 9)']);ck('whole_parent_source_conclusion',cp==bound['whole_parent_source_conclusion'] and cs=='('+cp+') ∧\n    '+bound['appendix']);ck('whole_parent_literal_conclusion',cap==bound['whole_parent_literal_conclusion'] and ca=='('+cap+') ∧\n    '+bound['literal_appendix']);ck('exact_current_headers',hs==api['actual']['source_header'] and ha==api['actual']['literal_audit_header'])
 gg,cg,hg=interface(s,G);gga,cga,hga=interface(a,'literal_'+G);gn=[n for g in gg for n in g[1:g.index(':')].split()];ck('generic_fifteen_complete_args',gn==api['generic']['argument_names'] and len(gn)==15);ck('generic_full_literal_type',gg==gga and cg==cga and hg==api['generic']['source_header'] and hga==api['generic']['literal_audit_header']);ck('generic_own_exact_audit_call','P196.Research.'+M+'.'+G+' '+' '.join(gn) in a);ck('actual_own_exact_audit_call','P196.Research.'+M+'.'+E+' '+' '.join(names) in a);ck('no_new_row_alias_in_literal','EighteenFutureRows' not in ca)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('eleven_complete_private_copies',len(copies)==11)
 for c in copies:
  provider=T('references/GENERIC_NINE_EIGHTEEN_NINE_SOURCE.lean' if c['supplier']=='ComplementaryFutureNineEighteenNine' else 'references/OLDER_EXCLUSION_SOURCE.lean');t=span(provider,c['name']);ck('copy.'+c['name'],fp(t)==c['span'] and s.count(t)==1)
 declarations=re.findall(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s);ck('seventeen_current_declarations',len(declarations)==17);ck('new_declaration_set',declarations[-6:]==['high_small_successor','growing_eighteen_support',G,'EighteenFutureRows','eighteen_following_rows',E]);ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a))
 definition=span(s,'EighteenFutureRows').split(':=',1)[1].strip();pairs=re.findall(r'\(u = (\d+) ∧ t = (\d+) ∧ r = (\d+) ∧ q = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+)\)',definition);tuple_rows=[[int(x) for x in r] for r in pairs];ck('nine_exact_correlated_rows',len(tuple_rows)==9 and tuple_rows==report['mathematical_consequence']['correlated_rows']==J('PREEXECUTION.json')['rows']);ck('reported_q_values',sorted(set(r[3] for r in tuple_rows))==report['mathematical_consequence']['Q33_allowed']==[0,5,6,7,8,14,15,16,17])
 termmap=['U 33','T U L 33','R U L 33','Q U L 33','carry U (L - 34)','carry (T U L) (L - 34)','carry (R U L) (L - 34)']
 for i,r in enumerate(tuple_rows):ck('literal_row_'+str(i),'('+' ∧ '.join(x+' = '+str(v) for x,v in zip(termmap,r))+')' in ca)
 actualproof=span(s,E).split(':= by',1)[1];ck('actual_future_call',G+' (Q U L) L 31 hQ hB' in actualproof);ck('retained_q9_exclusion','have qNotNine := current.1.2 q30nine u31nine q32eighteen' in actualproof);ck('same_ancestor_port_retained','obtain ⟨uLo,uHi,_sameU,_pl33,_ph33,_ports⟩ := current.2' in actualproof);ck('lowC33_zero_exposed','carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0' in cs);ck('highC33_one_exposed','carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1' in cs)
 repair=J('EXACT_INDEX_NORMALIZATION_REPAIR.json');old=T('history/attempt1/'+M+'.lean');ck('one_exact_source_forward',old.count(repair['before'])==1 and old.replace(repair['before'],repair['after'],1)==s);ck('one_exact_source_inverse',s.count(repair['after'])==1 and s.replace(repair['after'],repair['before'],1)==old);ck('source_repair_pins',fp(old)==repair['original_source'] and fp(s)==repair['current_source']);ck('audit_unchanged',T('history/attempt1/'+M+'Audit.lean')==a);ck('complete_public_types_unchanged',interface(old,E)[2]==hs and interface(old,G)[2]==hg);ck('all_private_bodies_unchanged_after_failure',all(span(old,n)==span(s,n) for n in declarations if n!=E))
 fr=J('history/attempt1/LEAN_VERIFICATION.json');ck('first_failure_retained',fr['status']=='FAILED' and len(fr['stages'])==1 and fr['stages'][0]['returncode']==1 and not fr['stages'][0]['timed_out']);ck('first_failure_exact_log',fp(T('history/attempt1/compile.log'))==fr['stages'][0]['log_binding']);ck('index_error_actual','Q U L (31 + 2)' in T('history/attempt1/compile.log') and 'Q U L 33' in T('history/attempt1/compile.log'));ck('no_first_object','object' not in fr);ck('honest_four_component_processes',run['native_processes_started']==3 and fr['native_processes_started']==1 and report['total_component_actual_processes']==4)
 enc=J('OBJECT_ENCODING.json');z=b''
 for i,p in enumerate(enc['parts']):
  t=T(p['path']);d=base64.b64decode(t.strip(),validate=True);ck('part_order_'+str(i),p['index']==i and p['offset']==len(z));ck('part_encoded_'+str(i),fp(t)==p['encoded']);ck('part_decoded_'+str(i),fp(d)==p['decoded']);z+=d
 ck('exact_gzip',fp(z)==enc['gzip']);dec=zlib.decompressobj(31);raw=dec.decompress(z)+dec.flush();ck('single_complete_member',dec.eof and not dec.unused_data and not dec.unconsumed_tail);ck('same_reconstructed_object',fp(raw)==enc['object']==run['object']==report['object']);ck('raw_crc',f'{zlib.crc32(raw)&0xffffffff:08x}'==enc['raw_crc32'])
 for n,p in J('REFERENCE_BINDINGS.json')['rows'].items():ck('reference.'+n,fp(T('references/'+n))==p)
 ck('source_scope_limits',scope['all_native_limits']==run['limits']);ck('no_full_original_admission',run['full_original196_endpoint_compiled'] is False and report['full_original196_endpoint_compiled'] is False);ck('no_old_suite_or_provider',report['old_Lean_or_DATA_suite_reruns']==report['provider_calls']==report['external_finite_enumeration_runs']==0)
 failed=sum(not x['passed'] for x in rows)
 return dict(schema=1,status='PASS_CURRENT_COMPONENT_DATA' if not failed else 'FAIL',check_count=len(rows),failed=failed,checks=rows,Lean_calls=0,historical_suite_runs=0,finite_enumeration_runs=0)
if __name__=='__main__':
 r=verify(pathlib.Path(sys.argv[1]));pathlib.Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}));sys.exit(bool(r['failed']))
