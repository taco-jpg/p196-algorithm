import pathlib,json,hashlib,re,difflib,sys
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def spans(s):
 ms=list(re.finditer(r'(?m)^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)',s))
 return [(m.group(1),s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())],s[m.start():s.index(':=',m.start())]) for i,m in enumerate(ms)]
def telescope(h):
 i=h.index('(');groups=[]
 while i<len(h):
  if h[i]==':':return groups,h[i+1:]
  if h[i]!='(':i+=1;continue
  a=i;i+=1;d=1
  while d:d+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[a:i])
 raise ValueError('telescope')
def verify(B):
 T=lambda n:(B/n).read_text();J=lambda n:json.loads(T(n));records=[]
 def ck(n,v):records.append(dict(id=n,passed=bool(v)))
 C='inputs/candidate/';old=T(C+'SOURCE_REVIEWED.lean.txt');new=T(C+'FULL_SOURCE_FOCUSED_PROPOSAL_UNCOMPILED.lean.txt');audit=T(C+'FULL_AUDIT_UNCHANGED.lean.txt');claim=J(C+'FOCUSED_SOURCE_REVIEW.json');prior=J('inputs/PRIOR_REVIEW.json')
 for row in J('LOCAL_INPUT_IDENTITIES.json')['rows']:
  actual=fp(T(row['path']));ck('whole_input.'+row['path'],all(actual[k]==row[k] for k in actual))
 ck('exact_old',fp(old)==claim['reviewed_source'] and fp(old)['sha256']=='b20da1e06d32d0b49a81730f3d6907d95f2d8a2279273ac883b07a1027bbfce2');ck('exact_new',fp(new)==claim['proposed_source'] and fp(new)['sha256']=='58fd48015d3b5edfc25ecbfd1a2c2d39d44b414e448071af9bbb59ccab14f438');ck('exact_audit',fp(audit)==claim['literal_audit_unchanged'] and fp(audit)['sha256']=='a7a117fa3dc57e68e9f9958f7b42ced0186fc99e51c916672492adedeb7be89e')
 ck('three_operations',len(claim['operations'])==3);fwd=old
 for i,e in enumerate(claim['operations']):
  ck('before_unique_'+str(i),fwd.count(e['before'])==1);fwd=fwd.replace(e['before'],e['after'],1)
 ck('whole_forward',fwd==new);inv=new
 for i,e in reversed(list(enumerate(claim['operations']))):
  ck('after_unique_'+str(i),inv.count(e['after'])==1);inv=inv.replace(e['after'],e['before'],1)
 ck('whole_inverse',inv==old);ck('exact_diff',T(C+'EXACT_FOCUSED_PROPOSAL.patch')==''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='public125',tofile='source_only_focused_proposal')))
 so=spans(old);sn=spans(new);ck('fifty_declarations',len(so)==len(sn)==50);ck('names_order',[r[0] for r in so]==[r[0] for r in sn]);pred='eleven_twelve_predecessor_scalar';pub=so[-1][0]
 for i,(a,b) in enumerate(zip(so,sn)):
  ck('header_'+str(i+1),a[2].replace('(hPlo :','(_hPlo :',1).replace('(hPhi :','(_hPhi :',1)==b[2] if a[0]==pred else a[2]==b[2])
  if a[0]!=pub:ck('nonpublic_body_'+str(i+1),a[1][len(a[2]):]==b[1][len(b[2]):])
 ck('forty_eight_complete_declarations',sum(a[1]==b[1] for a,b in zip(so,sn))==48)
 op=next(x for x in so if x[0]==pred);np=next(x for x in sn if x[0]==pred);po,co=telescope(op[2]);pn,cn=telescope(np[2]);ck('private_types_order_result',[re.sub(r'^\([^:]*:','(:',x) for x in po]==[re.sub(r'^\([^:]*:','(:',x) for x in pn] and co==cn);ck('binder_names_not_used_in_body',not re.search(r'\b(?:hPlo|hPhi|_hPlo|_hPhi)\b',np[1][len(np[2]):]));ck('private_fragment_exact',op[1].count(T(C+'DECL45_PROOF_UNCHANGED.lean.txt'))==np[1].count(T(C+'DECL45_PROOF_UNCHANGED.lean.txt'))==1)
 os=old.index('theorem '+pub);ns=new.index('theorem '+pub);oi=old.index(':= by',os);ni=new.index(':= by',ns)
 ck('public_header',old[os:oi]==new[ns:ni]==T(C+'PUBLIC_HEADER_UNCHANGED.lean.txt'));ck('old_public_fragment',old[oi:]==T(C+'PUBLIC_PROOF_REVIEWED.lean.txt'));ck('new_public_fragment',new[ni:]==T(C+'PUBLIC_PROOF_PROPOSED.lean.txt'));ck('imports',re.findall(r'(?m)^import .*$',old)==re.findall(r'(?m)^import .*$',new));ck('print_suffix',old[old.index('#print axioms',oi):]==new[new.index('#print axioms',ni):]);ck('no_placeholder',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',new))
 ck('prior_source',all(prior['source'][k]==fp(old)[k] for k in fp(old)));ck('prior_audit',all(prior['audit'][k]==fp(audit)[k] for k in fp(audit)));ck('prior_scoped_uncompiled','SCOPED' in prior['status'] and prior['compiled'] is False)
 ck('full_source_type',new[ns:ni]=='theorem '+pub+prior['complete_source_type']+' ' and prior['complete_source_type']==prior['full_type']);ai=audit.index('example');az=audit.index(':=',ai);ck('full_literal_type',audit[ai:az]=='example'+prior['complete_literal_audit_type']+' ' and prior['complete_literal_audit_type']==prior['full_literal_type'])
 groups,_=telescope(new[ns:ni]);names=[n for g in groups for n in g[1:g.index(':')].split()];ck('original17',names==['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']);ck('original14',prior['original_premises']==len(names)-3==14);ck('original5',prior['original_conclusion_implications']==5 and new[ni:].startswith(':= by\n  intro hUfour hUfive hUseven hUeight hUnine\n'))
 for i,e in enumerate(J('inputs/PRIOR_SOURCE_COMPARISON.json')['edits']):ck('prior125_retained_'+str(i),new.count(e['after'])==old.count(e['after'])==1)
 definition=T(C+'ElevenTwelveNextRows_REFERENCE.lean.txt');provider=J('inputs/NEXT_ROWS_PROVIDER_BINDING.json');ps=T('inputs/NEXT_ROWS_PROVIDER_SOURCE.lean.txt');ck('exact_provider',fp(ps)==provider['source'] and fp(definition)==provider['fragment'] and ps.count(definition)==1);ck('known_provider',provider['commit']=='3a5a5929db64ee3f3cbac504014bbeacda2aa9c7' and provider['source']['sha256']=='f4f525bcabfb80e308ef3fde3038aa3c41f67ee970eac3667d32b2f6ab259413')
 vals=re.findall(r'\(u = (\d+) ∧ v = (\d+) ∧ w = (\d+) ∧ q = (\d+) ∧ a = (\d+) ∧ b = (\d+) ∧ c = (\d+)\)',definition);rows=[[int(x) for x in r] for r in vals];ck('ten_exact_rows',len(rows)==10 and rows==claim['T_R_projection']['all_ten_rows'])
 for i,r in enumerate(rows):ck('existing_row_bounds_'+str(i),15<=r[1]<=18 and 10<=r[2]<=17)
 public=new[ni:];start=public.index('  have hTR21bounds :');stop=public.index('  have hTl21bit',start);block=public[start:stop]
 for name,literal in [('ten_cases','rcases hRows21 with '+' | '.join(['hr']*10)),('conjuncts','rcases hr with ⟨_, hTvalue, hRvalue, _, _, _, _⟩'),('rewrite_decide','rw [hTvalue, hRvalue]\n      decide'),('local_unfold','unfold ElevenTwelveNextRows at hRows21'),('T_projection','hTR21bounds.1')]:ck(name,literal in block)
 ck('no_joint_omega','omega' not in block);ck('R_projection','hTR21bounds.2' in public[stop:]);ck('rows_retained_outside','hRows21 hForwardBounds' in public[stop:]);ck('later_proof_exact',old[old.index('  have hRl21bit',oi):]==new[new.index('  have hRl21bit',ni):])
 lint=T(C+'Lean419_UNUSED_VARIABLES_PRIMARY.lean.txt');ck('linter_body',fp(lint)==claim['linter_basis']['primary_source']);ck('default_tactic_lint','register_builtin_option linter.unusedVariables.analyzeTactics : Bool := {\n  defValue := false' in lint);ck('underscore_rule','if s.startsWith "_" then return true' in lint);ck('linter_not_disabled','set_option linter.unusedVariables' not in new)
 for i in [127,128]:
  d='inputs/diagnostic'+str(i)+'/';run=J(d+'RUN.json');scope=J(d+'FAILURE_SCOPE.json');log=T(d+'ORIGINAL_STDOUT_STDERR.log');ck(d+'source',run['original_source']==fp(old));ck(d+'log',fp(log)==run['log']);ck(d+'resource',fp(T(d+'RESOURCE.json'))==run['resource']);ck(d+'unaccepted',run['diagnostic_only'] and run['native_acceptance'] is False and scope['native_admission'] is False);ck(d+'warningAsError','-DwarningAsError=true' in run['command']);ck(d+'terminal',run['returncode']==scope['returncode'] and run['seconds']==scope['seconds'] and run['timed_out'] is False)
  if i==127:ck('two_actual_unused_errors','unused variable `hPlo`' in log and 'unused variable `hPhi`' in log);ck('separate_instrumentation_error',"unknown constant 'Lean.Elab.Tactic.TacticM'" in log and scope['first_public_tactic_executed'] is False)
  else:ck('last_marker_exact',log.endswith('P196_REFINED_PUBLIC_PROGRESS TACTIC 092 PUBLIC_LINE 213 omega\n') and 'TACTIC 093' not in log);ck('kill_cause_unknown',run['returncode']==-9 and scope['kill_cause_established'] is False);ck('no_object_replay_audit',scope['object'] is None and scope['official_replay_started'] is False and scope['full_literal_audit_started'] is False)
 ck('author_no_execution',claim['native_processes']==claim['historical_suites_rerun']==claim['controller_original_actions']==0 and claim['full_module_approval'] is False)
 failed=sum(not r['passed'] for r in records)
 return dict(schema=1,status='PASS_FOCUSED_ROW_PROJECTION_SOURCE_DATA' if not failed else 'FAIL',check_count=len(records),failed=failed,checks=records,Lean_calls=0,finite_enumeration_runs=0,historical_suite_runs=0,author_builder_runs=0)
if __name__=='__main__':
 r=verify(pathlib.Path(sys.argv[1]));pathlib.Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}));sys.exit(bool(r['failed']))
