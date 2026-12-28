import base64,hashlib,json,pathlib,re,sys,zlib
root=pathlib.Path(sys.argv[1]).resolve();checks=[]
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def ck(n,c):checks.append({'name':n,'pass':bool(c)})
def text(n):return (root/n).read_text()
def js(n):return json.loads(text(n))
def norm(s):return ' '.join(s.split())
def header(s,n):
 i=s.index('theorem '+n);return s[i:s.index(':=',i)].rstrip()
def split(h):
 start=h.index('(');depth=0
 for i in range(start,len(h)):
  depth+=(h[i]=='(')-(h[i]==')')
  if h[i]==':' and depth==0:return h[:i],h[i+1:].strip()
 raise ValueError('header')
def groups(h):
 b,_=split(h);i=b.index('(');out=[]
 while i<len(b):
  if b[i]!='(':i+=1;continue
  j=i+1;depth=1
  while depth:depth+=(b[j]=='(')-(b[j]==')');j+=1
  out.append(norm(b[i+1:j-1]));i=j
 return out
def args(h):return [x for g in groups(h) for x in g.split(':',1)[0].split()]
module='NormalSixteenTerminalRoom';s=text(module+'.lean');a=text(module+'Audit.lean');v=js('LEAN_VERIFICATION.json');it=js('PUBLIC_INTERFACES.json');scope=js('SOURCE_SCOPE.json')
manifest=js('SOURCE_PACKET_MANIFEST.json')
for row in manifest['rows']:
 ck('whole_input:'+row['path'],all(fp((root/row['path']).read_bytes())[k]==row[k] for k in ['bytes','sha256','git_blob_sha1','mode']))
names=['same_u26_nine_one_nine_has_next_room']
ck('exact_two_public_names',re.findall(r'^theorem (\w+)',s,re.M)==names)
ck('source_import',re.findall(r'^import (.+)',s,re.M)==['NormalSixteenEighteenFilter'])
ck('audit_import',re.findall(r'^import (.+)',a,re.M)==[module])
ck('no_unsafe_or_placeholder',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s+'\n'+a))
for name,count in zip(names,[51]):
 sh=header(s,name);ah=header(a,'literal_'+name);arg=args(sh)
 ck('source_type:'+name,sh==it[name]['header'])
 ck('audit_type:'+name,ah==it[name]['literal_audit_header'])
 ck('ordered_args:'+name,arg==it[name]['argument_names'] and len(arg)==count)
 body=a[a.index(':=',a.index('theorem literal_'+name))+2:];body=body[:body.index('#print')].strip()
 ck('literal_application:'+name,body==name+' '+' '.join(arg))
 ck('literal_all_aliases_expanded:'+name,not re.search(r'\b(Frame|Matched|SixteenExitRows|EighteenNextRows)\b',ah))
parent=text('references/NormalSixteenEighteenFilter.lean');pa=text('references/NormalSixteenEighteenFilterAudit.lean');pn='same_u26_nine_one_nine_eighteen_next_rows';ret=js('PARENT_CONCLUSION_RETENTION.json')
pb,pt=split(header(parent,pn));pab,pat=split(header(pa,'literal_'+pn));nb,nt=split(header(s,names[0]));nab,nat=split(header(a,'literal_'+names[0]))
ck('parent_entire_source_conclusion',pt==ret['source_conclusion'] and nt.startswith('(\n    '+pt+') ∧\n'))
ck('parent_entire_literal_conclusion',pat==ret['literal_conclusion'] and nat.startswith('(\n    '+pat+') ∧\n'))
ck('same_full_parent_binders',groups(header(s,names[0]))==groups(header(parent,pn)))
original=text('references/UniformNineEntry.lean');oh=header(original,'same_u26_nine_enters_uniform_phase')
ck('original49_exact',groups(header(s,names[0]))[:-2]==groups(oh) and len(args(oh))==49)
ck('only_existing_branch_args',groups(header(s,names[0]))[-2:]==['hOne : U 28 = 1','hNine : U 29 = 9'])
ck('no_new_width',scope['new_public_assumptions']==[] and js('COMPONENT_REPORT.json')['new_width_premises']==0)
cop=js('EXACT_PRIVATE_COPIES.json');ck('three_exact_row_helpers',cop['count']==len(cop['copies'])==3)
for row in cop['copies']:
 ck('private_copy:'+row['name'],s[row['current_start']:].startswith(row['whole_text']) and parent[row['prior_start']:].startswith(row['whole_text']) and fp(row['whole_text'])==row['fingerprint'])
ck('two_new_private_proofs',len(re.findall(r'^private theorem ',s,re.M))==5)
ck('unconditional_derived_room',nt.endswith('(33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧\n      Matched A V 31 (A 31))'))
ck('same_next_matched_literal',nat.endswith('(33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧\n      (A 31 = A 31 + 9 * carry A (V - 31) ∧ carry A (31 + 1) = carry A (V - 31)))'))
ck('head_carry_and_terminal_exclusion','one_head_low_carries U L hU hT' in s and 'eighteen_three_all_zero_impossible _ _ _ bad' in s)
ck('index_only_transport','congrArg (fun n : Nat => n - 32) l33' in s and 'simpa only [u3,hind,ul1,tl1,rl1] using rows' in s)
oldsource=text('history/attempt1/'+module+'.lean'); oldaudit=text('history/attempt1/'+module+'Audit.lean'); delta=js('EXACT_ATTEMPT2_REPAIR.json'); op=delta['source_forward_inverse']
ck('one_unique_repair',oldsource.count(op['before'])==1 and s.count(op['after'])==1)
ck('whole_forward_inverse',oldsource.replace(op['before'],op['after'],1)==s and s.replace(op['after'],op['before'],1)==oldsource)
ck('source_delta_fingerprints',fp(oldsource)==delta['whole_source_before'] and fp(s)==delta['whole_source_after'])
ck('literal_audit_byte_unchanged',a==oldaudit and fp(a)==delta['whole_audit_unchanged'])
ck('public_header_byte_unchanged',header(s,names[0])==header(oldsource,names[0]))
oldv=js('history/attempt1/LEAN_VERIFICATION.json')
ck('prior_failure_preserved',oldv['status']=='FAILED' and len(oldv['stages'])==1 and oldv['stages'][0]['returncode']==1 and not oldv['stages'][0]['timed_out'])
ck('prior_failure_no_object','object' not in oldv and 'object' not in oldv['stages'][0])
ck('prior_failure_source_audit',oldv['source']==fp(oldsource) and oldv['audit']==fp(a))
ck('prior_original_log',fp(text('history/attempt1/compile.log'))==oldv['stages'][0]['log_binding'] and 'type mismatch' in text('history/attempt1/compile.log') and 'sorryAx' in text('history/attempt1/compile.log'))
ck('strict_resources_and_dependencies_preserved',oldv['limits']==v['limits'] and oldv['dependency_objects_before']==v['dependency_objects_before'])
ck('unchanged_driver',text('verify_three_stages.py')==text('history/attempt1/verify_three_stages.py'))
refs=js('REFERENCE_BINDINGS.json')
for name,pin in refs['rows'].items():ck('reference:'+name,fp((root/'references'/name).read_bytes())==pin)
ck('no_finite_enumeration',scope['old_finite_enumeration_reruns']==0)
ck('three_stage_success',v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(v['stages'])==3 and v['native_processes_started']==3)
ck('source_audit_pins',v['source']==fp(s) and v['audit']==fp(a))
ck('strict_limits',v['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
ck('no_full_endpoint_acceptance',v['full_original196_endpoint_compiled'] is False and v['P196']=='UNDECIDED' and v['accepted_pool_change']==0)
ck('no_old_or_provider_runs',v['old_stage_reruns']==v['provider_calls']==0)
dep=js('INPUT_OBJECT_BINDINGS.json');ck('30_dependencies',len(dep)==v['dependency_count']==len(v['dependency_objects_before'])==30)
for path,sha in dep.items():
 pin=fp(pathlib.Path(path).read_bytes());ck('live_dependency:'+path,pin==v['dependency_objects_before'][path] and pin['sha256']==sha)
for st,expected in zip(v['stages'],['compile','official_replay','imported_audit']):
 ck('actual_stage:'+expected,st['stage']==expected and st['returncode']==0 and not st['timed_out'] and 0<st['seconds']<60)
 ck('whole_log:'+expected,fp(text(st['log']))==st['log_binding'])
 ck('whole_resource:'+expected,fp(text(st['resource_receipt_file']))==st['resource_receipt'])
 rr=js(st['resource_receipt_file']);ck('actual_limits:'+expected,rr['memory']==[8589934592]*2 and rr['cpu']==[60]*2 and rr['stack']==[67108864]*2 and len(rr['affinity'])==1)
 ck('same_object_and_imports:'+expected,st['object']==v['object'] and st['dependency_objects_unchanged'] and st['foundation_unchanged'] and st['runtime_unchanged'])
 if expected=='official_replay':
  ck('empty_official_replay',text(st['log'])=='' and st['command'][-1]==module)
 else:
  prefix='P196.Research.'+module+('Audit.literal_' if expected=='imported_audit' else '.')
  pattern=''.join("'"+re.escape(prefix+n)+r"'\s+depends on axioms:\s*\[([^\]]*)\]\s*" for n in names);m=re.fullmatch(pattern,text(st['log']))
  ck('whole_axiom_report:'+expected,bool(m) and all(set(x.strip() for x in group.split(','))<= {'propext','Classical.choice','Quot.sound'} for group in m.groups()))
enc=js('OBJECT_ENCODING.json');compressed=b''
for i,part in enumerate(enc['parts']):
 b=(root/part['path']).read_bytes();raw=base64.b64decode(b.strip(),validate=True)
 ck('ordered_object_part:'+str(i),part['index']==i and part['offset']==len(compressed) and fp(b)==part['encoded'] and fp(raw)==part['decoded']);compressed+=raw
dz=zlib.decompressobj(31);binary=dz.decompress(compressed)+dz.flush()
ck('one_complete_gzip',dz.eof and not dz.unused_data and not dz.unconsumed_tail and fp(compressed)==enc['gzip'])
ck('same_compiled_raw_object',fp(binary)==enc['object']==v['object'] and binary==(root.parent/(module+'.olean')).read_bytes())
out={'schema':1,'status':'PASS' if all(r['pass'] for r in checks) else 'FAIL','checks':len(checks),'failed':sum(not r['pass'] for r in checks),'records':checks,'Lean_stage_reruns':0,'finite_enumeration_reruns':0,'provider_calls':0}
pathlib.Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:out[k] for k in ['status','checks','failed']}))
if out['failed']:print(json.dumps([r for r in checks if not r['pass']],indent=2));sys.exit(1)
