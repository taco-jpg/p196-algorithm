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
module='NormalSixteenEighteenFilter';s=text(module+'.lean');a=text(module+'Audit.lean');v=js('LEAN_VERIFICATION.json');it=js('PUBLIC_INTERFACES.json');scope=js('SOURCE_SCOPE.json')
manifest=js('SOURCE_PACKET_MANIFEST.json')
for row in manifest['rows']:
 ck('whole_input:'+row['path'],all(fp((root/row['path']).read_bytes())[k]==row[k] for k in ['bytes','sha256','git_blob_sha1','mode']))
names=['future_eighteen_excludes_bad_next','same_u26_nine_one_nine_eighteen_next_rows']
ck('exact_two_public_names',re.findall(r'^theorem (\w+)',s,re.M)==names)
ck('source_import',re.findall(r'^import (.+)',s,re.M)==['NormalSixteenComplementaryEntry'])
ck('audit_import',re.findall(r'^import (.+)',a,re.M)==[module])
ck('no_unsafe_or_placeholder',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s+'\n'+a))
for name,count in zip(names,[12,51]):
 sh=header(s,name);ah=header(a,'literal_'+name);arg=args(sh)
 ck('source_type:'+name,sh==it[name]['header'])
 ck('audit_type:'+name,ah==it[name]['literal_audit_header'])
 ck('ordered_args:'+name,arg==it[name]['argument_names'] and len(arg)==count)
 body=a[a.index(':=',a.index('theorem literal_'+name))+2:];body=body[:body.index('#print')].strip()
 ck('literal_application:'+name,body==name+' '+' '.join(arg))
 ck('literal_all_aliases_expanded:'+name,not re.search(r'\b(Frame|Matched|SixteenExitRows|EighteenNextRows)\b',ah))
parent=text('references/NormalSixteenComplementaryEntry.lean');pa=text('references/NormalSixteenComplementaryEntryAudit.lean');pn='same_u26_nine_one_nine_complementary_entry';ret=js('PARENT_CONCLUSION_RETENTION.json')
pb,pt=split(header(parent,pn));pab,pat=split(header(pa,'literal_'+pn));nb,nt=split(header(s,names[1]));nab,nat=split(header(a,'literal_'+names[1]))
ck('parent_entire_source_conclusion',pt==ret['source_conclusion'] and nt.startswith('(\n    '+pt+') ∧\n'))
ck('parent_entire_literal_conclusion',pat==ret['literal_conclusion'] and nat.startswith('(\n    '+pat+') ∧\n'))
ck('same_full_parent_binders',groups(header(s,names[1]))==groups(header(parent,pn)))
original=text('references/UniformNineEntry.lean');oh=header(original,'same_u26_nine_enters_uniform_phase')
ck('original49_exact',groups(header(s,names[1]))[:-2]==groups(oh) and len(args(oh))==49)
ck('only_existing_branch_args',groups(header(s,names[1]))[-2:]==['hOne : U 28 = 1','hNine : U 29 = 9'])
ck('no_new_width',scope['new_public_assumptions']==[] and js('COMPONENT_REPORT.json')['new_width_premises']==0)
frame='(q 28 = 9 ∧ carry q 28 = 0 ∧ carry q (L - 28) = 1 ∧ nextColumns q L 28 = 9 ∧ carry (nextColumns q L) 28 = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) 28 = 0)'
ck('literal_generic_Frame_expansion',norm(header(s,names[0]).replace('theorem '+names[0],'theorem literal_'+names[0],1).replace('Frame q L 28',frame))==norm(header(a,'literal_'+names[0])))
cop=js('EXACT_PRIVATE_COPIES.json');ck('five_exact_row_helpers',cop['count']==len(cop['copies'])==5)
for row in cop['copies']:
 ck('private_copy:'+row['name'],s[row['current_start']:].startswith(row['whole_text']) and parent[row['prior_start']:].startswith(row['whole_text']) and fp(row['whole_text'])==row['fingerprint'])
ck('new_arithmetic_proof_count',len(re.findall(r'^private theorem ',s,re.M))==8)
ck('four_exclusions','q 31 ≠ 8 ∧ q 31 ≠ 12 ∧ q 31 ≠ 13 ∧ q 31 ≠ 17' in header(s,names[0]))
ck('six_disjunct_definition',s.count('def EighteenNextRows')==1 and s[s.index('def EighteenNextRows'):s.index('private theorem eighteen_bad_q_to_B')].count(' ∨\n')==5)
ck('grouped_U4_U9_last_row','((u = 4 ∨ u = 9) ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ a = 0 ∧ b = 0 ∧ c = 0)' in s)
ck('same_actual_functions','eighteen_next_row_scalar (U 31) (T U L 31) (R U L 31) (Q U L 31)' in s)
ck('terminal_case_retained','V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10' in pt and 'V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10' in pat)
ck('proof_uses_current_exclusion','future_eighteen_excludes_bad_next (Q U L) L hQ hB l33 hcQ hcB hcC' in s)
refs=js('REFERENCE_BINDINGS.json')
for name,pin in refs['rows'].items():ck('reference:'+name,fp((root/'references'/name).read_bytes())==pin)
ck('finite_discovery_not_rerun',scope['old_finite_enumeration_reruns']==0 and js('references/SAVED_NEW_FUTURE_PORTS.json')['status']=='NEW_FINITE_EXPLORATION_NOT_LEAN_ACCEPTANCE')
ck('three_stage_success',v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(v['stages'])==3 and v['native_processes_started']==3)
ck('source_audit_pins',v['source']==fp(s) and v['audit']==fp(a))
ck('strict_limits',v['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
ck('no_full_endpoint_acceptance',v['full_original196_endpoint_compiled'] is False and v['P196']=='UNDECIDED' and v['accepted_pool_change']==0)
ck('no_old_or_provider_runs',v['old_stage_reruns']==v['provider_calls']==0)
dep=js('INPUT_OBJECT_BINDINGS.json');ck('29_dependencies',len(dep)==v['dependency_count']==len(v['dependency_objects_before'])==29)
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
