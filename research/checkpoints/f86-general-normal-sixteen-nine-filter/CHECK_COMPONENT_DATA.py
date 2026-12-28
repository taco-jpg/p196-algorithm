import base64,gzip,hashlib,json,pathlib,re,sys

def fp(d):
 if isinstance(d,str):d=d.encode()
 return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':'100644'}
def header(s,n):
 i=s.index('theorem '+n);return s[i:s.index(':=',i)].rstrip()
def split(h):
 i=h.index('(');d=0
 for j in range(i,len(h)):
  d+=(h[j]=='(')-(h[j]==')')
  if h[j]==':' and d==0:return h[:j],h[j+1:].strip()
 raise ValueError('header')
def args(h):
 b,_=split(h);i=b.index('(');out=[]
 while i<len(b):
  if b[i]!='(':i+=1;continue
  j=i+1;d=1
  while d:d+=(b[j]=='(')-(b[j]==')');j+=1
  out.extend(b[i+1:j-1].split(':',1)[0].split());i=j
 return out
def verify(directory):
 P=pathlib.Path(directory);rows=[]
 def txt(n):return(P/n).read_text()
 def obj(n):return json.loads(txt(n))
 def check(n,v):rows.append({'check':n,'pass':bool(v)})
 module='NormalSixteenNineFilter';source=txt(module+'.lean');audit=txt(module+'Audit.lean')
 v=obj('LEAN_VERIFICATION.json');report=obj('COMPONENT_REPORT.json');scope=obj('SOURCE_SCOPE.json');interfaces=obj('PUBLIC_INTERFACES.json')
 check('selected complete three-stage status',v['status']==report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
 check('current complete source',fp(source)==v['source']==report['source'])
 check('current complete literal audit',fp(audit)==v['audit']==report['audit'])
 check('strict unchanged resources',v['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
 check('three fresh actual processes only',v['native_processes_started']==v['launch_attempts']==3)
 check('ordered compile/replay/imported audit',[x['stage']for x in v['stages']]==['compile','official_replay','imported_audit'])
 check('axioms within the original allowed set',set(v['axioms'])<={'propext','Classical.choice','Quot.sound'} and 'sorryAx'not in source+audit)
 for stage in v['stages']:
  n=stage['stage'];check('actual successful stage '+n,stage['returncode']==0 and not stage['timed_out'] and 0<stage['seconds']<60)
  check('whole saved log '+n,fp((P/stage['log']).read_bytes())==stage['log_binding'])
  check('whole saved resource receipt '+n,fp((P/stage['resource_receipt_file']).read_bytes())==stage['resource_receipt'])
  m=obj(stage['resource_receipt_file']);check('measured limits '+n,m['memory']==[8589934592,8589934592]and m['cpu']==[60,60]and m['stack']==[67108864,67108864]and len(m['affinity'])==1)
  check('same object '+n,stage['object']==v['object']==report['object'])
  check('postchecks '+n,stage['dependency_objects_unchanged']and stage['foundation_unchanged']and stage['runtime_unchanged'])
 check('empty official replay payload',txt('official_replay.log')=='')
 public_names=list(interfaces)
 check('exact two exports',public_names==['future_nine_excludes_bad_next','same_u26_nine_one_nine_nine_next_rows'])
 for name in public_names:
  h=header(source,name);ah=header(audit,'literal_'+name)
  check('entire declared header '+name,h==interfaces[name]['header'])
  check('entire literal header '+name,ah==interfaces[name]['literal_audit_header'])
  check('source/audit exact arguments '+name,args(h)==args(ah)==interfaces[name]['argument_names'])
  check('literal direct application '+name,name+' '+' '.join(args(h))in audit)
 for log,ns,prefix in [('compile.log',module,''),('imported_audit.log',module+'Audit','literal_')]:
  pattern=''.join("'"+re.escape('P196.Research.'+ns+'.'+prefix+n)+"'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*"for n in public_names)
  matched=re.fullmatch(pattern,txt(log));check('entire exact axiom output '+log,matched is not None)
  if matched:
   for i,group in enumerate(matched.groups()):check('no extra axiom '+log+str(i),{x.strip()for x in group.split(',')if x.strip()}<={'propext','Classical.choice','Quot.sound'})
 refs=obj('REFERENCE_BINDINGS.json')
 for n,pin in refs['rows'].items():check('whole reference '+n,fp((P/'references'/n).read_bytes())==pin)
 parent=txt('references/NormalSixteenTerminalRoom.lean');parent_audit=txt('references/NormalSixteenTerminalRoomAudit.lean')
 retention=obj('PARENT_CONCLUSION_RETENTION.json');pn='same_u26_nine_one_nine_has_next_room';new='same_u26_nine_one_nine_nine_next_rows'
 pb,pt=split(header(parent,pn));_,plt=split(header(parent_audit,'literal_'+pn));nb,nt=split(header(source,new));lb,lt=split(header(audit,'literal_'+new))
 check('exact whole source parent conclusion',pt==retention['source_conclusion']and nt.startswith('(\n    '+pt+') ∧'))
 check('exact whole expanded literal parent conclusion',plt==retention['literal_conclusion']and lt.startswith('(\n    '+plt+') ∧'))
 check('all parent arguments retained',pb.replace('theorem '+pn,'theorem '+new,1)==nb)
 check('51 existing actual arguments',len(args(header(source,new)))==report['actual_arguments']==51)
 original=txt('references/UniformNineEntry.lean');old49=header(original,'same_u26_nine_enters_uniform_phase')
 check('original49 plus only hOne/hNine',args(header(source,new))==args(old49)+['hOne','hNine'])
 check('no new assumption or width premise',retention['only_added_hypotheses']==report['new_public_assumptions']==scope['new_public_assumptions']==[]and report['new_width_premises']==0)
 check('generic exact12 arguments',len(args(header(source,public_names[0])))==report['generic_arguments']==12)
 check('generic complete Frame expansion','Frame q L 28'in header(source,public_names[0]) and 'Frame q L 28'not in header(audit,'literal_'+public_names[0]))
 check('actual conclusion complete row expansion','NineNextRows'in nt and 'NineNextRows'not in lt)
 check('selected original history only','Q U L 30 = 9 → NineNextRows'in nt)
 check('same actual A/P witnesses retained',all(t in pt for t in ['33 ≤ V','35 ≤ L','A 31 + 3 = U 31','P 31 = A 31 + 10','Matched A V 31 (A 31)']))
 copies=obj('EXACT_COPY_AND_SETUP_BINDINGS.json');setup=txt('references/NormalSixteenComplementaryEntry.lean')
 for row in copies['exact_private_copies']:
  text=row['text'];check('complete exact copy '+row['name'],source.count(text)==1 and setup.count(text)==1 and fp(text)=={k:row[k]for k in ['bytes','sha256','git_blob_sha1','mode']})
 check('only five existing row copies',len(copies['exact_private_copies'])==scope['exact_private_row_copies']==5)
 adaptation=copies['adapted_private_setup'];prior=adaptation['original_complete'];check('whole prior setup exact',setup.count(prior)==1 and fp(prior)==adaptation['original_pin'])
 prefix=prior.split(':= by',1)[1];prefix=prefix[:prefix.index('  exact ⟨ql31, b31, bl31, cl31⟩')]
 removed=adaptation['removed_special_q31_nine_consequence'];check('unique omitted specialized consequence',prefix.count(removed)==1)
 expected=prefix.replace(removed,'',1).replace('  change carry B (L + 1) = 0 at hB0\n','  change carry B (L + 1) = 0 at hB0\n  change carry C (L + 1) = 0 at hC0\n  change (∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9) at hsmall\n',1)
 check('bounded exact shared setup adaptation',expected==adaptation['current_prefix']and source.count(expected)==1)
 check('no q31nine assumption in current generic','(h31 : q 31 = 9)'not in header(source,public_names[0]))
 check('actual small output used at both physical rows','(hsmall 30 (by omega)) (hsmall 31 (by omega))'in source)
 check('correct distinct Q and future reflected indices',all(t in source for t in ['carry q (L - 32)','carry B ((L + 1) - 32)','carry C ((L + 1) - 32)']))
 check('Q low31 derived as1','have ql31 : carry q 31 = 1'in source)
 check('future lowB31 zero and lowC31 one','have bl31 : carry B 31 = 0'in source and 'have cl31 : carry C 31 = 1'in source)
 check('current R low31 one retained','have rl31 : carry (R U L) 31 = 1'in source)
 check('no new trusted or failed proof placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source+audit))
 discovery=obj('references/SAVED_NEW_FUTURE_PORTS.json');check('saved finite evidence reused without recomputation',discovery['triple_count']==33 and discovery['future_count']==114 and retention['saved_finite_discovery_reused']['executions_this_task']==0)
 check('zero old finite reruns',scope['old_finite_enumeration_reruns']==report['old_finite_enumeration_reruns']==copies['old_finite_enumeration_runs']==0)
 deps=obj('INPUT_OBJECT_BINDINGS.json');check('31 exact preexisting dependencies',len(deps)==v['dependency_count']==report['dependency_count']==31)
 for path,sha in deps.items():
  d=pathlib.Path(path).read_bytes();check('current unchanged imported object '+path,fp(d)['sha256']==sha and fp(d)==v['dependency_objects_before'][path])
 enc=obj('OBJECT_ENCODING.json');chunks=[];offset=0
 for i,part in enumerate(enc['parts']):
  check('ordered object part '+str(i),part['index']==i and part['offset']==offset and part['path']==f'object_segments/part-{i:04d}.txt')
  text=txt(part['path']);check('whole encoded object part '+str(i),fp(text)==part['encoded'])
  d=base64.b64decode(text.rstrip('\n'),validate=True);check('whole decoded object part '+str(i),fp(d)==part['decoded']);chunks.append(d);offset+=len(d)
 packed=b''.join(chunks);check('complete single gzip carrier',fp(packed)==enc['gzip'])
 raw=gzip.decompress(packed);check('reconstructed exact stage object',fp(raw)==enc['object']==v['object'])
 check('same actual live object',raw==(P.parent/(module+'.olean')).read_bytes())
 guard=obj('PRELAUNCH_DISK_WRITE_FAILURE.json');check('disk failure strictly before process launch',guard['observed_free_bytes']==0 and guard['lean_processes_started']==0 and (P/'FAILED_PRELAUNCH_EMPTY_BUILDER.py').read_bytes()==b'')
 check('first Lean attempt only',report['failed_Lean_attempts']==0 and report['new_component_Lean_processes']==3)
 check('no full original endpoint acceptance',report['full_original196_endpoint_compiled']is False and scope['full_original196_endpoint_acceptance']is False)
 check('no native workflow/provider/pool operation',report['native_workflow_calls']==report['provider_calls']==report['accepted_pool_change']==0)
 check('P196 remains undecided',report['P196']==scope['P196']=='UNDECIDED')
 return {'schema':1,'status':'PASS'if all(x['pass']for x in rows)else'FAIL','checks':len(rows),'failed':sum(not x['pass']for x in rows),'records':rows,'execution_scope':'One new bounded DATA run, no historical suite or finite enumeration or Lean rerun.'}
if __name__=='__main__':
 r=verify(sys.argv[1]);p=pathlib.Path(sys.argv[2]);assert not p.exists();p.write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':r['status'],'checks':r['checks'],'failed':r['failed'],'failures':[x for x in r['records']if not x['pass']]}));raise SystemExit(0 if r['status']=='PASS'else 1)
