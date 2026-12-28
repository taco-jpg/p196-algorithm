from pathlib import Path
import json,hashlib,re,gzip,base64,sys
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def decls(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s))
 return {m.group(1):s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)].rstrip() for i,m in enumerate(ms)}
def verify(root):
 r=Path(root);checks=[]
 def raw(n):return (r/n).read_bytes()
 def js(n):return json.loads(raw(n))
 def ck(n,a,b=True):checks.append({'name':n,'passed':a==b})
 m=js('RESULT_AND_SCOPE.json')['module'];s=raw(m+'.lean').decode();a=raw(m+'Audit.lean').decode();v=js('LEAN_VERIFICATION.json');x=js('LITERAL_TYPE_EXPANSION.json')
 ck('source',fp(s.encode()),v['source']);ck('audit',fp(a.encode()),v['audit']);ck('status',v['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
 ck('no_new_axioms',re.search(r'\b(?:sorry|admit|axiom)\b',s) is None)
 examples=[a[z.end():a.index(':=',z.end())].rstrip() for z in re.finditer(r'(?m)^example\b',a)]
 ck('public_count',len(x['theorems']),len(re.findall(r'(?m)^theorem ',s)));ck('literal_count',len(examples),2*len(x['theorems']))
 names=[]
 for i,t in enumerate(x['theorems']):
  name=t['name'];names.append('P196.Research.'+m+'.'+name);start=s.index('theorem '+name)+len('theorem '+name);header=s[start:s.index(' := by',start)]
  ck(name+'.header',header,t['compact']);ck(name+'.compact',examples[2*i],header);ck(name+'.expanded',examples[2*i+1],t['expanded'])
  ck(name+'.expanded_complete',re.search(r'\b(?:Matched|CarryTransfer|TwoPorts|SevenPorts|RunFrame|Frame|FourFrame|TwoNextRows|StateFrame|SeventeenNextRows|AncestorPhase|LowerMismatch|UpperMismatch)\b',t['expanded']) is None)
 limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864};ck('strict_limits',v['limits'],limits)
 ck('stage_order',[z['stage'] for z in v['stages']],['compile','official_replay','imported_audit']);ck('success_codes',[z['returncode'] for z in v['stages']],[0,0,0])
 flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'];compiler='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean';checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
 commands=[[compiler,*flags,'-o',m+'.olean',m+'.lean'],[checker,m],[compiler,*flags,m+'Audit.lean']]
 for i,(z,c) in enumerate(zip(v['stages'],commands)):
  ck(str(i)+'.command',z['command'],c);ck(str(i)+'.timeout',z['timed_out'],False);ck(str(i)+'.wall',0<=z['seconds']<60);ck(str(i)+'.log',fp(raw(z['log']))['sha256'],z['log_sha256']);ck(str(i)+'.object',z['object'],v['object']);ck(str(i)+'.foundation',z['foundation_sha256_after'],v['foundation']['sha256']);ck(str(i)+'.deps',z['dependency_objects_unchanged'])
 ck('empty_replay',raw('official_replay.log'),b'')
 for n in ['compile.log','imported_audit.log']:
  text=raw(n).decode();ms=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",text,re.S));ck(n+'.whole',''.join(z.group(0) for z in ms),text);ck(n+'.names',[z.group(1) for z in ms],names);ck(n+'.axioms',{z.strip() for g in ms for z in g.group(2).split(',')},set(v['axioms']))
 ck('standard_axioms',set(v['axioms'])<={'propext','Classical.choice','Quot.sound'})
 p=js('SOURCE_PROVENANCE.json')
 for ref in p['references']:
  sv=js(ref['record']);ck(ref['label']+'.source',fp(raw(ref['source'])),sv['source']);ck(ref['label']+'.audit',fp(raw(ref['audit'])),sv['audit']);ck(ref['label']+'.status',sv['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT');ck(ref['label']+'.runtime',sv['runtime'],v['runtime']);ck(ref['label']+'.foundation',sv['foundation'],v['foundation'])
 for copy in p['exact_private_copies']:ck('copy.'+copy['name'],decls(s)[copy['name']],decls(raw(copy['source']).decode())[copy['name']])
 for name in p['reused_public_apis']:ck('reuse.'+name,('theorem '+name) not in s and name in s)
 e=js('OBJECT_ENCODING.json');packed=base64.b64decode(raw(e['path']));obj=gzip.decompress(packed);ck('carrier',fp(raw(e['path'])),e['text_carrier']);ck('gzip',fp(packed),e['compressed']);ck('object',fp(obj),v['object']);ck('object_limit',len(obj),e['decompression_limit_bytes'])
 for k,deltaName in [(1,'FAILED_ATTEMPT_CORRECTION.json'),(2,'SECOND_FAILED_ATTEMPT_CORRECTION.json')]:
  prefix='failed_attempt'+str(k)+'/';failed=js(prefix+'LEAN_VERIFICATION.json');old=raw(prefix+m+'.lean').decode();delta=js(deltaName);current=old
  ck(prefix+'status',failed['status'],'FAILED');ck(prefix+'one_compile',len(failed['stages']),1);ck(prefix+'compile_rc',failed['stages'][0]['returncode'],1);ck(prefix+'source',fp(old.encode()),failed['source']);ck(prefix+'audit',fp(raw(prefix+m+'Audit.lean')),failed['audit']);ck(prefix+'log',fp(raw(prefix+'compile.log'))['sha256'],failed['stages'][0]['log_sha256']);ck(prefix+'audit_unchanged',raw(prefix+m+'Audit.lean'),a.encode())
  target=raw('failed_attempt2/'+m+'.lean').decode()if k==1 else s
  for i,op in enumerate(delta['operations']):ck(prefix+'forward_count.'+str(i),current.count(op['before']),op['count']);current=current.replace(op['before'],op['after'],op['count'])
  ck(prefix+'exact_forward',current,target)
  for i,op in reversed(list(enumerate(delta['operations']))):ck(prefix+'inverse_count.'+str(i),current.count(op['after']),op['count']);current=current.replace(op['after'],op['before'],op['count'])
  ck(prefix+'exact_inverse',current,old);ck(prefix+'operation_count',len(delta['operations']),2)
  for t in x['theorems']:
   begin=old.index('theorem '+t['name'])+len('theorem '+t['name']);ck(prefix+'public_type.'+t['name'],old[begin:old.index(' := by',begin)],t['compact'])
 header=x['theorems'][0]['compact'];ck('no_new_width_premise','(hi : i < V)'in header and '(hi : i + 1'not in header);ck('base_restriction','base ≤ 3 ∧ P (i + 1) = 9'in header);ck('exact_next_match','Matched A V (i + 1) (9 - base)'in header);ck('full_next_rows','SeventeenNextRows'in header);ck('actual_p_shift','P (i + 2) = U (i + 2) + 10'in header);ck('remaining_non_nine_exit','Q U L (i + 2) ≠ 9 →'in header and 'base ≤ 1 ∧ U (i + 2) = 8 ∧ P (i + 2) = 18'in header);ck('explicit_matched_or_mismatch','base = 0 ∧ Matched A V (i + 2) 9'in header and 'base = 1 ∧ UpperMismatch A V (i + 2)'in header)
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',assembly['separator'].join(raw(n).decode()for n in assembly['ordered_parts']),s)
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':5,'failed_compiles':2,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
