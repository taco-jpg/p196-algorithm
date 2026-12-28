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
  ck(name+'.expanded_complete',re.search(r'\b(?:Matched|CarryTransfer|TwoPorts|SevenPorts|RunFrame|Frame|FourFrame|TwoNextRows|FourteenNextValues|FourteenAncestorRows|FourteenFilteredRows|FourteenWrapRows|HighExitBad|UpperFiveRows|UpperFiveHighProfiles|LowerMismatch|UpperMismatch|EightMatchedPorts|NextUpperSupport|UpperTenNextValues)\b',t['expanded']) is None)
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
  sv=js(ref['record']);ck(ref['label']+'.source',fp(raw(ref['source'])),sv['source']);ck(ref['label']+'.audit',fp(raw(ref['audit'])),sv['audit']);ck(ref['label']+'.status',sv['status'],ref['expected_status']);ck(ref['label']+'.runtime',sv['runtime'],v['runtime']);ck(ref['label']+'.foundation',sv['foundation'],v['foundation'])
 for copy in p['exact_private_copies']:ck('copy.'+copy['name'],decls(s)[copy['name']],decls(raw(copy['source']).decode())[copy['name']])
 for name in p['reused_public_apis']:ck('reuse.'+name,('theorem '+name) not in s and name in s)
 e=js('OBJECT_ENCODING.json');packed=base64.b64decode(raw(e['path']));obj=gzip.decompress(packed);ck('carrier',fp(raw(e['path'])),e['text_carrier']);ck('gzip',fp(packed),e['compressed']);ck('object',fp(obj),v['object']);ck('object_limit',len(obj),e['decompression_limit_bytes'])
 parent=js('reference/Parent_PUBLIC_INTERFACES.json')['same_u26_nine_one_fourteen_upper_ten_refinements'];pres=js('PARENT_CONCLUSION_PRESERVATION.json')
 actual=x['theorems'][1];generic=x['theorems'][0]
 ck('actual.51_arguments',len(actual['arguments']),51);ck('generic.20_arguments',len(generic['arguments']),20)
 ck('actual.same_argument_names',actual['arguments'],parent['argument_names']);ck('actual.no_new_hypotheses',pres['new_actual_hypotheses'],0)
 def split_header(h):
  depth=0
  for index,ch in enumerate(h):
   if ch=='(':depth+=1
   elif ch==')':depth-=1
   elif ch==':'and depth==0:return h[:index],h[index+1:].strip()
  raise ValueError('outer theorem delimiter')
 actual_prefix,actual_conclusion=split_header(actual['compact']);parent_prefix,parent_conclusion=split_header(parent['header'][len('theorem same_u26_nine_one_fourteen_upper_ten_refinements'):])
 ck('actual.same_telescope',actual_prefix,parent_prefix);ck('actual.entire_parent',actual_conclusion.startswith('('+parent_conclusion+') ∧\n'))
 _,parent_literal=split_header(parent['literal_audit_header'][len('theorem same_u26_nine_one_fourteen_upper_ten_refinements'):]);_,actual_literal=split_header(actual['expanded'])
 ck('actual.entire_literal_parent',actual_literal.startswith('('+parent_literal+') ∧\n'))
 ck('actual.only_guarded_extension',pres['added_implication'],raw('ADDED_CONCLUSION.lean.txt').decode().strip())
 ck('generic.indirect_checked_transfer','same_matched_ancestor_phase_step' in s and 'theorem same_matched_ancestor_phase_step' not in s)
 ck('generic.boundary_reuse',s.count('matched_terminal_room'),2)
 ck('generic.no_new_balance_proof','theorem matched_ancestor_transfer_scalar' not in s)
 oldlow=decls(raw('reference/Parent.lean').decode())['row_low'].split('\nopen ',1)[0].rstrip()
 ck('copy.row_low_body',decls(s)['row_low'],oldlow)
 for j in [1,2,3,4]:
  folder='history/attempt'+str(j)+'/';fv=js(folder+'LEAN_VERIFICATION.json');fs=raw(folder+m+'.lean').decode()
  ck('failure'+str(j)+'.status',fv['status'],'FAILED');ck('failure'+str(j)+'.source',fp(fs.encode()),fv['source']);ck('failure'+str(j)+'.audit',fp(raw(folder+m+'Audit.lean')),fv['audit']);ck('failure'+str(j)+'.audit_unchanged',fv['audit'],v['audit'])
  ck('failure'+str(j)+'.one_stage',[row['stage']for row in fv['stages']],['compile']);ck('failure'+str(j)+'.no_object','object'not in fv and 'object'not in fv['stages'][0]);ck('failure'+str(j)+'.rc',fv['stages'][0]['returncode'],1);ck('failure'+str(j)+'.limits',fv['limits'],limits)
  ck('failure'+str(j)+'.log',fp(raw(folder+'compile.log'))['sha256'],fv['stages'][0]['log_sha256']);ck('failure'+str(j)+'.inputs',fv['stages'][0]['dependency_objects_unchanged'])
  for theorem in x['theorems']:
   start=fs.index('theorem '+theorem['name'])+len('theorem '+theorem['name']);header=fs[start:fs.index(' := by',start)];ck('failure'+str(j)+'.type.'+theorem['name'],header,theorem['compact'])
 for filename,before,after in [
  ('SUPPORT_PROOF_CORRECTION.json','history/attempt1/SCALARS.lean.txt','history/attempt2/SCALARS.lean.txt'),
  ('SUPPORT_FINITE_PROOF_CORRECTION.json','history/attempt2/SCALARS.lean.txt','history/attempt3/SCALARS.lean.txt'),
  ('SUPPORT_DECISION_CORRECTION.json','history/attempt3/SCALARS.lean.txt','history/attempt4/SCALARS.lean.txt'),
  ('SUPPORT_DEFINITION_CORRECTION.json','history/attempt4/SCALARS.lean.txt','SCALARS.lean.txt')]:
  delta=js(filename);a0=raw(before).decode();a1=raw(after).decode();ck(filename+'.old_unique',a0.count(delta['old']),1);ck(filename+'.new_unique',a1.count(delta['new']),1);ck(filename+'.forward',a0.replace(delta['old'],delta['new']),a1);ck(filename+'.inverse',a1.replace(delta['new'],delta['old']),a0)
 deps=js('DEPENDENCY_OBJECTS.json');ck('dependencies.count',len(deps),40);ck('dependencies.input_map',deps,js('INPUT_OBJECT_BINDINGS.json'))
 ck('scope.no_admission',js('RESULT_AND_SCOPE.json')['accepted_global_pool_change'],0);ck('scope.pending_review',js('RESULT_AND_SCOPE.json')['current_independent_review'],None)
 ck('scope.actual_processes',js('RESULT_AND_SCOPE.json')['actual_processes'],7);ck('scope.failed_attempts',len(js('RESULT_AND_SCOPE.json')['failed_attempts']),4)
 definitions=x['definitions'];ck('literal.matched_definition',definitions['Matched']['declaration'] in raw('reference/Ancestor.lean').decode() or definitions['Matched']['body']=='A i = base + 9 * carry A (V - i) ∧\n  carry A (i + 1) = carry A (V - i)')
 ck('literal.lower_mismatch_definition',definitions['LowerMismatch']['declaration'] in raw('reference/Ancestor.lean').decode())
 ck('future.existing_entry_checked',js('EXISTING_FUTURE_SUPPLIER_CHECK.json')['new_future_nine_eighteen_nine_proof'],False)
 ck('future.no_duplicate_proof','theorem future_nine_eighteen_nine'not in s)
 expected={(0,0):{9,10,11,12,14},(0,1):{9,12,13,14},(1,0):{9,14,15,16,17},(1,1):{17,18}}
 seen={key:set()for key in expected}
 for u0 in range(9,19):
  for a0 in range(2):
   for y0 in range(2):
    for z0 in range(2):
     t0=u0%10+(u0+a0)%10;r0=(t0+1)%10+(t0+y0)%10;b0=(t0+y0)//10;c0=(r0+z0)//10
     if (u0+a0)//10==1:
      ck('support.'+'.'.join(map(str,[u0,a0,y0,z0])),u0 in expected[(b0,c0)]);seen[(b0,c0)].add(u0)
 for key,values in expected.items():ck('support.set.'+str(key),seen[key],values)
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':7,'failed_compiles':4,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
