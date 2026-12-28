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
  ck(name+'.expanded_complete',re.search(r'\b(?:Matched|CarryTransfer|TwoPorts|SevenPorts|RunFrame|Frame|FourFrame|TwoNextRows|FourteenNextValues|FourteenAncestorRows|FourteenFilteredRows|FourteenWrapRows|HighExitBad|UpperFiveRows|UpperFiveHighProfiles|LowerMismatch|UpperMismatch|EightMatchedPorts|NextUpperSupport|UpperTenNextValues|ElevenZeroProfiles)\b',t['expanded']) is None)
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
 parent=js('reference/Parent_PUBLIC_INTERFACES.json')['same_u26_nine_one_fourteen_upper_ten_eleven_reduction'];pres=js('PARENT_CONCLUSION_PRESERVATION.json');actual=x['theorems'][1];generic=x['theorems'][0]
 ck('actual.51_arguments',len(actual['arguments']),51);ck('generic.10_arguments',len(generic['arguments']),10);ck('actual.same_arguments',actual['arguments'],parent['argument_names']);ck('actual.no_new_hypotheses',pres['new_actual_hypotheses'],0)
 def split_header(h):
  depth=0
  for index,ch in enumerate(h):
   if ch=='(':depth+=1
   elif ch==')':depth-=1
   elif ch==':'and depth==0:return h[:index],h[index+1:].strip()
  raise ValueError('outer theorem delimiter')
 actual_prefix,actual_conclusion=split_header(actual['compact']);parent_prefix,parent_conclusion=split_header(parent['header'][len('theorem same_u26_nine_one_fourteen_upper_ten_eleven_reduction'):]);ck('actual.same_telescope',actual_prefix,parent_prefix);ck('actual.entire_parent',actual_conclusion.startswith('('+parent_conclusion+') ∧\n'))
 _,parent_literal=split_header(parent['literal_audit_header'][len('theorem same_u26_nine_one_fourteen_upper_ten_eleven_reduction'):]);_,actual_literal=split_header(actual['expanded']);ck('actual.entire_literal_parent',actual_literal.startswith('('+parent_literal+') ∧\n'))
 ck('actual.only_guarded_extension',pres['added_implication'],raw('ADDED_CONCLUSION.lean.txt').decode().strip())
 ck('generic.no_classifier_reproof','theorem masks_compatible'not in s and 'theorem profile_edgeB'not in s and 'theorem edgeB_adjacent'not in s)
 ck('generic.same_future','let C := nextColumns B N'in s and'NormalizationBridge.admissible_next B N hB'in s)
 ck('generic.no_extra_carry_premise','hBl'not in generic['compact']and'hCl'not in generic['compact'])
 deps=js('DEPENDENCY_OBJECTS.json');ck('dependencies.count',len(deps),49);ck('dependencies.input_map',deps,js('INPUT_OBJECT_BINDINGS.json'))
 profile=js('ACCEPTED_PROFILE_DEPENDENCIES.json');pool=js('reference/ACCEPTED63_OBJECTS.json');authority=js('reference/ROOT_NATIVE_ACCEPTANCE.json')
 ck('accepted.admission',profile['admission_commit'],'80d5d0478ead9764872842ab226d3011ac2d5867');ck('accepted.count',pool['count'],63);ck('accepted.authority_status',authority['status'],'ROOT_ACCEPTED_EXACT_TWENTIETH_FOURTEEN62_NORMALIZED_NATIVE_ARTIFACT');ck('accepted.owner',authority['admission_owner'],'Root64 / bowen');ck('accepted.selected_count',len(profile['modules']),6)
 for name,entry in profile['modules'].items():
  source=raw(entry['source_file']);binding=entry['source_binding'];ob=entry['object_record'];ck(name+'.source_bytes',len(source),binding['bytes']);ck(name+'.source_sha256',hashlib.sha256(source).hexdigest(),binding['sha256']);ck(name+'.object_pool',pool['objects'][ob['path']],ob['sha256']);ck(name+'.object_driver',deps[ob['local_path']],ob['sha256'])
  imports=[name for line in source.decode().splitlines()if line.startswith('import ')for name in line.split()[1:]];ck(name+'.imports',imports,entry['imports'])
 ck('accepted.no_new_transfer',profile['restoration_or_native_execution'],0);ck('accepted.historical_purpose',profile['historical_manifest_purpose_operative'],False)
 ck('current.no_admission',js('RESULT_AND_SCOPE.json')['accepted_global_pool_change'],0);ck('current.failure_count',len(js('RESULT_AND_SCOPE.json')['failed_attempts']),3);ck('current.six_processes',js('RESULT_AND_SCOPE.json')['actual_processes'],6)
 ck('current.no_diagnostic_commands',re.search(r'(?m)^#(?:check|eval)',s)is None);ck('current.parent_import',len(re.findall(r'(?m)^import UpperTenElevenReduction$',s)),1)
 change=js('SCALAR_PROOF_CORRECTION.json');ck('scalar.unique_new',s.count(change['new']),1);ck('scalar.whole_inverse',s.replace(change['new'],change['old']),raw('history/attempt1/'+m+'.lean').decode())
 for j in [1,2,3]:
  path='history/attempt'+str(j)+'/';f=js(path+'LEAN_VERIFICATION.json');ck(path+'status',f['status'],'FAILED');ck(path+'compile_only',[z['stage']for z in f['stages']],['compile']);ck(path+'timeout',f['stages'][0]['timed_out'],True);ck(path+'returncode',f['stages'][0]['returncode'],-9);ck(path+'source',fp(raw(path+m+'.lean')),f['source']);ck(path+'audit',fp(raw(path+m+'Audit.lean')),f['audit']);ck(path+'log',hashlib.sha256(raw(path+'compile.log')).hexdigest(),f['stages'][0]['log_sha256']);ck(path+'no_object','object'not in f['stages'][0]);ck(path+'resources',f['limits'],v['limits']);ck(path+'types',raw(path+'PUBLIC_INTERFACES.json'),raw('PUBLIC_INTERFACES.json'));ck(path+'audit_exact',raw(path+m+'Audit.lean'),a.encode());ck(path+'dependencies',f['stages'][0]['dependency_objects_unchanged'])
 old=raw('history/attempt1/'+m+'.lean').decode();diagnostic=old
 for op in reversed(js('DIAGNOSTIC_PROGRESS_MARKERS.json')['operations']):
  at=op['source_offset'];diagnostic=diagnostic[:at]+op['marker']+diagnostic[at:]
 ck('diagnostic1.entire_inverse',diagnostic,raw('history/attempt2/'+m+'.lean').decode())
 for op in js('DIAGNOSTIC_FLUSH_CORRECTION.json')['operations']:
  ck('diagnostic2.unique.'+op['old'].strip(),diagnostic.count(op['old']),1);diagnostic=diagnostic.replace(op['old'],op['new'])
 ck('diagnostic2.entire_inverse',diagnostic,raw('history/attempt3/'+m+'.lean').decode());ck('diagnostic2.whole_progress',raw('history/attempt3/compile.log').decode(),''.join('UPPER_ELEVEN_PROGRESS '+str(j)+'\n'for j in range(1,9)))
 ck('diagnostic1.empty_log',raw('history/attempt2/compile.log'),b'');ck('original.empty_log',raw('history/attempt1/compile.log'),b'')
 for a0 in[0,1]:
  for b0 in[0,1]:
   sm=(4+a0+1)%10+(4+a0+b0)%10;ck('four_small.'+str(a0)+'.'+str(b0),sm>9 or(a0==0 and b0==0))
 for q0 in range(19):
  for e0 in[0,1]:
   b0=q0%10+(q0+e0)//10;ck('small_after_zero.'+str(q0)+'.'+str(e0),b0>2 or q0 in[0,1,2,10,11])
 for u0 in[9,14,15,16]:
  for a0 in[0,1]:
   for b0 in[0,1]:
    for c0 in[0,1]:
     t0=u0%10+(u0+a0)%10;r0=(t0+1)%10+(t0+b0)%10;q0=r0%10+(r0+c0)%10;valid=(u0+a0)//10==1 and(t0+b0)//10==1 and(r0+c0)//10==0 and q0 in[0,1,2,10,11]
     out=(u0 in[9,14]and t0==9 and r0==0 and q0 in[0,1]and a0==1 and b0==1 and c0==q0)or(u0==15 and t0==10 and r0==1 and q0==2 and a0==0 and b0==0 and c0==0)or(u0==16 and t0==12 and r0==5 and q0 in[10,11]and a0==0 and b0==0 and c0==q0-10)
     ck('profile.'+'.'.join(map(str,[u0,a0,b0,c0])),not valid or out)
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':6,'failed_compiles':3,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
