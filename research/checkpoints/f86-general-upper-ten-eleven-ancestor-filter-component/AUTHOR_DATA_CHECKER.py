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
 parent=js('reference/Parent_PUBLIC_INTERFACES.json')['same_u26_nine_one_fourteen_upper_ten_eleven_profile'];pres=js('PARENT_CONCLUSION_PRESERVATION.json');actual=x['theorems'][1];generic=x['theorems'][0]
 ck('actual.51_arguments',len(actual['arguments']),51);ck('generic.16_arguments',len(generic['arguments']),16);ck('actual.same_arguments',actual['arguments'],parent['argument_names']);ck('actual.no_new_hypotheses',pres['new_actual_hypotheses'],0)
 def split_header(h):
  depth=0
  for index,ch in enumerate(h):
   if ch=='(':depth+=1
   elif ch==')':depth-=1
   elif ch==':'and depth==0:return h[:index],h[index+1:].strip()
  raise ValueError('outer theorem delimiter')
 actual_prefix,actual_conclusion=split_header(actual['compact']);parent_prefix,parent_conclusion=split_header(parent['header'][len('theorem same_u26_nine_one_fourteen_upper_ten_eleven_profile'):]);ck('actual.same_telescope',actual_prefix,parent_prefix);ck('actual.entire_parent',actual_conclusion.startswith('('+parent_conclusion+') ∧\n'))
 _,parent_literal=split_header(parent['literal_audit_header'][len('theorem same_u26_nine_one_fourteen_upper_ten_eleven_profile'):]);_,actual_literal=split_header(actual['expanded']);ck('actual.entire_literal_parent',actual_literal.startswith('('+parent_literal+') ∧\n'))
 ck('actual.only_guarded_extension',pres['added_implication'],raw('ADDED_CONCLUSION.lean.txt').decode().strip())
 ck('generic.terminal_room_reused','have room := matched_terminal_room A V i 1' in s and 'have room := matched_terminal_room A V i 7' in s)
 ck('generic.phase_transfer_reused',s.count('same_matched_ancestor_phase_step A P V i '),2)
 ck('generic.no_transfer_reproof','theorem same_matched_ancestor_phase_step'not in s and 'theorem matched_terminal_room'not in s)
 ck('future.same_actual_B','let B := nextColumns q L'in s and'two_nongrowth_profile_adjacent B (L + 1)'in s)
 ck('future.no_classifier_reproof','theorem masks_compatible'not in s and'theorem profile_edgeB'not in s)
 deps=js('DEPENDENCY_OBJECTS.json');ck('dependencies.count',len(deps),50);ck('dependencies.input_map',deps,js('INPUT_OBJECT_BINDINGS.json'))
 profile=js('ACCEPTED_PROFILE_DEPENDENCIES.json');pool=js('reference/ACCEPTED63_OBJECTS.json');authority=js('reference/ROOT_NATIVE_ACCEPTANCE.json')
 ck('accepted.admission',profile['admission_commit'],'80d5d0478ead9764872842ab226d3011ac2d5867');ck('accepted.count',pool['count'],63);ck('accepted.authority_status',authority['status'],'ROOT_ACCEPTED_EXACT_TWENTIETH_FOURTEEN62_NORMALIZED_NATIVE_ARTIFACT');ck('accepted.owner',authority['admission_owner'],'Root64 / bowen');ck('accepted.selected_count',len(profile['modules']),6)
 for name,entry in profile['modules'].items():
  source=raw(entry['source_file']);binding=entry['source_binding'];ob=entry['object_record'];ck(name+'.source_bytes',len(source),binding['bytes']);ck(name+'.source_sha256',hashlib.sha256(source).hexdigest(),binding['sha256']);ck(name+'.object_pool',pool['objects'][ob['path']],ob['sha256']);ck(name+'.object_driver',deps[ob['local_path']],ob['sha256'])
  imports=[name for line in source.decode().splitlines()if line.startswith('import ')for name in line.split()[1:]];ck(name+'.imports',imports,entry['imports'])
 ck('accepted.no_new_transfer',profile['restoration_or_native_execution'],0);ck('accepted.historical_purpose',profile['historical_manifest_purpose_operative'],False)
 ck('current.no_admission',js('RESULT_AND_SCOPE.json')['accepted_global_pool_change'],0);ck('current.failure_count',len(js('RESULT_AND_SCOPE.json')['failed_attempts']),2);ck('current.five_processes',js('RESULT_AND_SCOPE.json')['actual_processes'],5)
 ck('current.no_diagnostic_commands',re.search(r'(?m)^#(?:check|eval)',s)is None);ck('current.parent_import',len(re.findall(r'(?m)^import UpperTenElevenProfile$',s)),1)
 namechange=js('UNUSED_BOUND_NAME_CORRECTION.json');ck('name_correction.unique',s.count(namechange['new']),1);intermediate=s.replace(namechange['new'],namechange['old']);ck('name_correction.whole_inverse',intermediate,raw('history/attempt2/'+m+'.lean').decode())
 inverse=intermediate
 for op in reversed(js('ARITHMETIC_NORMALIZATION_CORRECTION.json')['operations']):
  at=op['new_offset'];ck('arithmetic.offset.'+str(at),inverse[at:at+len(op['new'])],op['new']);inverse=inverse[:at]+op['old']+inverse[at+len(op['new']):]
 ck('arithmetic.whole_inverse',inverse,raw('history/attempt1/'+m+'.lean').decode())
 for j in [1,2]:
  path='history/attempt'+str(j)+'/';f=js(path+'LEAN_VERIFICATION.json');ck(path+'status',f['status'],'FAILED');ck(path+'compile_only',[z['stage']for z in f['stages']],['compile']);ck(path+'timeout',f['stages'][0]['timed_out'],False);ck(path+'returncode',f['stages'][0]['returncode'],1);ck(path+'source',fp(raw(path+m+'.lean')),f['source']);ck(path+'audit',fp(raw(path+m+'Audit.lean')),f['audit']);ck(path+'log',hashlib.sha256(raw(path+'compile.log')).hexdigest(),f['stages'][0]['log_sha256']);ck(path+'no_object','object'not in f['stages'][0]);ck(path+'resources',f['limits'],v['limits']);ck(path+'types',raw(path+'PUBLIC_INTERFACES.json'),raw('PUBLIC_INTERFACES.json'));ck(path+'audit_exact',raw(path+m+'Audit.lean'),a.encode());ck(path+'dependencies',f['stages'][0]['dependency_objects_unchanged'])
 ck('failure1.four_omega_errors',raw('history/attempt1/compile.log').decode().count('error: omega could not prove the goal'),4);ck('failure2.only_unused',raw('history/attempt2/compile.log').decode().count('error:'),1);ck('failure2.specific_unused',"unused variable `hk`"in raw('history/attempt2/compile.log').decode())
 for p0 in range(12):
  for e0 in[0,1]:
   k0=(p0+e0)//10;u0=(p0+1)%10+(10+k0)%10;ck('ten_upper.'+str(p0)+'.'+str(e0),u0<=9)
 for p0 in range(6,18):
  for e0 in[0,1]:
   k0=(p0+e0)//10;u0=(p0+1)%10+(16+k0)%10;ck('sixteen_lower.'+str(p0)+'.'+str(e0),6<=u0)
 for u0 in range(6,19):
  for a0 in[0,1]:
   for b0 in[0,1]:
    for c0 in[0,1]:
     t0=(u0+1)%10+(u0+a0)%10;r0=(t0+1)%10+(t0+b0)%10;q0=r0%10+(r0+c0)%10;valid=(u0+a0)//10==0 and(t0+b0)//10==0 and(r0+c0)//10==0;ck('zero_cuts.'+'.'.join(map(str,[u0,a0,b0,c0])),not valid or q0==18)
 for u0 in range(10):
  for a0 in[0,1]:
   for b0 in[0,1]:
    for c0 in[0,1]:
     t0=u0%10+(u0+a0)%10;r0=(t0+1)%10+(t0+b0)%10;valid=(u0+a0)//10==1 and(t0+b0)//10==1 and(r0+c0)//10==1;ck('high111.'+'.'.join(map(str,[u0,a0,b0,c0])),not valid)
 for e0 in[0,1]:ck('two_eighteen.actual_emission.'+str(e0),(18%10+(2+(18+e0)//10)%10),11)
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':5,'failed_compiles':2,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
