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
  ck(name+'.expanded_complete',re.search(r'\b(?:Matched|CarryTransfer|TwoPorts|SevenPorts|RunFrame|Frame|FourFrame|TwoNextRows|FourteenNextValues|FourteenAncestorRows|FourteenFilteredRows|FourteenWrapRows|HighExitBad|UpperFiveRows|UpperFiveHighProfiles)\b',t['expanded']) is None)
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
 preservation=js('PARENT_CONCLUSION_PRESERVATION.json');parent=js('reference/Parent_PUBLIC_INTERFACES.json')[preservation['parent_name']];ck('parent.exact_header',preservation['parent_header'],parent['header']);ck('parent.exact_literal_header',preservation['parent_literal_header'],parent['literal_audit_header']);ck('parent.arguments',preservation['argument_names'],parent['argument_names']);ck('parent.argument_count',len(parent['argument_names']),51);ck('parent.no_added_hypothesis',preservation['new_actual_hypotheses'],0)
 generic=next(t for t in x['theorems']if t['name']=='same_upper_five_next_profiles');actual=next(t for t in x['theorems']if t['name']=='same_u26_nine_one_fourteen_upper_ten_refinements');ck('parent.full_compact_conclusion',preservation['entire_parent_conclusion']in actual['compact']);ck('parent.full_expanded_conclusion',preservation['entire_expanded_parent_conclusion']in actual['expanded']);ck('parent.exact_telescope',actual['compact'].startswith(preservation['exact_telescope']+':'));ck('parent.exact_arguments',actual['arguments'],parent['argument_names']);ck('parent.only_added_implication',actual['compact'],preservation['exact_telescope']+':\n    ('+preservation['entire_parent_conclusion']+') ∧\n    '+preservation['added_implication']);ck('parent.only_p30_guard',preservation['added_implication'].startswith('(P 30 = 10 →'));ck('generic.argument_count',len(generic['arguments']),16)
 join=js('ROOT_GENUINE_PARENT_JOIN121.json');ck('root_parent.status',join['status'],'PASS_ROOT_GENUINE_UPPER_TEN_JOIN');ck('root_parent.count',join['count'],46);ck('root_parent.failed',join['failed'],0);ck('root_parent.genuine306',join['checks'][0],{'check':'genuine306','pass':True});ck('root_parent.exact_candidate',join['candidate']['commit'],'dab425a712bf36f116565885080d393c16519dd3');ck('root_parent.peer',join['peer'],'bf2bddda7ef8a5dc35f7124c003320fa3d59e41f');ck('root_parent.readback',join['peer_readback'],'ff74bbae5d758a2d3e90ead510bdbf05713dfa7c');ck('root_parent.no_rerun',join['native_reruns'],0)
 expected=[(11,2,5,0,0,0),(11,2,6,0,0,1),(11,3,7,0,1,0),(12,4,9,1,0,0),(12,4,10,1,0,1),(12,5,11,1,1,0)];body=x['definitions']['UpperFiveRows']['body'];ck('six_rows.literal',body,' ∨\n  '.join('(t = %d ∧ r = %d ∧ q = %d ∧ a = %d ∧ b = %d ∧ c = %d)'%row for row in expected));ck('six_rows.enumeration_not_assumed','hValues'not in generic['compact']);ck('generic.same_actual_filter','(hfilter : ¬ HighExitBad 14 (Q U L i))'in generic['compact']);ck('generic.actual_low010','carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0'in generic['compact']);ck('generic.small_next_current_five','U (i + 1) ≤ 1 → T U L i = 11 ∧ R U L i = 2 ∧ Q U L i = 5'in generic['compact']);ck('generic.high_next_nine','9 ≤ Q U L i → U (i + 1) = 9'in generic['compact']);ck('profiles.exact_18_9_01',all(z in x['definitions']['UpperFiveHighProfiles']['body']for z in ['q = 9 ∧ t = 9 ∧ r = 9 ∧ z = 18','q = 10 ∧ t = 9 ∧ r = 9 ∧ z = 9','q = 11 ∧ t = 9 ∧ r = 0 ∧ (z = 0 ∨ z = 1)']))
 added=preservation['added_implication'];ck('actual.current_q14_u5','Q U L 29 = 14 ∧ U 30 = 5'in added);ck('actual.A31nine_requires_current_five','A 31 = 9 → U 31 ≤ 1 ∧ T U L 30 = 11 ∧ R U L 30 = 2 ∧ Q U L 30 = 5'in added);ck('actual.highQ_actual_ancestors','9 ≤ Q U L 30 → U 31 = 9 ∧ A 31 = 18 ∧ P 31 = 8'in added);ck('actual.matched_base9','Matched A V 31 9 ∧ carry P 32 = 0'in added);ck('actual.no_extra_width','33 ≤ V'not in preservation['exact_telescope']);ck('actual.same_parent_application','have previous := same_u26_nine_one_fourteen_upper_ten_successor'in s);ck('actual.same_generic_application','same_upper_five_next_profiles U L 30'in s)
 revision=js('COMPLETE_SOURCE_REVISION.json');prior=raw(revision['initial_source']).decode();forward=prior
 for j,op in reversed(list(enumerate(revision['operations']))):ck('revision.before.'+str(j),forward[op['before_start']:op['before_end']],op['before']);forward=forward[:op['before_start']]+op['after']+forward[op['before_end']:]
 ck('revision.whole_forward',forward,s);inverse=s
 for j,op in reversed(list(enumerate(revision['operations']))):ck('revision.after.'+str(j),inverse[op['after_start']:op['after_end']],op['after']);inverse=inverse[:op['after_start']]+op['before']+inverse[op['after_end']:]
 ck('revision.whole_inverse',inverse,prior);ck('revision.audit_unchanged',a,raw('history/attempt1/'+m+'Audit.lean').decode());ck('revision.types_unchanged',x,js('history/attempt1/LITERAL_TYPE_EXPANSION.json'));ck('revision.final_no_markers','#eval'not in s and '#check'not in s);ck('revision.original_options','set_option maxRecDepth 2048'in s and 'set_option maxHeartbeats 8000000'in s)
 for j in range(1,7):
  f=js('history/attempt'+str(j)+'/LEAN_VERIFICATION.json');log=raw('history/attempt'+str(j)+'/compile.log');ck('failure.'+str(j)+'.status',f['status'],'FAILED');ck('failure.'+str(j)+'.count',len(f['stages']),1);ck('failure.'+str(j)+'.no_object','object'not in f);ck('failure.'+str(j)+'.log',fp(log)['sha256'],f['stages'][0]['log_sha256']);ck('failure.'+str(j)+'.timeout',f['stages'][0]['timed_out'],j<6);ck('failure.'+str(j)+'.deps_unchanged',f['stages'][0]['dependency_objects_unchanged'],True)
 ck('failure6.actual_simp_recursion','maximum recursion depth'in raw('history/attempt6/compile.log').decode());ck('failure6.sorry_not_accepted','sorryAx'in raw('history/attempt6/compile.log').decode()and'sorryAx'not in raw('compile.log').decode());ck('qualified.row_low_exact',decls(s)['row_low'].replace('open P196.Research.UpperTenSuccessor','').strip(),decls(raw('reference/Parent.lean').decode())['row_low'])
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':9,'failed_compiles':6,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
