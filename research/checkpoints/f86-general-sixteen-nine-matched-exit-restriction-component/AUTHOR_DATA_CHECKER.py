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
  ck(name+'.expanded_complete',re.search(r'\b(?:Matched|CarryTransfer|TwoPorts|SevenPorts|RunFrame|Frame|FourFrame|TwoNextRows|StateFrame|SixteenExitNextRows)\b',t['expanded']) is None)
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
 adapter=js('FUTURE_PROOF_ADAPTATION.json');old=adapter['before'];current=old
 for i,op in enumerate(adapter['operations']):ck('future.operation_present.'+str(i),op['before']in current);current=current.replace(op['before'],op['after'])
 ck('future.exact_adapter',current,adapter['after']);ck('future.actual_source',decls(s)[adapter['name_after']],current);ck('future.actual_supplier',decls(raw('reference/ZeroFourteen.lean').decode())[adapter['name_before']],old)
 correction=js('INDEX_NORMALIZATION_CORRECTION.json');op=correction['operation'];prior=raw('history/attempt1/'+m+'.lean').decode();ck('repair.unique_before',prior.count(op['before']),1);ck('repair.unique_after',s.count(op['after']),1);ck('repair.whole_inverse',s.replace(op['after'],op['before']),prior);ck('repair.audit_exact',a,raw('history/attempt1/'+m+'Audit.lean').decode());ck('repair.types_exact',x,js('history/attempt1/LITERAL_TYPE_EXPANSION.json'))
 failure=js('history/attempt1/LEAN_VERIFICATION.json');ck('failure.status',failure['status'],'FAILED');ck('failure.stages',len(failure['stages']),1);ck('failure.returncode',failure['stages'][0]['returncode'],1);ck('failure.log',fp(raw('history/attempt1/compile.log'))['sha256'],failure['stages'][0]['log_sha256']);ck('failure.no_object','object'not in failure);ck('failure.not_accepted','sorryAx'in raw('history/attempt1/compile.log').decode()and'sorryAx'not in raw('compile.log').decode())
 final=next(t for t in x['theorems']if t['name']=='same_sixteen_nine_matched_two_exit_restriction');h=final['compact'];ck('same.current_state','(hRun : StateFrame U L i 16 14 9 1 0 0 1 1 1)'in h);ck('same.incoming_carries','(hPi : P i = 9) (hPl : carry P i = 0)'in h and '(hPh : carry P (W - i) = 0)'in h);ck('same.matched_base2','(hMatch : Matched A V i 2)'in h);ck('same.original_room_only','(hi : i < V)'in h);ck('same.no_membership_premise','hValues'not in h);ck('same.full_rows_retained','SixteenExitNextRows'in h);ck('same.q_support','(Q U L (i + 1) = 9 ∨ Q U L (i + 1) = 16)'in h);ck('same.p_shift','P (i + 1) + 9 = U (i + 1)'in h);ck('same.nine_port5','StateFrame U L (i + 1) 16 14 9 1 1 0 1 0 1'in h and 'Matched A V (i + 1) 5'in h);ck('same.nine_port6','StateFrame U L (i + 1) 17 16 14 1 1 0 1 1 1'in h and 'Matched A V (i + 1) 6'in h);ck('same.exit_port7','Matched A V (i + 1) 7'in h);ck('same.high_exit_four_exclusions',all('Q U L (i + 2) ≠ '+str(n)in h for n in [1,6,10,15]));ck('same.actual_ancestor_lower','have pAfterLower : 6 ≤ P (i + 2)'in s);ck('same.actual_u_lower','have uAfterLower : 15 ≤ U (i + 2)'in s);ck('same.actual_t_contradiction','have tAfterLower : 11 ≤ T U L (i + 2)'in s)
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly','\n\n'.join(raw(n).decode().rstrip()for n in assembly['parts'])+'\n',s)
 high=js('reference/HighExit_LEAN_VERIFICATION.json');ck('high_exit.actual_schema',high['status'],'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT');ck('high_exit.actual_three_stages',[z['stage']for z in high['stages']],['compile','official_replay','imported_audit']);ck('high_exit.zero_codes',[z['returncode']for z in high['stages']],[0,0,0]);ck('high_exit.not_recompiled',js('RESULT_AND_SCOPE.json')['actual_processes'],4)
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':4,'failed_compiles':1,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
