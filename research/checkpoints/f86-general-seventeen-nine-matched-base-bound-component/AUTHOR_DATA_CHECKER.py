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
 adapter=js('FUTURE_PROOF_ADAPTATION.json');old=adapter['before'];current=old
 operations=[('same_next_carries_100_reflected_011_rows','same_next_carries_110_reflected_011_rows'),('TwelveNextRows','SeventeenNextRows'),('twelve_next_rows_scalar','seventeen_next_rows_scalar'),('carry (T U L) (i + 1) = 0','carry (T U L) (i + 1) = 1'),('R U L (i + 1) = T U L (i + 1) % 10','R U L (i + 1) = (T U L (i + 1) + 1) % 10')]
 for i,(before,after) in enumerate(operations):ck('future.operation_present.'+str(i),before in current);current=current.replace(before,after)
 ck('future.exact_adapter',current,adapter['after']);ck('future.actual_source',decls(s)['same_next_carries_110_reflected_011_rows'],current);ck('future.actual_supplier',decls(raw('reference/LowNine.lean').decode())['same_next_carries_100_reflected_011_rows'],old)
 bound=next(t for t in x['theorems']if t['name']=='same_seventeen_nine_requires_large_matched_base');final=next(t for t in x['theorems']if t['name']=='same_zero_low_nine_seven_large_base_excludes_seventeen');ck('same_p9_carries','(hPi : P i = 9) (hPl : carry P i = 0)'in bound['compact']and '(hPh : carry P (W - i) = 1)'in bound['compact']);ck('actual_p_shift','P (i + 1) = U (i + 1) + 10 ∧ 16 ≤ P (i + 1)'in bound['compact']);ck('required_base','6 ≤ base ∧ AncestorPhase A V (i + 1)'in bound['compact']);ck('base9_port','base = 9 → Matched A V (i + 1) (U (i + 1) + 1)'in bound['compact']);ck('no_successor_membership_premise','hValues'not in final['compact']);ck('original_room_only','(hi : i < V)'in final['compact']);ck('actual_base_interval','(hBaseLower : 4 ≤ base) (hBase : base ≤ 9)'in final['compact']);ck('actual_state','(hRun : StateFrame U L i 9 9 9 0 0 0 1 1 1)'in final['compact']);ck('u17_exclusion','U (i + 1) ≠ 17'in final['compact']);ck('small_base_join','have smallBase : nextBase ≤ 5'in s)
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',assembly['separator'].join(raw(n).decode()for n in assembly['ordered_parts']),s)
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':3,'failed_compiles':0,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
