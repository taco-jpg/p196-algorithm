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
  ck(name+'.expanded_complete',re.search(r'\b(?:Matched|CarryTransfer|TwoPorts|SevenPorts|RunFrame|Frame|FourFrame|TwoNextRows|StateFrame|ZeroFourteenNextRows)\b',t['expanded']) is None)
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
 adapter=js('FUTURE_PROOF_ADAPTATION.json');current=adapter['before']
 for i,op in enumerate(adapter['operations']):ck('future.operation_present.'+str(i),op['before']in current);current=current.replace(op['before'],op['after'])
 ck('future.exact_adapter',current,adapter['after']);ck('future.actual_source',decls(s)['same_next_carries_100_reflected_111_rows'],current);ck('future.actual_supplier',decls(raw('reference/ZeroFour.lean').decode())['same_next_carries_000_reflected_111_rows'],adapter['before'])
 failed=js('failed_attempt1/LEAN_VERIFICATION.json');old=raw('failed_attempt1/'+m+'.lean').decode();delta=js('FAILED_ATTEMPT_CORRECTION.json');current=old
 ck('failed.status',failed['status'],'FAILED');ck('failed.one_compile',len(failed['stages']),1);ck('failed.compile_rc',failed['stages'][0]['returncode'],1);ck('failed.source',fp(old.encode()),failed['source']);ck('failed.audit',fp(raw('failed_attempt1/'+m+'Audit.lean')),failed['audit']);ck('failed.log',fp(raw('failed_attempt1/compile.log'))['sha256'],failed['stages'][0]['log_sha256'])
 for i,op in enumerate(delta['operations']):ck('repair.forward_count.'+str(i),current.count(op['before']),op['count']);current=current.replace(op['before'],op['after'],op['count'])
 ck('repair.exact_source',current,s)
 for i,op in reversed(list(enumerate(delta['operations']))):ck('repair.inverse_count.'+str(i),current.count(op['after']),op['count']);current=current.replace(op['after'],op['before'],op['count'])
 ck('repair.exact_inverse',current,old);ck('repair.operation_count',len(delta['operations']),1)
 oldx=js('failed_attempt1/LITERAL_TYPE_EXPANSION.json')
 for t,ot in zip(x['theorems'],oldx['theorems']):ck('public_compact_unchanged.'+t['name'],t['compact'],ot['compact'])
 auditDelta=js('AUDIT_ROW_CORRECTION.json');olda=raw('failed_attempt1/'+m+'Audit.lean').decode();correctedAudit=olda
 for op in auditDelta['operations']:correctedAudit=correctedAudit.replace(op['before'],op['after'],op['count'])
 ck('expanded_audit.exact_row_correction',correctedAudit,a)
 main=next(t for t in x['theorems']if t['name']=='same_zero_low_fourteen_matched_seven_transition');entry=next(t for t in x['theorems']if t['name']=='same_zero_low_nine_enters_matched_fourteen')
 ck('actual_source_width','(hi : i < V)'in main['compact']);ck('actual_p_choice','(hPi : P i = 7 ∨ P i = 16)'in main['compact']);ck('current_match','(hMatch : Matched A V i 7)'in main['compact']);ck('current_state','StateFrame U L i 14 9 9 0 0 0 1 1 1'in main['compact']);ck('q_nine_preserved','Q U L (i + 1) = 9 ∧'in main['compact']);ck('u16_precise_ancestor','Matched A V (i + 1) 2'in main['compact']);ck('entry_same_p','P (i + 1) = P i ∧ Matched A V (i + 1) 7'in entry['compact']);ck('entry_actual_origins','P i = 7 ∧ Matched A V i 0'in entry['compact']and'P i = 16 ∧ Matched A V i 9'in entry['compact'])
 assembly=js('ASSEMBLY_RECIPE.json');ck('complete_source_assembly',assembly['separator'].join(raw(n).decode()for n in assembly['ordered_parts']),s)
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':4,'failed_compiles':1,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
