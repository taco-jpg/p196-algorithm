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
  ck(name+'.expanded_complete',re.search(r'\b(?:Matched|CarryTransfer|TwoPorts|SevenPorts|RunFrame|Frame|FourFrame|TwoNextRows|OneNextRows|StateFrame)\b',t['expanded']) is None)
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
 d=js('ROW_BRIDGE_ADAPTATION.json');old=d['old_prefix'];ck('bridge.old_exact',old in raw('reference/Four.lean').decode());current=old
 for i,op in enumerate(d['prefix_operations']):
  ck('bridge.forward_count.'+str(i),current.count(op['before']),op['count']);current=current.replace(op['before'],op['after'])
 ck('bridge.insert_count',current.count(d['extra_insert_before']),1);current=current.replace(d['extra_insert_before'],d['extra_insert']+d['extra_insert_before']);ck('bridge.actual_prefix',current,d['new_prefix']);ck('bridge.current_source',current in s)
 ck('bridge.inverse_insert_count',current.count(d['extra_insert']+d['extra_insert_before']),1);current=current.replace(d['extra_insert']+d['extra_insert_before'],d['extra_insert_before'])
 for i,op in reversed(list(enumerate(d['prefix_operations']))):
  ck('bridge.inverse_count.'+str(i),current.count(op['after']),op['count']);current=current.replace(op['after'],op['before'])
 ck('bridge.inverse',current,old)
 d=js('SCALAR_PROOF_CORRECTION.json');failedsource=raw('failed_attempt1/'+m+'.lean').decode();ck('scalar.before_unique',failedsource.count(d['before']),1);ck('scalar.after_unique',s.count(d['after']),1);ck('scalar.whole_inverse',s.replace(js('WIDTH_PROOF_CORRECTION.json')['after'],js('WIDTH_PROOF_CORRECTION.json')['before']).replace(d['after'],d['before']),failedsource);ck('scalar.audit_exact',raw('failed_attempt1/'+m+'Audit.lean'),a.encode());ck('scalar.literal_exact',raw('failed_attempt1/LITERAL_TYPE_EXPANSION.json'),raw('LITERAL_TYPE_EXPANSION.json'))
 fv=js('failed_attempt1/LEAN_VERIFICATION.json');ck('failed.status',fv['status'],'FAILED');ck('failed.count',len(fv['stages']),1);ck('failed.code',fv['stages'][0]['returncode'],-9);ck('failed.timeout',fv['stages'][0]['timed_out']);ck('failed.log_empty',raw('failed_attempt1/compile.log'),b'');ck('failed.source',fp(failedsource.encode()),fv['source']);ck('failed.limits',fv['limits'],v['limits']);ck('failed.no_object','object' not in fv)
 wd=js('WIDTH_PROOF_CORRECTION.json');middle=raw('failed_attempt2/'+m+'.lean').decode();ck('width.before_unique',middle.count(wd['before']),1);ck('width.after_unique',s.count(wd['after']),1);ck('width.inverse',s.replace(wd['after'],wd['before']),middle);ck('width.audit_exact',raw('failed_attempt2/'+m+'Audit.lean'),a.encode());ck('width.literal_exact',raw('failed_attempt2/LITERAL_TYPE_EXPANSION.json'),raw('LITERAL_TYPE_EXPANSION.json'))
 wv=js('failed_attempt2/LEAN_VERIFICATION.json');ck('failed2.count',len(wv['stages']),1);ck('failed2.code',wv['stages'][0]['returncode'],1);ck('failed2.source',fp(middle.encode()),wv['source']);ck('failed2.log',fp(raw('failed_attempt2/compile.log'))['sha256'],wv['stages'][0]['log_sha256']);ck('failed2.limits',wv['limits'],v['limits']);ck('failed2.no_object','object' not in wv)
 e=js('OBJECT_ENCODING.json');packed=base64.b64decode(raw(e['path']));obj=gzip.decompress(packed);ck('carrier',fp(raw(e['path'])),e['text_carrier']);ck('gzip',fp(packed),e['compressed']);ck('object',fp(obj),v['object']);ck('object_limit',len(obj),e['decompression_limit_bytes'])
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':5,'failed_compiles':2,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
