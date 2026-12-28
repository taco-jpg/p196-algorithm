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
 m='NineMatchedAncestorPorts';s=raw(m+'.lean').decode();a=raw(m+'Audit.lean').decode();v=js('LEAN_VERIFICATION.json');x=js('LITERAL_TYPE_EXPANSION.json')
 ck('source',fp(s.encode()),v['source']);ck('audit',fp(a.encode()),v['audit']);ck('status',v['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
 ck('no_new_axioms',re.search(r'\b(?:sorry|admit|axiom)\b',s) is None)
 examples=[a[z.end():a.index(':=',z.end())].rstrip() for z in re.finditer(r'(?m)^example\b',a)]
 ck('four_public',len(x['theorems']),4);ck('eight_examples',len(examples),8)
 names=[]
 for i,t in enumerate(x['theorems']):
  name=t['name'];names.append('P196.Research.'+m+'.'+name);start=s.index('theorem '+name)+len('theorem '+name);header=s[start:s.index(' := by',start)]
  ck(name+'.header',header,t['compact']);ck(name+'.compact',examples[2*i],header);ck(name+'.expanded',examples[2*i+1],t['expanded'])
  ck(name+'.expanded_complete',re.search(r'\b(?:Matched|CarryTransfer|TwoPorts|SevenPorts|RunFrame|Frame)\b',t['expanded']) is None)
 limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864};ck('strict_limits',v['limits'],limits)
 ck('stage_order',[z['stage'] for z in v['stages']],['compile','official_replay','imported_audit']);ck('success_codes',[z['returncode'] for z in v['stages']],[0,0,0])
 flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'];compiler='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean';checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
 commands=[[compiler,*flags,'-o',m+'.olean',m+'.lean'],[checker,m],[compiler,*flags,m+'Audit.lean']]
 for i,(z,c) in enumerate(zip(v['stages'],commands)):
  ck(str(i)+'.command',z['command'],c);ck(str(i)+'.timeout',z['timed_out'],False);ck(str(i)+'.wall',0<=z['seconds']<60);ck(str(i)+'.log',fp(raw(z['log']))['sha256'],z['log_sha256']);ck(str(i)+'.object',z['object'],v['object']);ck(str(i)+'.foundation',z['foundation_sha256_after'],v['foundation']['sha256']);ck(str(i)+'.deps',z['dependency_objects_unchanged'])
 ck('empty_replay',raw('official_replay.log'),b'')
 for n in ['compile.log','imported_audit.log']:
  text=raw(n).decode();ms=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",text,re.S));ck(n+'.whole',''.join(z.group(0) for z in ms),text);ck(n+'.names',[z.group(1) for z in ms],names);ck(n+'.axioms',{z.strip() for g in ms for z in g.group(2).split(',')},{'propext','Classical.choice','Quot.sound'})
 ck('record_axioms',v['axioms'],['Classical.choice','Quot.sound','propext'])
 olds=[]
 for k in [1,2]:
  f=js('failed_attempt'+str(k)+'/LEAN_VERIFICATION.json');old=raw('failed_attempt'+str(k)+'/'+m+'.lean').decode();olds.append(old)
  ck(str(k)+'.failed_source',fp(old.encode()),f['source']);ck(str(k)+'.failed_audit',fp(raw('failed_attempt'+str(k)+'/'+m+'Audit.lean')),f['audit']);ck(str(k)+'.audit_unchanged',raw(m+'Audit.lean'),raw('failed_attempt'+str(k)+'/'+m+'Audit.lean'));ck(str(k)+'.failed_limits',f['limits'],limits)
  ck(str(k)+'.failure_count',len(f['stages']),1);ck(str(k)+'.timed_out',f['stages'][0]['timed_out']);ck(str(k)+'.failed_code',f['stages'][0]['returncode'],-9);ck(str(k)+'.failed_log',fp(raw('failed_attempt'+str(k)+'/compile.log'))['sha256'],f['stages'][0]['log_sha256']);ck(str(k)+'.no_object','object' not in f and 'object' not in f['stages'][0])
  for t in x['theorems']:
   start=old.index('theorem '+t['name'])+len('theorem '+t['name']);ck(str(k)+'.header.'+t['name'],old[start:old.index(' := by',start)],t['compact'])
 for name,before,after in [('SCALAR_CONTEXT_CORRECTION.json',olds[0],olds[1]),('QUOTIENT_BALANCE_CORRECTION.json',olds[1],s)]:
  c=js(name);forward=before;inverse=after
  ck(name+'.two_bodies',len(c['operations']),2)
  for i,o in enumerate(c['operations']):
   ck(name+'.unique_before.'+str(i),before.count(o['before']),1);ck(name+'.unique_after.'+str(i),after.count(o['after']),1);forward=forward.replace(o['before'],o['after']);inverse=inverse.replace(o['after'],o['before'])
  ck(name+'.forward',forward,after);ck(name+'.inverse',inverse,before)
 prior=raw('reference/P7.lean').decode();sv=js('reference/P7_LEAN_VERIFICATION.json');ck('supplier_source',fp(prior.encode()),sv['source']);ck('supplier_audit',fp(raw('reference/P7Audit.lean')),sv['audit']);ck('supplier_status',sv['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT');ck('supplier_runtime',sv['runtime'],v['runtime']);ck('supplier_foundation',sv['foundation'],v['foundation'])
 for n in ['row_bit','row_high','row_low','row_ng','row_grow']:ck('copy.'+n,decls(s)[n],decls(prior)[n])
 ck('P7_theorem_reused','theorem same_seven_predecessor_preserves_run_frame' not in s and ':= same_seven_predecessor_preserves_run_frame' in s)
 e=js('OBJECT_ENCODING.json');packed=base64.b64decode(raw(e['path']));obj=gzip.decompress(packed);ck('carrier',fp(raw(e['path'])),e['text_carrier']);ck('gzip',fp(packed),e['compressed']);ck('object',fp(obj),v['object']);ck('object_limit',len(obj),e['decompression_limit_bytes'])
 ck('pool',v['accepted_global_pool_change'],0);ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('P196',v['P196'],'UNDECIDED')
 failed=[z for z in checks if not z['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_types':x['theorems'],'actual_processes':5,'failed_compiles':2,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 o=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':o['status'],'count':o['count'],'failed':o['failed']}));sys.exit(bool(o['failed']))
