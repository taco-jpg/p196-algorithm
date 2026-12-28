from pathlib import Path
import base64,gzip,hashlib,json,re,sys
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def headers(s):
 return [(m.group(1),s[m.end():s.index(':=',m.end())].rstrip()) for m in re.finditer(r'(?m)^theorem\s+(\w+)',s)]
def examples(s):
 return [s[m.end():s.index(':=',m.end())].rstrip() for m in re.finditer(r'(?m)^example\b',s)]
def decls(s):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s))
 return {m.group(1):s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)].rstrip() for i,m in enumerate(ms)}
def verify(root):
 r=Path(root);checks=[]
 def raw(n):return (r/n).read_bytes()
 def js(n):return json.loads(raw(n))
 def ck(n,a,b=True):checks.append({'name':n,'passed':a==b})
 s=raw('FutureNineFrame.lean').decode();a=raw('FutureNineFrameAudit.lean').decode();v=js('LEAN_VERIFICATION.json');f=js('failed_attempt1/LEAN_VERIFICATION.json');e=js('OBJECT_ENCODING.json');c=js('AUDIT_APPLICATION_CORRECTION.json')
 ck('source',fp(s.encode()),v['source']);ck('audit',fp(a.encode()),v['audit']);ck('status',v['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
 ck('source_unchanged',raw('FutureNineFrame.lean'),raw('failed_attempt1/FutureNineFrame.lean'));ck('same_object',v['object'],f['object'])
 ck('counters',v['process_counters'],{'prior_actual_processes':3,'current_audit_processes':1,'total_actual_processes':4,'source_recompilations':0,'official_replay_repeats':0})
 ck('old_codes',[x['returncode'] for x in f['stages']],[0,0,1]);ck('current_codes',[x['returncode'] for x in v['stages']],[0,0,0]);ck('reused_successful_stages',v['stages'][:2],f['stages'][:2])
 ck('stage_order',[x['stage'] for x in v['stages']],['compile','official_replay','imported_audit'])
 ck('strict_limits',v['limits'],{'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
 flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
 compiler='/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean'
 checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
 commands=[[compiler,*flags,'-o','FutureNineFrame.olean','FutureNineFrame.lean'],[checker,'FutureNineFrame'],[compiler,*flags,'FutureNineFrameAudit.lean']]
 for i,(x,cmd) in enumerate(zip(v['stages'],commands)):
  ck(str(i)+'.command',x['command'],cmd);ck(str(i)+'.object',x['object'],v['object']);ck(str(i)+'.log',fp(raw(x['log']))['sha256'],x['log_sha256'])
  ck(str(i)+'.wall_bound',0<=x['seconds']<60);ck(str(i)+'.timeout',x['timed_out'],False);ck(str(i)+'.foundation',x['foundation_sha256_after'],v['foundation']['sha256']);ck(str(i)+'.dependencies',x['dependency_objects_unchanged'])
 ck('empty_replay',raw('official_replay.log'),b'')
 for n in ['compile.log','imported_audit_repaired.log']:
  text=raw(n).decode();ms=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",text,re.S))
  ck(n+'.whole_axioms',''.join(x.group(0) for x in ms),text);ck(n+'.names',[x.group(1) for x in ms],['P196.Research.FutureNineFrame.'+n for n,t in headers(s)]);ck(n+'.axioms',{x.strip() for m in ms for x in m.group(2).split(',')},{'propext','Quot.sound'})
 ck('axioms',v['axioms'],['Quot.sound','propext']);ck('no_admission_tokens',re.search(r'\b(sorry|admit|axiom)\b',s) is None)
 ck('audit_old_binding',c['old_audit'],fp(raw('failed_attempt1/FutureNineFrameAudit.lean')));ck('audit_new_binding',c['new_audit'],v['audit'])
 old=raw('failed_attempt1/FutureNineFrameAudit.lean').decode();z=old
 for i,op in enumerate(c['application_operations']):
  ck('audit.unique.'+str(i),z.count(op['before']),1);z=z.replace(op['before'],op['after'],1)
 suffix='-- Expanded literal Frame examples on the same functions.\n'+c['expanded_frame_examples'];ck('audit.complete_forward',z+suffix,a)
 z=a[:-len(suffix)]
 for op in reversed(c['application_operations']):z=z.replace(op['after'],op['before'],1)
 ck('audit.complete_inverse',z,old)
 hs=headers(s);es=examples(a);ck('literal_types',[t for n,t in hs],es[:2]);ck('audit_example_count',len(es),4)
 def frame(i):return '('+f'q {i} = 9 ∧ carry q {i} = 0 ∧ carry q (L - {i}) = 1 ∧ nextColumns q L {i} = 9 ∧ carry (nextColumns q L) {i} = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) {i} = 0'+')'
 expanded=[]
 for n,t in hs:
  for i in ['(i + 1)','25','i']:t=t.replace('Frame q L '+i,frame(i))
  expanded.append(t)
 ck('expanded_literal_types',es[2:],expanded)
 d=decls(s);supplier=decls(raw('reference/Future26.lean').decode())
 for n in ['row_bit','row_high','row_low','row_ng','row_grow']:ck('exact_copy.'+n,d[n],supplier[n])
 ck('filter_reused','theorem nine_nine_next_filter' not in s and 'have support := nine_nine_next_filter' in s)
 ck('forced_carries_reused','theorem one_nine_nine_future25_forced_carries' not in s and 'one_nine_nine_future25_forced_carries q L hq hB hL' in s)
 ck('same_B','let B := nextColumns q L' in s);ck('same_C','let C := nextColumns B (L + 1)' in s)
 for version in ['25','26']:
  rv=js('reference/Future'+version+'_LEAN_VERIFICATION.json');ck('supplier.'+version+'.source',fp(raw('reference/Future'+version+'.lean')),rv['source']);ck('supplier.'+version+'.status',rv['status'],'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
 for name,expected in [('compiler','92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'),('checker','4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')]:ck('runtime.'+name,v['runtime'][name]['sha256'],expected)
 ck('foundation',v['foundation']['sha256'],'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4')
 carrier=raw(e['path']);packed=base64.b64decode(carrier);obj=gzip.decompress(packed)
 ck('carrier',fp(carrier),e['text_carrier']);ck('gzip',fp(packed),e['compressed']);ck('object',fp(obj),v['object']);ck('decompression_limit',len(obj),e['decompression_limit_bytes'])
 ck('failed_audit_log',fp(raw('failed_attempt1/imported_audit.log'))['sha256'],f['stages'][2]['log_sha256']);ck('failed_unapplied_references',raw('failed_attempt1/imported_audit.log').decode().count('error: type mismatch'),2)
 ck('full_endpoint',v['full_project_endpoint_compiled'],False);ck('pool_change',v['accepted_global_pool_change'],0);ck('P196',v['P196'],'UNDECIDED')
 failed=[x for x in checks if not x['passed']]
 return {'schema':1,'status':'PASS' if not failed else 'FAIL','checks':checks,'count':len(checks),'failed':failed,'complete_public_types':[{'name':n,'type':t} for n,t in hs],'expanded_literal_types':expanded,'frame_definition':d['Frame'],'source':v['source'],'audit':v['audit'],'object':v['object'],'actual_process_count':4,'current_independent_review':None,'accepted_global_pool_change':0}
if __name__=='__main__':
 out=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':out['status'],'count':out['count'],'failed':out['failed']}));sys.exit(bool(out['failed']))
